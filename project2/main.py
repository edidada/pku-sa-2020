import collections
import collections.abc
import sys

if not hasattr(collections, 'MutableMapping'):
    collections.MutableMapping = collections.abc.MutableMapping

import sexp
import translator


def stripComments(bmFile):
    noComments = '('
    for line in bmFile:
        line = line.split(';', 1)[0]
        noComments += line
    return noComments + ')'


def norm_atom(x):
    if isinstance(x, tuple):
        return str(x[1])
    return x


def eval_sexp(expr, env, fun_name, fun_val):
    if isinstance(expr, tuple):
        return int(expr[1])
    if isinstance(expr, str):
        if expr == 'true':
            return True
        if expr == 'false':
            return False
        if expr in env:
            return env[expr]
        return int(expr)
    op = expr[0]
    if op == fun_name:
        return fun_val
    if op == 'and':
        return all(eval_sexp(a, env, fun_name, fun_val) for a in expr[1:])
    if op == 'or':
        return any(eval_sexp(a, env, fun_name, fun_val) for a in expr[1:])
    if op == 'not':
        return not eval_sexp(expr[1], env, fun_name, fun_val)
    if op == '=>':
        return (not eval_sexp(expr[1], env, fun_name, fun_val)) or eval_sexp(expr[2], env, fun_name, fun_val)
    if op == '=':
        return eval_sexp(expr[1], env, fun_name, fun_val) == eval_sexp(expr[2], env, fun_name, fun_val)
    if op == '<':
        return eval_sexp(expr[1], env, fun_name, fun_val) < eval_sexp(expr[2], env, fun_name, fun_val)
    if op == '<=':
        return eval_sexp(expr[1], env, fun_name, fun_val) <= eval_sexp(expr[2], env, fun_name, fun_val)
    if op == '>':
        return eval_sexp(expr[1], env, fun_name, fun_val) > eval_sexp(expr[2], env, fun_name, fun_val)
    if op == '>=':
        return eval_sexp(expr[1], env, fun_name, fun_val) >= eval_sexp(expr[2], env, fun_name, fun_val)
    if op == '+':
        return eval_sexp(expr[1], env, fun_name, fun_val) + eval_sexp(expr[2], env, fun_name, fun_val)
    if op == '-':
        return eval_sexp(expr[1], env, fun_name, fun_val) - eval_sexp(expr[2], env, fun_name, fun_val)
    if op == '*':
        return eval_sexp(expr[1], env, fun_name, fun_val) * eval_sexp(expr[2], env, fun_name, fun_val)
    if op == 'ite':
        cond = eval_sexp(expr[1], env, fun_name, fun_val)
        return eval_sexp(expr[2] if cond else expr[3], env, fun_name, fun_val)
    raise ValueError(f"Unsupported op: {op}")


def find_call_args(expr, fun_name):
    if isinstance(expr, list) and len(expr) > 0:
        if expr[0] == fun_name:
            return expr[1:]
        for sub in expr:
            res = find_call_args(sub, fun_name)
            if res is not None:
                return res
    return None


def eval_term(term, arg_env):
    if isinstance(term, str):
        if term in arg_env:
            return arg_env[term]
        return int(term)
    op = term[0]
    if op == '+':
        return eval_term(term[1], arg_env) + eval_term(term[2], arg_env)
    if op == '-':
        return eval_term(term[1], arg_env) - eval_term(term[2], arg_env)
    raise ValueError(f"Unsupported term op: {op}")


def eval_pred(pred, arg_env):
    op, a, b = pred
    va = eval_term(a, arg_env)
    vb = eval_term(b, arg_env)
    if op == '<':
        return va < vb
    if op == '<=':
        return va <= vb
    if op == '>':
        return va > vb
    if op == '>=':
        return va >= vb
    if op == '=':
        return va == vb
    raise ValueError(f"Unsupported pred op: {op}")


def synthesize_cegis_dt(bmExpr, checker, SynFunExpr):
    fun_name = SynFunExpr[1]
    arg_names = [a[0] for a in SynFunExpr[2]]
    FuncDefine = ['define-fun'] + SynFunExpr[1:4]
    FuncDefineStr = translator.toString(FuncDefine, ForceBracket=True)

    constraints = []
    var_names = []
    for expr in bmExpr:
        if not expr:
            continue
        if expr[0] == 'declare-var':
            var_names.append(expr[1])
        elif expr[0] == 'constraint':
            body = expr[1:]
            constraints.append(body[0] if len(body) == 1 and isinstance(body[0], list) else body)

    call_args = None
    for c in constraints:
        call_args = find_call_args(c, fun_name)
        if call_args is not None:
            break
    if call_args is None:
        call_args = var_names

    # Parse grammar productions
    int_atoms = []
    bool_ops = []
    has_ite = False
    for nt in SynFunExpr[4]:
        nt_type = nt[1]
        for prod in nt[2]:
            p = norm_atom(prod)
            if nt_type == 'Int':
                if isinstance(p, str):
                    int_atoms.append(p)
                elif isinstance(p, list) and p[0] == 'ite':
                    has_ite = True
            elif nt_type == 'Bool':
                if isinstance(p, list) and p[0] in ('<', '<=', '>', '>=', '='):
                    bool_ops.append(p[0])

    if not has_ite or not int_atoms or not bool_ops:
        return None

    # Deduplicate atomic terms and build candidate predicates
    terms = list(dict.fromkeys(int_atoms))
    # Prefer variable-vs-variable predicates; pick a single canonical comparison op when available
    var_terms = [t for t in terms if t in arg_names]
    pred_op = '<=' if '<=' in bool_ops else ('<' if '<' in bool_ops else bool_ops[0])
    preds = []
    if pred_op in ('<', '<=', '>', '>='):
        # For symmetry, generate ordered pairs (a, b) with a != b
        for i, a in enumerate(var_terms):
            for j, b in enumerate(var_terms):
                if i < j:
                    preds.append([pred_op, a, b])
                    if pred_op in ('<', '>'):
                        # Also add reversed direction if strict inequality
                        preds.append([pred_op, b, a])
    else:
        for i, a in enumerate(var_terms):
            for j, b in enumerate(var_terms):
                if i < j:
                    preds.append([pred_op, a, b])

    def build_prog(body_expr):
        return FuncDefineStr[:-1] + ' ' + translator.toString(body_expr) + FuncDefineStr[-1]

    def extract_point(model):
        var_env = {}
        for v in var_names:
            z3v = checker.VarTable[v]
            mv = model.eval(z3v, model_completion=True)
            var_env[v] = mv.as_long()
        arg_env = {}
        for aname, carg in zip(arg_names, call_args):
            arg_env[aname] = eval_sexp(carg, var_env, fun_name, 0)
        return var_env, arg_env

    def valid_terms_for_point(var_env, arg_env):
        valid = set()
        for idx, t in enumerate(terms):
            val = eval_term(t, arg_env)
            if all(eval_sexp(c, var_env, fun_name, val) for c in constraints):
                valid.add(idx)
        return valid

    def learn_tree(indices, pts_valid, pts_arg_envs, depth=0):
        # Check if a single term covers all points in indices
        common = set(pts_valid[indices[0]])
        for idx in indices[1:]:
            common &= pts_valid[idx]
            if not common:
                break
        if common:
            return terms[min(common)]

        # Pick predicate maximizing best-single-term coverage on left + right split
        best_pred = None
        best_score = -1
        best_split = None
        for p in preds:
            t_idx = []
            f_idx = []
            for idx in indices:
                if eval_pred(p, pts_arg_envs[idx]):
                    t_idx.append(idx)
                else:
                    f_idx.append(idx)
            if not t_idx or not f_idx:
                continue
            # Count max term frequency in each branch
            t_counts = {}
            for idx in t_idx:
                for tid in pts_valid[idx]:
                    t_counts[tid] = t_counts.get(tid, 0) + 1
            f_counts = {}
            for idx in f_idx:
                for tid in pts_valid[idx]:
                    f_counts[tid] = f_counts.get(tid, 0) + 1
            score = (max(t_counts.values()) if t_counts else 0) + (max(f_counts.values()) if f_counts else 0)
            if score > best_score:
                best_score = score
                best_pred = p
                best_split = (t_idx, f_idx)

        if best_pred is None:
            return terms[min(pts_valid[indices[0]])]

        t_idx, f_idx = best_split
        left = learn_tree(t_idx, pts_valid, pts_arg_envs, depth + 1)
        right = learn_tree(f_idx, pts_valid, pts_arg_envs, depth + 1)
        return ['ite', best_pred, left, right]

    pts_valid = []
    pts_arg_envs = []
    cand_expr = terms[0]

    for _ in range(500):
        prog_str = build_prog(cand_expr)
        cex = checker.check(prog_str)
        if cex is None:
            return prog_str
        var_env, arg_env = extract_point(cex)
        vt = valid_terms_for_point(var_env, arg_env)
        if not vt:
            return None
        pts_valid.append(vt)
        pts_arg_envs.append(arg_env)
        cand_expr = learn_tree(list(range(len(pts_valid))), pts_valid, pts_arg_envs)

    return None


def Extend(Stmts, Productions):
    ret = []
    for i in range(len(Stmts)):
        if type(Stmts[i]) == list:
            TryExtend = Extend(Stmts[i], Productions)
            if len(TryExtend) > 0:
                for extended in TryExtend:
                    ret.append(Stmts[0:i] + [extended] + Stmts[i + 1:])
        elif Stmts[i] in Productions:
            for extended in Productions[Stmts[i]]:
                ret.append(Stmts[0:i] + [extended] + Stmts[i + 1:])
    return ret


if __name__ == '__main__':
    with open(sys.argv[1], 'r') as benchmarkFile:
        bm = stripComments(benchmarkFile)
    bmExpr = sexp.sexp.parseString(bm, parseAll=True).asList()[0]
    checker = translator.ReadQuery(bmExpr)

    SynFunExpr = []
    for expr in bmExpr:
        if len(expr) == 0:
            continue
        elif expr[0] == 'synth-fun':
            SynFunExpr = expr

    ans = synthesize_cegis_dt(bmExpr, checker, SynFunExpr)
    if ans is not None:
        print(ans)
        sys.exit(0)

    # Fallback: top-down BFS from starter framework
    StartSym = 'My-Start-Symbol'
    FuncDefine = ['define-fun'] + SynFunExpr[1:4]
    BfsQueue = [[StartSym]]
    Productions = {StartSym: []}
    Type = {StartSym: SynFunExpr[3]}

    for NonTerm in SynFunExpr[4]:
        NTName = NonTerm[0]
        NTType = NonTerm[1]
        if NTType == Type[StartSym]:
            Productions[StartSym].append(NTName)
        Type[NTName] = NTType
        Productions[NTName] = []
        for NT in NonTerm[2]:
            if type(NT) == tuple:
                Productions[NTName].append(str(NT[1]))
            else:
                Productions[NTName].append(NT)

    Ans = None
    while len(BfsQueue) != 0:
        Curr = BfsQueue.pop(0)
        TryExtend = Extend(Curr, Productions)
        if len(TryExtend) == 0:
            FuncDefineStr = translator.toString(FuncDefine, ForceBracket=True)
            CurrStr = translator.toString(Curr)
            Str = FuncDefineStr[:-1] + ' ' + CurrStr + FuncDefineStr[-1]
            if checker.check(Str) is None:
                Ans = Str
                break
        TE_set = set()
        for TE in TryExtend:
            TE_str = str(TE)
            if TE_str not in TE_set:
                BfsQueue.append(TE)
                TE_set.add(TE_str)

    print(Ans)
