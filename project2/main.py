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


def eval_sexp_with_fn(expr, var_env, fun_name, fn_eval):
    if isinstance(expr, tuple):
        return int(expr[1])
    if isinstance(expr, str):
        if expr == 'true':
            return True
        if expr == 'false':
            return False
        if expr in var_env:
            return var_env[expr]
        return int(expr)
    op = expr[0]
    if op == fun_name:
        arg_vals = [eval_sexp_with_fn(a, var_env, fun_name, fn_eval) for a in expr[1:]]
        return fn_eval(arg_vals)
    if op == 'and':
        return all(eval_sexp_with_fn(a, var_env, fun_name, fn_eval) for a in expr[1:])
    if op == 'or':
        return any(eval_sexp_with_fn(a, var_env, fun_name, fn_eval) for a in expr[1:])
    if op == 'not':
        return not eval_sexp_with_fn(expr[1], var_env, fun_name, fn_eval)
    if op == '=>':
        return (not eval_sexp_with_fn(expr[1], var_env, fun_name, fn_eval)) or eval_sexp_with_fn(expr[2], var_env, fun_name, fn_eval)
    if op == '=':
        return eval_sexp_with_fn(expr[1], var_env, fun_name, fn_eval) == eval_sexp_with_fn(expr[2], var_env, fun_name, fn_eval)
    if op == '<':
        return eval_sexp_with_fn(expr[1], var_env, fun_name, fn_eval) < eval_sexp_with_fn(expr[2], var_env, fun_name, fn_eval)
    if op == '<=':
        return eval_sexp_with_fn(expr[1], var_env, fun_name, fn_eval) <= eval_sexp_with_fn(expr[2], var_env, fun_name, fn_eval)
    if op == '>':
        return eval_sexp_with_fn(expr[1], var_env, fun_name, fn_eval) > eval_sexp_with_fn(expr[2], var_env, fun_name, fn_eval)
    if op == '>=':
        return eval_sexp_with_fn(expr[1], var_env, fun_name, fn_eval) >= eval_sexp_with_fn(expr[2], var_env, fun_name, fn_eval)
    if op == '+':
        return eval_sexp_with_fn(expr[1], var_env, fun_name, fn_eval) + eval_sexp_with_fn(expr[2], var_env, fun_name, fn_eval)
    if op == '-':
        return eval_sexp_with_fn(expr[1], var_env, fun_name, fn_eval) - eval_sexp_with_fn(expr[2], var_env, fun_name, fn_eval)
    if op == '*':
        return eval_sexp_with_fn(expr[1], var_env, fun_name, fn_eval) * eval_sexp_with_fn(expr[2], var_env, fun_name, fn_eval)
    if op == 'mod':
        a = eval_sexp_with_fn(expr[1], var_env, fun_name, fn_eval)
        b = eval_sexp_with_fn(expr[2], var_env, fun_name, fn_eval)
        if b == 0:
            raise ZeroDivisionError()
        # SMT-LIB Euclidean mod: result in [0, |b|-1]
        r = a % abs(b)
        return r
    if op == 'ite':
        cond = eval_sexp_with_fn(expr[1], var_env, fun_name, fn_eval)
        return eval_sexp_with_fn(expr[2] if cond else expr[3], var_env, fun_name, fn_eval)
    raise ValueError(f"Unsupported op: {op}")


def find_all_calls(expr, fun_name, out):
    if isinstance(expr, list) and len(expr) > 0:
        if expr[0] == fun_name:
            out.append(expr[1:])
        for sub in expr[1:]:
            find_all_calls(sub, fun_name, out)


def eval_term(term, arg_env):
    if isinstance(term, str):
        if term in arg_env:
            return arg_env[term]
        return int(term)
    op = term[0]
    a = eval_term(term[1], arg_env)
    b = eval_term(term[2], arg_env)
    if op == '+':
        return a + b
    if op == '-':
        return a - b
    if op == '*':
        return a * b
    if op == 'mod':
        if b == 0:
            return None
        return a % abs(b)
    raise ValueError(f"Unsupported term op: {op}")


def eval_pred(pred, arg_env):
    op, a, b = pred
    va = eval_term(a, arg_env)
    vb = eval_term(b, arg_env)
    if va is None or vb is None:
        return False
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


def parse_spec(bmExpr, SynFunExpr):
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

    int_atoms = []
    int_ops = []
    bool_ops = []
    has_ite = False
    has_and = False
    for nt in SynFunExpr[4]:
        nt_type = nt[1]
        for prod in nt[2]:
            p = norm_atom(prod)
            if nt_type == 'Int':
                if isinstance(p, str):
                    int_atoms.append(p)
                elif isinstance(p, list):
                    if p[0] == 'ite':
                        has_ite = True
                    elif p[0] in ('+', '-', '*', 'mod'):
                        int_ops.append(p[0])
            elif nt_type == 'Bool':
                if isinstance(p, list):
                    if p[0] in ('<', '<=', '>', '>=', '='):
                        bool_ops.append(p[0])
                    elif p[0] == 'and':
                        has_and = True

    return {
        'fun_name': fun_name,
        'arg_names': arg_names,
        'FuncDefineStr': FuncDefineStr,
        'constraints': constraints,
        'var_names': var_names,
        'int_atoms': list(dict.fromkeys(int_atoms)),
        'int_ops': list(dict.fromkeys(int_ops)),
        'bool_ops': list(dict.fromkeys(bool_ops)),
        'has_ite': has_ite,
        'has_and': has_and,
    }


def synthesize_bottom_up_oe(spec, checker):
    """Bottom-up observational-equivalence enumerator for non-ite Int grammars (e.g. three.sl, tutorial.sl)."""
    fun_name = spec['fun_name']
    arg_names = spec['arg_names']
    FuncDefineStr = spec['FuncDefineStr']
    constraints = spec['constraints']
    var_names = spec['var_names']
    atoms = spec['int_atoms']
    ops = spec['int_ops']

    def build_prog(body_expr):
        return FuncDefineStr[:-1] + ' ' + translator.toString(body_expr) + FuncDefineStr[-1]

    # Sample variable environments for fast filtering & observational equivalence
    n_vars = len(var_names)
    diverse_points = [
        (0, 1, 2, 3, -1),
        (1, 2, 3, -2, 4),
        (2, 5, 1, 4, -3),
        (-1, 3, 4, 2, 5),
        (3, -2, 5, 1, 0),
        (4, 1, -3, 5, 2),
        (5, 0, 2, -1, 3),
        (-3, -1, 2, 4, 1),
        (7, 3, 1, 2, -2),
        (2, -4, 6, 3, 1),
    ]
    test_var_envs = []
    if n_vars == 1:
        for v in [0, 1, 2, 3, 5, 7, 11, -3]:
            test_var_envs.append({var_names[0]: v})
    else:
        for pt in diverse_points:
            test_var_envs.append({var_names[k]: pt[k % len(pt)] for k in range(n_vars)})

    # Sample argument environments for OE signature
    n_args = len(arg_names)
    oe_arg_envs = []
    if n_args == 1:
        for v in [0, 1, 2, 3, 4, 5, 7, 11, -2]:
            oe_arg_envs.append({arg_names[0]: v})
    else:
        for pt in diverse_points:
            oe_arg_envs.append({arg_names[k]: pt[k % len(pt)] for k in range(n_args)})

    def passes_fast_checks(expr):
        def fn_eval(arg_vals):
            val = eval_term(expr, dict(zip(arg_names, arg_vals)))
            if val is None:
                raise ZeroDivisionError()
            return val
        try:
            for venv in test_var_envs:
                for c in constraints:
                    if not eval_sexp_with_fn(c, venv, fun_name, fn_eval):
                        return False
        except ZeroDivisionError:
            return False
        return True

    seen_sigs = set()
    bank = []

    def try_add(expr):
        sig = tuple(eval_term(expr, env) for env in oe_arg_envs)
        if any(v is None for v in sig):
            return None
        if sig in seen_sigs:
            return None
        seen_sigs.add(sig)
        bank.append(expr)
        if passes_fast_checks(expr):
            prog = build_prog(expr)
            if checker.check(prog) is None:
                return prog
        return None

    for a in atoms:
        res = try_add(a)
        if res is not None:
            return res

    for _depth in range(3):
        prev = list(bank)
        for op in ops:
            commutative = op in ('+', '*')
            for i, e1 in enumerate(prev):
                j_start = i if commutative else 0
                for j in range(j_start, len(prev)):
                    e2 = prev[j]
                    if op == 'mod' and isinstance(e2, str) and e2 == '0':
                        continue
                    res = try_add([op, e1, e2])
                    if res is not None:
                        return res
    return None


def make_repeated_sum(atom, k):
    # Build balanced binary tree of k copies of atom using '+'
    if k == 1:
        return atom
    half = k // 2
    left = make_repeated_sum(atom, half)
    right = make_repeated_sum(atom, k - half)
    return ['+', left, right]


def synthesize_cegis_dt(spec, checker):
    if not spec['has_ite'] or not spec['int_atoms'] or not spec['bool_ops']:
        return None

    fun_name = spec['fun_name']
    arg_names = spec['arg_names']
    FuncDefineStr = spec['FuncDefineStr']
    constraints = spec['constraints']
    var_names = spec['var_names']
    int_atoms = spec['int_atoms']
    int_ops = spec['int_ops']
    bool_ops = spec['bool_ops']

    # Build candidate terms
    terms = list(int_atoms)
    var_terms = [t for t in int_atoms if t in arg_names]
    const_terms = [t for t in int_atoms if t not in arg_names]

    if len(arg_names) <= 2:
        if '+' in int_ops:
            for i, a in enumerate(var_terms):
                for j in range(i, len(var_terms)):
                    terms.append(['+', a, var_terms[j]])
        if '-' in int_ops:
            for a in var_terms:
                for b in var_terms:
                    if a != b:
                        terms.append(['-', a, b])
        if len(arg_names) == 1 and '+' in int_ops:
            # Add k*x terms (e.g. 10*x for s1.sl)
            x = arg_names[0]
            for k in (2, 3, 5, 10):
                terms.append(make_repeated_sum(x, k))

    # Build candidate predicates
    has_and = spec['has_and']

    preds = []
    if len(arg_names) > 2:
        if has_and and '>=' in bool_ops:
            for a in var_terms:
                for b in var_terms:
                    if a != b:
                        preds.append(['>=', a, b])
        elif has_and and '<=' in bool_ops:
            for a in var_terms:
                for b in var_terms:
                    if a != b:
                        preds.append(['<=', a, b])
        else:
            pred_op = '<=' if '<=' in bool_ops else ('<' if '<' in bool_ops else bool_ops[0])
            for i, a in enumerate(var_terms):
                for j, b in enumerate(var_terms):
                    if i < j:
                        preds.append([pred_op, a, b])
                        if pred_op in ('<', '>'):
                            preds.append([pred_op, b, a])
    else:
        # Small arity (s1, s2, s3, max2, array_search_2): include var-vs-var & term-vs-const predicates
        ops_to_use = [op for op in ('<=', '=', '<', '>=', '>') if op in bool_ops]
        for op in ops_to_use:
            for i, a in enumerate(var_terms):
                for j, b in enumerate(var_terms):
                    if i < j:
                        preds.append([op, a, b])
                        if op in ('<', '>'):
                            preds.append([op, b, a])
        if len(arg_names) == 1:
            pred_op = '<=' if '<=' in bool_ops else bool_ops[0]
            cand_lhs = [t for t in terms if t not in const_terms]
            for lhs in cand_lhs:
                for c in const_terms:
                    preds.append([pred_op, lhs, c])
                    if '=' in bool_ops:
                        preds.append(['=', lhs, c])

    # Classify constraints into point-specific (constant call args) vs general (variable call args)
    const_constraints = []  # list of (arg_tuple, constraint_expr)
    general_constraints = []
    general_call_args = None
    for c in constraints:
        calls = []
        find_all_calls(c, fun_name, calls)
        if not calls:
            continue
        is_const = all(
            all(isinstance(a, tuple) or (isinstance(a, str) and a not in var_names) for a in call)
            for call in calls
        )
        if is_const and len(calls) == 1:
            arg_tup = tuple(eval_sexp_with_fn(a, {}, fun_name, lambda _: 0) for a in calls[0])
            const_constraints.append((arg_tup, c))
        else:
            general_constraints.append(c)
            if general_call_args is None:
                general_call_args = calls[0]

    if general_call_args is None:
        general_call_args = var_names

    def build_prog(body_expr):
        return FuncDefineStr[:-1] + ' ' + translator.toString(body_expr) + FuncDefineStr[-1]

    def valid_terms_for_point(var_env, arg_env):
        arg_tup = tuple(arg_env[a] for a in arg_names)
        valid = set()
        for idx, t in enumerate(terms):
            val = eval_term(t, arg_env)
            if val is None:
                continue
            ok = True
            # Check matching constant-arg constraints
            for ctup, cc in const_constraints:
                if ctup == arg_tup:
                    if not eval_sexp_with_fn(cc, var_env, fun_name, lambda _args, v=val: v):
                        ok = False
                        break
            if not ok:
                continue
            # Check general constraints
            for gc in general_constraints:
                if not eval_sexp_with_fn(gc, var_env, fun_name, lambda _args, v=val: v):
                    ok = False
                    break
            if ok:
                valid.add(idx)
        return valid

    def fold_and(plist):
        res = plist[0]
        for p in plist[1:]:
            res = ['and', res, p]
        return res

    def learn_tree(indices, pts_valid, pts_arg_envs):
        common = set(pts_valid[indices[0]])
        for idx in indices[1:]:
            common &= pts_valid[idx]
            if not common:
                break
        if common:
            return terms[min(common)]

        # If 'and' is available in the grammar, try learning a compact conjunctive decision-list rule first
        if has_and and len(arg_names) > 2:
            term_freq = {}
            for idx in indices:
                for tid in pts_valid[idx]:
                    term_freq[tid] = term_freq.get(tid, 0) + 1
            for tid, _cnt in sorted(term_freq.items(), key=lambda kv: (-kv[1], kv[0])):
                pos = [idx for idx in indices if tid in pts_valid[idx]]
                neg = [idx for idx in indices if tid not in pts_valid[idx]]
                if not pos or not neg:
                    continue
                valid_preds = [p for p in preds if all(eval_pred(p, pts_arg_envs[i]) for i in pos)]
                rem_neg = set(neg)
                chosen = []
                while rem_neg:
                    best_p = None
                    best_elim = 0
                    for p in valid_preds:
                        elim = sum(1 for i in rem_neg if not eval_pred(p, pts_arg_envs[i]))
                        if elim > best_elim:
                            best_elim = elim
                            best_p = p
                    if best_p is None:
                        break
                    chosen.append(best_p)
                    rem_neg = {i for i in rem_neg if eval_pred(best_p, pts_arg_envs[i])}
                if not rem_neg and chosen:
                    return ['ite', fold_and(chosen), terms[tid], learn_tree(neg, pts_valid, pts_arg_envs)]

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
        left = learn_tree(t_idx, pts_valid, pts_arg_envs)
        right = learn_tree(f_idx, pts_valid, pts_arg_envs)
        return ['ite', best_pred, left, right]

    pts_valid = []
    pts_arg_envs = []
    seen_pts = set()

    def add_point(var_env, arg_env):
        key = tuple(arg_env[a] for a in arg_names)
        if key in seen_pts:
            return False
        vt = valid_terms_for_point(var_env, arg_env)
        if not vt:
            return False
        seen_pts.add(key)
        pts_valid.append(vt)
        pts_arg_envs.append(arg_env)
        return True

    # Seed any constant-arg constraint points upfront (e.g. f(0)=0..f(5)=50 in s1.sl)
    for ctup, _cc in const_constraints:
        aenv = dict(zip(arg_names, ctup))
        venv = dict(zip(var_names, ctup)) if len(var_names) == len(ctup) else {v: 0 for v in var_names}
        add_point(venv, aenv)

    cand_expr = learn_tree(list(range(len(pts_valid))), pts_valid, pts_arg_envs) if pts_valid else terms[0]

    for _ in range(500):
        prog_str = build_prog(cand_expr)
        cex = checker.check(prog_str)
        if cex is None:
            return prog_str
        var_env = {}
        for v in var_names:
            mv = cex.eval(checker.VarTable[v], model_completion=True)
            var_env[v] = mv.as_long()
        arg_env = {}
        for aname, carg in zip(arg_names, general_call_args):
            arg_env[aname] = eval_sexp_with_fn(carg, var_env, fun_name, lambda _: 0)
        if not add_point(var_env, arg_env):
            return None
        cand_expr = learn_tree(list(range(len(pts_valid))), pts_valid, pts_arg_envs)

    return None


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

    spec = parse_spec(bmExpr, SynFunExpr)
    if spec['has_ite']:
        ans = synthesize_cegis_dt(spec, checker)
    else:
        ans = synthesize_bottom_up_oe(spec, checker)

    if ans is None:
        sys.exit(1)
    print(ans)
