package core;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.Map.Entry;
import java.util.TreeMap;
import java.util.TreeSet;

import soot.Body;
import soot.Local;
import soot.MethodOrMethodContext;
import soot.Scene;
import soot.SceneTransformer;
import soot.SootMethod;
import soot.Unit;
import soot.Value;
import soot.jimple.ArrayRef;
import soot.jimple.AssignStmt;
import soot.jimple.CastExpr;
import soot.jimple.DefinitionStmt;
import soot.jimple.IdentityStmt;
import soot.jimple.InstanceFieldRef;
import soot.jimple.InstanceInvokeExpr;
import soot.jimple.IntConstant;
import soot.jimple.InvokeExpr;
import soot.jimple.InvokeStmt;
import soot.jimple.NewArrayExpr;
import soot.jimple.NewExpr;
import soot.jimple.NewMultiArrayExpr;
import soot.jimple.ParameterRef;
import soot.jimple.ReturnStmt;
import soot.jimple.StaticFieldRef;
import soot.jimple.Stmt;
import soot.jimple.ThisRef;
import soot.jimple.toolkits.callgraph.CallGraph;
import soot.jimple.toolkits.callgraph.Edge;
import soot.jimple.toolkits.callgraph.ReachableMethods;
import soot.util.queue.QueueReader;

public class WholeProgramTransformer extends SceneTransformer {

	static class MethodSummary {
		Local thisLocal;
		Map<Integer, Local> paramLocals = new HashMap<Integer, Local>();
		List<Local> returnLocals = new ArrayList<Local>();
	}

	@Override
	protected void internalTransform(String arg0, Map<String, String> arg1) {
		TreeMap<Integer, Local> queries = new TreeMap<Integer, Local>();
		Anderson anderson = new Anderson();
		CallGraph cg = Scene.v().getCallGraph();

		List<SootMethod> methods = new ArrayList<SootMethod>();
		Map<SootMethod, MethodSummary> summaries = new HashMap<SootMethod, MethodSummary>();

		ReachableMethods reachableMethods = Scene.v().getReachableMethods();
		QueueReader<MethodOrMethodContext> qr = reachableMethods.listener();
		while (qr.hasNext()) {
			SootMethod sm = qr.next().method();
			if (!sm.hasActiveBody()) continue;
			if (sm.getDeclaringClass().isJavaLibraryClass()) continue;
			methods.add(sm);
			MethodSummary ms = new MethodSummary();
			Body body = sm.getActiveBody();
			for (Unit u : body.getUnits()) {
				if (u instanceof IdentityStmt) {
					IdentityStmt is = (IdentityStmt) u;
					if (is.getLeftOp() instanceof Local) {
						Local l = (Local) is.getLeftOp();
						Value rhs = is.getRightOp();
						if (rhs instanceof ThisRef) {
							ms.thisLocal = l;
						} else if (rhs instanceof ParameterRef) {
							ms.paramLocals.put(((ParameterRef) rhs).getIndex(), l);
						}
					}
				} else if (u instanceof ReturnStmt) {
					Value rv = ((ReturnStmt) u).getOp();
					if (rv instanceof Local) {
						ms.returnLocals.add((Local) rv);
					}
				}
			}
			summaries.put(sm, ms);
		}

		for (SootMethod sm : methods) {
			int pendingAllocId = 0;
			Body body = sm.getActiveBody();
			for (Unit u : body.getUnits()) {
				if (u instanceof InvokeStmt) {
					InvokeExpr ie = ((InvokeStmt) u).getInvokeExpr();
					String sig = ie.getMethod().toString();
					if (sig.equals("<benchmark.internal.BenchmarkN: void alloc(int)>")
							|| sig.equals("<benchmark.internal.Benchmark: void alloc(int)>")) {
						pendingAllocId = ((IntConstant) ie.getArgs().get(0)).value;
						continue;
					}
					if (sig.equals("<benchmark.internal.BenchmarkN: void test(int,java.lang.Object)>")
							|| sig.equals("<benchmark.internal.Benchmark: void test(int,java.lang.Object)>")) {
						Value v = ie.getArgs().get(1);
						int id = ((IntConstant) ie.getArgs().get(0)).value;
						if (v instanceof Local) {
							queries.put(id, (Local) v);
						}
						continue;
					}
				}

				if (u instanceof AssignStmt) {
					AssignStmt as = (AssignStmt) u;
					Value lhs = as.getLeftOp();
					Value rhs = as.getRightOp();

					if (lhs instanceof Local) {
						Local l = (Local) lhs;
						if (rhs instanceof NewExpr || rhs instanceof NewArrayExpr || rhs instanceof NewMultiArrayExpr) {
							int oid = (pendingAllocId > 0) ? pendingAllocId : anderson.freshInternalAllocId();
							pendingAllocId = 0;
							anderson.addNewConstraint(oid, l);
						} else if (rhs instanceof Local) {
							anderson.addAssignConstraint((Local) rhs, l);
						} else if (rhs instanceof CastExpr) {
							Value op = ((CastExpr) rhs).getOp();
							if (op instanceof Local) {
								anderson.addAssignConstraint((Local) op, l);
							}
						} else if (rhs instanceof InstanceFieldRef) {
							InstanceFieldRef ifr = (InstanceFieldRef) rhs;
							if (ifr.getBase() instanceof Local) {
								anderson.addLoadFieldConstraint((Local) ifr.getBase(), ifr.getField().getSignature(), l);
							}
						} else if (rhs instanceof ArrayRef) {
							ArrayRef ar = (ArrayRef) rhs;
							if (ar.getBase() instanceof Local) {
								anderson.addLoadFieldConstraint((Local) ar.getBase(), "[]", l);
							}
						} else if (rhs instanceof StaticFieldRef) {
							StaticFieldRef sfr = (StaticFieldRef) rhs;
							anderson.addStaticLoadConstraint(sfr.getField(), l);
						}
					} else if (lhs instanceof InstanceFieldRef && rhs instanceof Local) {
						InstanceFieldRef ifr = (InstanceFieldRef) lhs;
						if (ifr.getBase() instanceof Local) {
							anderson.addStoreFieldConstraint((Local) ifr.getBase(), ifr.getField().getSignature(), (Local) rhs);
						}
					} else if (lhs instanceof ArrayRef && rhs instanceof Local) {
						ArrayRef ar = (ArrayRef) lhs;
						if (ar.getBase() instanceof Local) {
							anderson.addStoreFieldConstraint((Local) ar.getBase(), "[]", (Local) rhs);
						}
					} else if (lhs instanceof StaticFieldRef && rhs instanceof Local) {
						StaticFieldRef sfr = (StaticFieldRef) lhs;
						anderson.addStaticStoreConstraint(sfr.getField(), (Local) rhs);
					}
				}

				// Interprocedural call edges from Soot CallGraph
				if (u instanceof Stmt && ((Stmt) u).containsInvokeExpr()) {
					Stmt st = (Stmt) u;
					InvokeExpr ie = st.getInvokeExpr();
					Local retTarget = (u instanceof AssignStmt && ((AssignStmt) u).getLeftOp() instanceof Local)
							? (Local) ((AssignStmt) u).getLeftOp()
							: null;

					Iterator<Edge> it = cg.edgesOutOf(u);
					while (it.hasNext()) {
						Edge e = it.next();
						SootMethod callee = e.tgt();
						MethodSummary ms = summaries.get(callee);
						if (ms == null) continue;

						if (ie instanceof InstanceInvokeExpr && ms.thisLocal != null) {
							Value base = ((InstanceInvokeExpr) ie).getBase();
							if (base instanceof Local) {
								anderson.addAssignConstraint((Local) base, ms.thisLocal);
							}
						}
						for (int i = 0; i < ie.getArgCount(); i++) {
							Value arg = ie.getArg(i);
							Local pLocal = ms.paramLocals.get(i);
							if (arg instanceof Local && pLocal != null) {
								anderson.addAssignConstraint((Local) arg, pLocal);
							}
						}
						if (retTarget != null) {
							for (Local rl : ms.returnLocals) {
								anderson.addAssignConstraint(rl, retTarget);
							}
						}
					}
				}
			}
		}

		anderson.run();
		StringBuilder answer = new StringBuilder();
		for (Entry<Integer, Local> q : queries.entrySet()) {
			TreeSet<Integer> result = anderson.getPointsToSet(q.getValue());
			answer.append(q.getKey()).append(":");
			for (Integer i : result) {
				answer.append(" ").append(i);
			}
			answer.append("\n");
		}
		AnswerPrinter.printAnswer(answer.toString());
	}
}
