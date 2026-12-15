package core;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;

import soot.Local;
import soot.SootField;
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
import soot.jimple.InvokeExpr;
import soot.jimple.NewArrayExpr;
import soot.jimple.NewExpr;
import soot.jimple.NewMultiArrayExpr;
import soot.jimple.ParameterRef;
import soot.jimple.ReturnStmt;
import soot.jimple.StaticFieldRef;
import soot.jimple.ThisRef;

public class Anderson {
	static class AssignConstraint {
		final Local from, to;
		AssignConstraint(Local from, Local to) {
			this.from = from;
			this.to = to;
		}
	}

	static class NewConstraint {
		final Local to;
		final int allocId;
		NewConstraint(int allocId, Local to) {
			this.allocId = allocId;
			this.to = to;
		}
	}

	static class StoreFieldConstraint {
		final Local base;
		final String fieldKey;
		final Local from;
		StoreFieldConstraint(Local base, String fieldKey, Local from) {
			this.base = base;
			this.fieldKey = fieldKey;
			this.from = from;
		}
	}

	static class LoadFieldConstraint {
		final Local base;
		final String fieldKey;
		final Local to;
		LoadFieldConstraint(Local base, String fieldKey, Local to) {
			this.base = base;
			this.fieldKey = fieldKey;
			this.to = to;
		}
	}

	static class StaticStoreConstraint {
		final SootField field;
		final Local from;
		StaticStoreConstraint(SootField field, Local from) {
			this.field = field;
			this.from = from;
		}
	}

	static class StaticLoadConstraint {
		final SootField field;
		final Local to;
		StaticLoadConstraint(SootField field, Local to) {
			this.field = field;
			this.to = to;
		}
	}

	private final List<AssignConstraint> assignConstraints = new ArrayList<AssignConstraint>();
	private final List<NewConstraint> newConstraints = new ArrayList<NewConstraint>();
	private final List<StoreFieldConstraint> storeFieldConstraints = new ArrayList<StoreFieldConstraint>();
	private final List<LoadFieldConstraint> loadFieldConstraints = new ArrayList<LoadFieldConstraint>();
	private final List<StaticStoreConstraint> staticStoreConstraints = new ArrayList<StaticStoreConstraint>();
	private final List<StaticLoadConstraint> staticLoadConstraints = new ArrayList<StaticLoadConstraint>();

	private final Map<Local, TreeSet<Integer>> pts = new HashMap<Local, TreeSet<Integer>>();
	private final Map<String, TreeSet<Integer>> fieldPts = new HashMap<String, TreeSet<Integer>>();
	private final Map<SootField, TreeSet<Integer>> staticFieldPts = new HashMap<SootField, TreeSet<Integer>>();

	private int nextInternalAllocId = -1;

	int freshInternalAllocId() {
		return nextInternalAllocId--;
	}

	void addAssignConstraint(Local from, Local to) {
		if (from != null && to != null && from != to) {
			assignConstraints.add(new AssignConstraint(from, to));
		}
	}

	void addNewConstraint(int alloc, Local to) {
		if (to != null) {
			newConstraints.add(new NewConstraint(alloc, to));
		}
	}

	void addStoreFieldConstraint(Local base, String fieldKey, Local from) {
		if (base != null && fieldKey != null && from != null) {
			storeFieldConstraints.add(new StoreFieldConstraint(base, fieldKey, from));
		}
	}

	void addLoadFieldConstraint(Local base, String fieldKey, Local to) {
		if (base != null && fieldKey != null && to != null) {
			loadFieldConstraints.add(new LoadFieldConstraint(base, fieldKey, to));
		}
	}

	void addStaticStoreConstraint(SootField field, Local from) {
		if (field != null && from != null) {
			staticStoreConstraints.add(new StaticStoreConstraint(field, from));
		}
	}

	void addStaticLoadConstraint(SootField field, Local to) {
		if (field != null && to != null) {
			staticLoadConstraints.add(new StaticLoadConstraint(field, to));
		}
	}

	private TreeSet<Integer> getOrCreateLocalPts(Local l) {
		TreeSet<Integer> set = pts.get(l);
		if (set == null) {
			set = new TreeSet<Integer>();
			pts.put(l, set);
		}
		return set;
	}

	private TreeSet<Integer> getOrCreateFieldPts(int objId, String fieldKey) {
		String key = objId + "#" + fieldKey;
		TreeSet<Integer> set = fieldPts.get(key);
		if (set == null) {
			set = new TreeSet<Integer>();
			fieldPts.put(key, set);
		}
		return set;
	}

	private TreeSet<Integer> getOrCreateStaticPts(SootField f) {
		TreeSet<Integer> set = staticFieldPts.get(f);
		if (set == null) {
			set = new TreeSet<Integer>();
			staticFieldPts.put(f, set);
		}
		return set;
	}

	void run() {
		for (NewConstraint nc : newConstraints) {
			getOrCreateLocalPts(nc.to).add(nc.allocId);
		}

		boolean changed = true;
		while (changed) {
			changed = false;

			for (AssignConstraint ac : assignConstraints) {
				TreeSet<Integer> src = pts.get(ac.from);
				if (src == null || src.isEmpty()) continue;
				if (getOrCreateLocalPts(ac.to).addAll(src)) {
					changed = true;
				}
			}

			for (StoreFieldConstraint sc : storeFieldConstraints) {
				TreeSet<Integer> baseSet = pts.get(sc.base);
				TreeSet<Integer> srcSet = pts.get(sc.from);
				if (baseSet == null || baseSet.isEmpty() || srcSet == null || srcSet.isEmpty()) continue;
				List<Integer> baseSnap = new ArrayList<Integer>(baseSet);
				List<Integer> srcSnap = new ArrayList<Integer>(srcSet);
				for (Integer objId : baseSnap) {
					if (getOrCreateFieldPts(objId, sc.fieldKey).addAll(srcSnap)) {
						changed = true;
					}
				}
			}

			for (LoadFieldConstraint lc : loadFieldConstraints) {
				TreeSet<Integer> baseSet = pts.get(lc.base);
				if (baseSet == null || baseSet.isEmpty()) continue;
				List<Integer> baseSnap = new ArrayList<Integer>(baseSet);
				TreeSet<Integer> dstSet = getOrCreateLocalPts(lc.to);
				for (Integer objId : baseSnap) {
					TreeSet<Integer> fSet = fieldPts.get(objId + "#" + lc.fieldKey);
					if (fSet != null && !fSet.isEmpty()) {
						if (dstSet.addAll(new ArrayList<Integer>(fSet))) {
							changed = true;
						}
					}
				}
			}

			for (StaticStoreConstraint ssc : staticStoreConstraints) {
				TreeSet<Integer> srcSet = pts.get(ssc.from);
				if (srcSet == null || srcSet.isEmpty()) continue;
				if (getOrCreateStaticPts(ssc.field).addAll(srcSet)) {
					changed = true;
				}
			}

			for (StaticLoadConstraint slc : staticLoadConstraints) {
				TreeSet<Integer> fSet = staticFieldPts.get(slc.field);
				if (fSet == null || fSet.isEmpty()) continue;
				if (getOrCreateLocalPts(slc.to).addAll(fSet)) {
					changed = true;
				}
			}
		}
	}

	TreeSet<Integer> getPointsToSet(Local local) {
		TreeSet<Integer> res = new TreeSet<Integer>();
		TreeSet<Integer> raw = pts.get(local);
		if (raw != null) {
			for (Integer id : raw) {
				if (id > 0) {
					res.add(id);
				}
			}
		}
		return res;
	}
}
