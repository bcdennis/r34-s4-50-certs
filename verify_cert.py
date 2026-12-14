#!/usr/bin/env python3
"""
Standalone, zero-dependency verifier for exact Boolean circuit lower-bound certificates
in either the free-complement binary basis B(f) or the monotone binary basis B_mon(f).

Every deduction step is checked independently from first principles against explicit
variable bijections and complete signed first-gate enumeration.
"""
import json
import sys
from collections import deque


def normalize_cnf(clauses):
    """Normalize a positive CNF (list of frozensets of var ints) to minimal clauses."""
    cl = [frozenset(c) for c in clauses]
    for c in cl:
        if len(c) == 0:
            return (frozenset(),)  # constant 0
    if not cl:
        return ()  # constant 1
    cl = sorted(set(cl), key=lambda c: (len(c), sorted(c)))
    keep = []
    for c in cl:
        if not any(k <= c for k in keep):
            keep.append(c)
    keep.sort(key=lambda c: (len(c), sorted(c)))
    return tuple(keep)


def is_const(cnf):
    return len(cnf) == 0 or (len(cnf) == 1 and len(cnf[0]) == 0)


def ess_vars(cnf):
    if is_const(cnf):
        return []
    s = set()
    for c in cnf:
        s.update(c)
    return sorted(s)


def restrict_var(cnf, v, val):
    if val == 1:
        return normalize_cnf([c for c in cnf if v not in c])
    else:
        return normalize_cnf([c - {v} for c in cnf])


def apply_perm(cnf, perm):
    """Apply explicit variable bijection perm (dict old_var -> new_var) and normalize."""
    ev = ess_vars(cnf)
    if len(perm) != len(ev):
        raise ValueError(f"Permutation domain size {len(perm)} != ess_vars {len(ev)}")
    if set(perm.keys()) != set(ev):
        raise ValueError("Permutation keys do not match essential variables")
    if len(set(perm.values())) != len(ev):
        raise ValueError("Permutation is not injective")
    return normalize_cnf([frozenset(perm[v] for v in c) for c in cnf])


def is_read_once(cnf):
    """Exact read-once test for a normalized positive CNF (minimal prime implicates)."""
    ev = ess_vars(cnf)
    n = len(ev)
    if n <= 1:
        return True
    adj = {v: set() for v in ev}
    for c in cnf:
        for u in c:
            adj[u].update(c - {u})

    # 1. Connected components (AND split)
    vis = set()
    q = deque([ev[0]])
    vis.add(ev[0])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in vis:
                vis.add(w)
                q.append(w)
    if len(vis) < n:
        f1 = normalize_cnf([c for c in cnf if c & vis])
        f2 = normalize_cnf([c for c in cnf if not (c & vis)])
        return is_read_once(f1) and is_read_once(f2)

    # 2. Complement connected components (OR split)
    ev_set = set(ev)
    cvis = set()
    q = deque([ev[0]])
    cvis.add(ev[0])
    while q:
        u = q.popleft()
        for w in ev_set - adj[u] - {u}:
            if w not in cvis:
                cvis.add(w)
                q.append(w)
    if len(cvis) == n:
        return False

    maskA = cvis
    maskB = ev_set - cvis
    cA, cB = set(), set()
    for c in cnf:
        a = c & maskA
        b = c & maskB
        if not a or not b:
            return False
        cA.add(a)
        cB.add(b)
    if len(cA) * len(cB) != len(cnf):
        return False
    fA = normalize_cnf(cA)
    fB = normalize_cnf(cB)
    if len(fA) != len(cA) or len(fB) != len(cB):
        return False
    return is_read_once(fA) and is_read_once(fB)


def match_child(sub_cnf, child_ref, verified):
    """Verify sub_cnf matches child_ref (either id or [id, perm_dict]) and return child's proved bound."""
    if isinstance(child_ref, int):
        cid = child_ref
        perm = None
    else:
        cid, raw_perm = child_ref
        perm = {int(k): int(v) for k, v in raw_perm.items()}
    if cid not in verified:
        raise ValueError(f"Reference to unverified or forward node {cid}")
    target_cnf, target_lb = verified[cid]
    mapped = sub_cnf if perm is None else apply_perm(sub_cnf, perm)
    if mapped != target_cnf:
        raise ValueError(f"Child CNF mismatch for node {cid}: got {mapped}, expected {target_cnf}")
    return target_lb


def verify_file(path):
    with open(path, "r") as f:
        header = json.loads(f.readline())
        mode = header["mode"]
        assert mode in ("free_complement", "monotone"), f"Invalid mode: {mode}"
        expected_root_cnf = normalize_cnf(header["root_clauses"])
        expected_target = int(header["target"])

        verified = {}  # id -> (cnf, lb)
        rule_counts = {}
        total_first_gate_cases = 0

        for lineno, line in enumerate(f, start=2):
            line = line.strip()
            if not line:
                continue
            rec = json.loads(line)
            nid = int(rec["id"])
            assert nid not in verified, f"Duplicate node id {nid}"
            cnf = normalize_cnf(rec["clauses"])
            lb = int(rec["lb"])
            rule = rec["rule"]
            args = rec.get("args", {})
            rule_counts[rule] = rule_counts.get(rule, 0) + 1

            ev = ess_vars(cnf)
            nev = len(ev)

            if rule == "BASE_CONST":
                assert lb <= 0
            elif rule == "BASE_ESS":
                assert not is_const(cnf) and nev >= 1
                assert lb <= nev - 1
            elif rule == "BASE_NON_RO":
                assert not is_const(cnf) and nev >= 4
                assert not is_read_once(cnf), f"Node {nid} claimed non-read-once but IS read-once!"
                assert lb <= nev
            elif rule == "REDUCE_UNIT":
                v = int(args["v"])
                assert len(cnf) >= 2 and frozenset([v]) in cnf
                sub = restrict_var(cnf, v, 1)
                clb = match_child(sub, args["child"], verified)
                assert lb <= clb + 1
            elif rule == "REDUCE_DUP":
                u, v = int(args["u"]), int(args["v"])
                assert u != v and u in ev and v in ev
                inc_u = [i for i, c in enumerate(cnf) if u in c]
                inc_v = [i for i, c in enumerate(cnf) if v in c]
                assert inc_u == inc_v and len(inc_u) >= 1
                sub = restrict_var(cnf, v, 0)
                clb = match_child(sub, args["child"], verified)
                assert lb <= clb + 1
            elif rule == "REDUCE_RO_COMP":
                comp_vars = set(int(x) for x in args["comp_vars"])
                assert len(comp_vars) >= 1 and comp_vars < set(ev)
                comp_cl = [c for c in cnf if c & comp_vars]
                rest_cl = [c for c in cnf if not (c & comp_vars)]
                assert len(comp_cl) >= 1 and len(rest_cl) >= 1
                # Must be completely variable-disjoint!
                for c in comp_cl:
                    assert c <= comp_vars, f"Component not disjoint at node {nid}"
                comp_cnf = normalize_cnf(comp_cl)
                rest_cnf = normalize_cnf(rest_cl)
                assert len(ess_vars(comp_cnf)) == len(comp_vars)
                assert is_read_once(comp_cnf), f"Peeled component at node {nid} is not read-once!"
                clb = match_child(rest_cnf, args["child"], verified)
                assert lb <= clb + len(comp_vars)
            elif rule == "PIN_1":
                v, val = int(args["v"]), int(args["val"])
                assert nev >= 2 and v in ev and val in (0, 1)
                sub = restrict_var(cnf, v, val)
                clb = match_child(sub, args["child"], verified)
                assert lb <= clb + 1
            elif rule == "SPLIT_2":
                v = int(args["v"])
                assert v in ev
                sub0 = restrict_var(cnf, v, 0)
                sub1 = restrict_var(cnf, v, 1)
                assert not is_const(sub0) and not is_const(sub1)
                clb0 = match_child(sub0, args["child0"], verified)
                clb1 = match_child(sub1, args["child1"], verified)
                assert lb <= min(clb0, clb1) + 2
            elif rule == "FIRST_GATE":
                assert nev >= 2
                # Precompute single-var restrictions
                r0 = {v: restrict_var(cnf, v, 0) for v in ev}
                r1 = {v: restrict_var(cnf, v, 1) for v in ev}
                ev0 = {v: set(ess_vars(r0[v])) for v in ev}
                ev1 = {v: set(ess_vars(r1[v])) for v in ev}

                cases_map = args["cases"]
                signs = [(0, 0), (1, 1)] if mode == "monotone" else [(0, 0), (0, 1), (1, 0), (1, 1)]
                for i in range(nev):
                    x = ev[i]
                    for j in range(i + 1, nev):
                        y = ev[j]
                        for a, b in signs:
                            total_first_gate_cases += 1
                            ckey = f"{x},{a},{y},{b}"
                            if ckey not in cases_map:
                                raise ValueError(f"Node {nid} missing first-gate case {ckey}")
                            w = cases_map[ckey]
                            fx_c = r0[x] if a == 0 else r1[x]
                            fy_c = r0[y] if b == 0 else r1[y]
                            fx_nc = r1[x] if a == 0 else r0[x]
                            fy_nc = r1[y] if b == 0 else r0[y]
                            dx = 2 if x in (ev0[y] if b == 0 else ev1[y]) else 1
                            dy = 2 if y in (ev0[x] if a == 0 else ev1[x]) else 1

                            kind = w["k"]
                            if kind == "CTRL_X":
                                assert not is_const(fx_c)
                                clb = match_child(fx_c, w["c"], verified)
                                assert lb <= clb + dx + 1
                            elif kind == "CTRL_Y":
                                assert not is_const(fy_c)
                                clb = match_child(fy_c, w["c"], verified)
                                assert lb <= clb + dy + 1
                            elif kind == "NCTRL_X":
                                assert dx == 2 and not is_const(fx_nc)
                                clb = match_child(fx_nc, w["c"], verified)
                                assert lb <= clb + 2
                            elif kind == "NCTRL_Y":
                                assert dy == 2 and not is_const(fy_nc)
                                clb = match_child(fy_nc, w["c"], verified)
                                assert lb <= clb + 2
                            elif kind == "SPLIT_POL_X":
                                assert dx == 2 and not is_const(fx_c) and not is_const(fx_nc)
                                clb_c = match_child(fx_c, w["c1"], verified)
                                clb_nc = match_child(fx_nc, w["c2"], verified)
                                assert lb <= min(clb_c + 4, clb_nc + 3)
                            elif kind == "SPLIT_POL_Y":
                                assert dy == 2 and not is_const(fy_c) and not is_const(fy_nc)
                                clb_c = match_child(fy_c, w["c1"], verified)
                                clb_nc = match_child(fy_nc, w["c2"], verified)
                                assert lb <= min(clb_c + 4, clb_nc + 3)
                            elif kind == "PAIR_XY":
                                cval, dval = int(w["cx"]), int(w["cy"])
                                assert cval in (0, 1) and dval in (0, 1)
                                sub_xy = restrict_var(r0[x] if cval == 0 else r1[x], y, dval)
                                assert not is_const(sub_xy)
                                clb = match_child(sub_xy, w["c"], verified)
                                assert lb <= clb + dx + dy
                            elif kind == "MON_DICHOT_5":
                                # Monotone 5-Gate Dichotomy Lemma (only valid in monotone mode, a == b, dx == dy == 2):
                                # Requires: x_nc >= lb-3, y_nc >= lb-3, (x_c or y_c) >= lb-5, and (x_nc, y_nc) >= lb-5.
                                assert mode == "monotone" and a == b and dx == 2 and dy == 2
                                assert not is_const(fx_nc) and not is_const(fy_nc)
                                lb_xnc = match_child(fx_nc, w["x_nc"], verified)
                                lb_ync = match_child(fy_nc, w["y_nc"], verified)
                                ctrl_side = w.get("ctrl_side", "x")
                                if ctrl_side == "x":
                                    assert not is_const(fx_c)
                                    lb_c = match_child(fx_c, w["ctrl"], verified)
                                else:
                                    assert not is_const(fy_c)
                                    lb_c = match_child(fy_c, w["ctrl"], verified)
                                sub_nc_nc = restrict_var(fx_nc, y, 1 - b)
                                assert not is_const(sub_nc_nc)
                                lb_nc2 = match_child(sub_nc_nc, w["nc_nc"], verified)
                                assert lb <= min(lb_xnc + 3, lb_ync + 3, lb_c + 5, lb_nc2 + 5)
                            else:
                                raise ValueError(f"Unknown first-gate witness kind: {kind}")
            else:
                raise ValueError(f"Unknown rule: {rule}")

            verified[nid] = (cnf, lb)

        root_id = int(header["root_id"])
        assert root_id in verified, "Root node missing"
        rcnf, rlb = verified[root_id]
        assert rcnf == expected_root_cnf, "Root CNF mismatch!"
        assert rlb >= expected_target, f"Root LB {rlb} < expected {expected_target}"
        print(f"VERIFIED OK [{mode}]: {header.get('name', path)} -> LB >= {rlb}")
        print(f"  Declarations: {len(verified)}, First-gate cases checked: {total_first_gate_cases}")
        print(f"  Rules: {rule_counts}")


if __name__ == "__main__":
    verify_file(sys.argv[1])
