#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// Generates a 100% self-contained, independently checkable JSONL proof certificate for:
//   1. B(COVER(Q_4))     >= 48  (free-complement binary basis)
//   2. B_mon(COVER(Q_4)) >= 49  (monotone binary basis -> 1-NOT case)
// Combined with Kupitz's 1-NOT isolation lemma (0 NOTs impossible; >=2 NOTs => 48+2=50; 1 NOT => 49+1=50),
// this certifies C(S_4) >= 50 (improving Kupitz's 45 <= C(S_4) <= 56 to 50 <= C(S_4) <= 56)!
//
// Every single deduction step, isomorphism permutation, and signed first-gate case is explicitly written
// and checked from scratch by verify_cert.py with zero trust in C++!

struct CNF {
    vector<uint64_t> clauses;
    uint64_t ess_mask = 0;

    int normalize() {
        for (uint64_t c : clauses) if (c == 0) { clauses.assign(1, 0); ess_mask = 0; return 0; }
        if (clauses.empty()) { ess_mask = 0; return 1; }
        sort(clauses.begin(), clauses.end(), [](uint64_t a, uint64_t b) {
            int pa = __builtin_popcountll(a), pb = __builtin_popcountll(b);
            return pa != pb ? pa < pb : a < b;
        });
        clauses.erase(unique(clauses.begin(), clauses.end()), clauses.end());
        vector<uint64_t> keep; keep.reserve(clauses.size());
        for (uint64_t c : clauses) {
            bool sub = false;
            for (uint64_t k : keep) if ((k & c) == k) { sub = true; break; }
            if (!sub) keep.push_back(c);
        }
        clauses.swap(keep);
        ess_mask = 0; for (uint64_t c : clauses) ess_mask |= c;
        return 2;
    }
    CNF restrict_var(int v, int val) const {
        CNF r; uint64_t bit = 1ULL << v; r.clauses.reserve(clauses.size());
        if (val == 1) { for (uint64_t c : clauses) if (!(c & bit)) r.clauses.push_back(c); }
        else { for (uint64_t c : clauses) r.clauses.push_back(c & ~bit); }
        r.normalize(); return r;
    }
    bool is_const() const { return clauses.empty() || (clauses.size() == 1 && clauses[0] == 0); }
    bool depends_on(int v) const { return (ess_mask >> v) & 1ULL; }
    int num_ess() const { return __builtin_popcountll(ess_mask); }
};

bool is_read_once(const CNF& f) {
    int k = f.num_ess();
    if (k <= 1) return true;
    int vars[64], n = 0; uint64_t m = f.ess_mask;
    while (m) { vars[n++] = __builtin_ctzll(m); m &= m - 1; }
    int loc[64]; for (int i = 0; i < n; i++) loc[vars[i]] = i;
    uint64_t adj[64] = {0};
    for (uint64_t c : f.clauses) {
        uint64_t cm = 0, t = c;
        while (t) { cm |= 1ULL << loc[__builtin_ctzll(t)]; t &= t - 1; }
        t = cm;
        while (t) { int u = __builtin_ctzll(t); adj[u] |= cm & ~(1ULL << u); t &= t - 1; }
    }
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    uint64_t vis = 1ULL, q = 1ULL;
    while (q) { int u = __builtin_ctzll(q); q &= q - 1; uint64_t nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != all) {
        uint64_t gm = 0; for (int i = 0; i < n; i++) if ((vis >> i) & 1) gm |= 1ULL << vars[i];
        CNF f1, f2; for (uint64_t c : f.clauses) { if (c & gm) f1.clauses.push_back(c); else f2.clauses.push_back(c); }
        f1.normalize(); f2.normalize(); return is_read_once(f1) && is_read_once(f2);
    }
    uint64_t cvis = 1ULL, cq = 1ULL;
    while (cq) { int u = __builtin_ctzll(cq); cq &= cq - 1; uint64_t nxt = (~adj[u] & all) & ~cvis; cvis |= nxt; cq |= nxt; }
    if (cvis == all) return false;
    uint64_t maskA = 0, maskB = 0;
    for (int i = 0; i < n; i++) { if ((cvis >> i) & 1) maskA |= 1ULL << vars[i]; else maskB |= 1ULL << vars[i]; }
    vector<uint64_t> cA, cB;
    for (uint64_t c : f.clauses) {
        uint64_t a = c & maskA, b = c & maskB;
        if (!a || !b) return false;
        cA.push_back(a); cB.push_back(b);
    }
    sort(cA.begin(), cA.end()); cA.erase(unique(cA.begin(), cA.end()), cA.end());
    sort(cB.begin(), cB.end()); cB.erase(unique(cB.begin(), cB.end()), cB.end());
    if (cA.size() * cB.size() != f.clauses.size()) return false;
    CNF fA, fB; fA.clauses = cA; fA.normalize(); fB.clauses = cB; fB.normalize();
    if (fA.clauses.size() != cA.size() || fB.clauses.size() != cB.size()) return false;
    return is_read_once(fA) && is_read_once(fB);
}

struct CNFKey {
    vector<uint64_t> clauses;
    bool operator==(const CNFKey& o) const { return clauses == o.clauses; }
};
struct CNFKeyHash {
    size_t operator()(const CNFKey& k) const {
        size_t h = k.clauses.size();
        for (uint64_t c : k.clauses) h ^= std::hash<uint64_t>{}(c) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        return h;
    }
};

// Returns (canonical CNFKey with vars 0..n-1, perm mapping old_var -> new_var for essential vars)
pair<CNFKey, vector<pair<int,int>>> canon_with_perm(const CNF& f) {
    int vars[64], n = 0; uint64_t em = f.ess_mask;
    while (em) { vars[n++] = __builtin_ctzll(em); em &= em - 1; }
    int m = (int)f.clauses.size();
    uint64_t vcolor[64], ccolor[64], inc[64];
    for (int i = 0; i < n; i++) vcolor[i] = 1;
    for (int i = 0; i < m; i++) ccolor[i] = __builtin_popcountll(f.clauses[i]);
    for (int r = 0; r < 2; r++) {
        uint64_t nv[64], nc[64];
        for (int idx = 0; idx < n; idx++) {
            int v = vars[idx], cnt = 0;
            for (int i = 0; i < m; i++) if ((f.clauses[i] >> v) & 1ULL) inc[cnt++] = ccolor[i];
            sort(inc, inc + cnt);
            uint64_t h = vcolor[idx] * 0x9e3779b97f4a7c15ULL + cnt;
            for (int j = 0; j < cnt; j++) h = (h ^ (inc[j] + 0x517cc1b727220a95ULL)) * 0x9e3779b97f4a7c15ULL;
            nv[idx] = h;
        }
        memcpy(vcolor, nv, n * sizeof(uint64_t));
        for (int i = 0; i < m; i++) {
            int cnt = 0;
            for (int idx = 0; idx < n; idx++) if ((f.clauses[i] >> vars[idx]) & 1ULL) inc[cnt++] = vcolor[idx];
            sort(inc, inc + cnt);
            uint64_t h = ccolor[i] * 0x9e3779b97f4a7c15ULL + cnt;
            for (int j = 0; j < cnt; j++) h = (h ^ (inc[j] + 0x517cc1b727220a95ULL)) * 0x9e3779b97f4a7c15ULL;
            nc[i] = h;
        }
        memcpy(ccolor, nc, m * sizeof(uint64_t));
    }
    pair<uint64_t, int> order[64];
    for (int idx = 0; idx < n; idx++) order[idx] = {vcolor[idx], vars[idx]};
    sort(order, order + n);
    int perm[64];
    vector<pair<int,int>> pvec; pvec.reserve(n);
    for (int idx = 0; idx < n; idx++) {
        perm[order[idx].second] = idx;
        pvec.push_back({order[idx].second, idx});
    }
    vector<uint64_t> out(m);
    for (int i = 0; i < m; i++) {
        uint64_t nc_mask = 0, t = f.clauses[i];
        while (t) { nc_mask |= 1ULL << perm[__builtin_ctzll(t)]; t &= t - 1; }
        out[i] = nc_mask;
    }
    sort(out.begin(), out.end(), [](uint64_t a, uint64_t b) {
        int pa = __builtin_popcountll(a), pb = __builtin_popcountll(b);
        return pa != pb ? pa < pb : a < b;
    });
    return {CNFKey{std::move(out)}, std::move(pvec)};
}

CNF key_to_cnf(const CNFKey& k) {
    CNF f; f.clauses = k.clauses; f.normalize(); return f;
}

// Single-step exact reduction helper (so every single reduction step is recorded explicitly!)
struct RedStep {
    int kind; // 0=none, 1=unit, 2=dup, 3=ro_comp
    int u, v;
    vector<int> comp_vars;
    int delta;
    CNF next;
};

RedStep find_one_reduction(const CNF& f) {
    if (f.is_const()) return {0, -1, -1, {}, 0, f};
    // 1. Unit clause (when >= 2 clauses)
    if (f.clauses.size() >= 2) {
        for (uint64_t c : f.clauses) {
            if (__builtin_popcountll(c) == 1) {
                int v = __builtin_ctzll(c);
                return {1, -1, v, {}, 1, f.restrict_var(v, 1)};
            }
        }
    }
    // 2. Positive duplicate
    int m = (int)f.clauses.size();
    if (m <= 64) {
        uint64_t sigs[64]; int svars[64], sn = 0;
        uint64_t em = f.ess_mask;
        while (em) {
            int v = __builtin_ctzll(em); em &= em - 1;
            uint64_t sig = 0;
            for (int i = 0; i < m; i++) if ((f.clauses[i] >> v) & 1ULL) sig |= 1ULL << i;
            for (int j = 0; j < sn; j++) {
                if (sigs[j] == sig) return {2, svars[j], v, {}, 1, f.restrict_var(v, 0)};
            }
            sigs[sn] = sig; svars[sn] = v; sn++;
        }
    }
    // 3. Disjoint read-once component
    int vars[64], n = 0; uint64_t em = f.ess_mask;
    while (em) { vars[n++] = __builtin_ctzll(em); em &= em - 1; }
    if (n >= 2) {
        int loc[64]; for (int i = 0; i < n; i++) loc[vars[i]] = i;
        uint64_t adj[64] = {0};
        for (uint64_t c : f.clauses) {
            uint64_t cm = 0, t = c;
            while (t) { cm |= 1ULL << loc[__builtin_ctzll(t)]; t &= t - 1; }
            t = cm;
            while (t) { int u = __builtin_ctzll(t); adj[u] |= cm & ~(1ULL << u); t &= t - 1; }
        }
        uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        uint64_t rem = all; vector<uint64_t> comp_gmasks;
        while (rem) {
            int s = __builtin_ctzll(rem); uint64_t vis = 1ULL << s, q = 1ULL << s;
            while (q) { int u = __builtin_ctzll(q); q &= q - 1; uint64_t nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
            rem &= ~vis; uint64_t gm = 0;
            for (int i = 0; i < n; i++) if ((vis >> i) & 1) gm |= 1ULL << vars[i];
            comp_gmasks.push_back(gm);
        }
        if (comp_gmasks.size() >= 2) {
            for (uint64_t gm : comp_gmasks) {
                CNF comp, rest;
                for (uint64_t c : f.clauses) { if (c & gm) comp.clauses.push_back(c); else rest.clauses.push_back(c); }
                comp.normalize(); rest.normalize();
                if (is_read_once(comp)) {
                    vector<int> cv; uint64_t t = comp.ess_mask;
                    while (t) { cv.push_back(__builtin_ctzll(t)); t &= t - 1; }
                    return {3, -1, -1, cv, (int)cv.size(), rest};
                }
            }
        }
    }
    return {0, -1, -1, {}, 0, f};
}

pair<int, CNF> reduce_all(CNF f) {
    int saved = 0;
    while (true) {
        auto rs = find_one_reduction(f);
        if (rs.kind == 0) break;
        saved += rs.delta;
        f = std::move(rs.next);
    }
    return {saved, f};
}

int base_lb(const CNF& f) {
    if (f.is_const()) return 0;
    int n = f.num_ess();
    return (n <= 1) ? 0 : (is_read_once(f) ? (n - 1) : n);
}
int quick_lb(const CNF& f) { auto [sv, r] = reduce_all(f); return sv + base_lb(r); }

// Proof certificate node stored per canonical CNF (only for proved nodes!)
struct ChildRef {
    int node_id;
    vector<pair<int,int>> perm;
};

struct FGCase {
    int x, a, y, b;
    string kind; // CTRL_X, CTRL_Y, NCTRL_X, NCTRL_Y, SPLIT_POL_X, SPLIT_POL_Y, PAIR_XY, MON_DICHOT_5
    ChildRef c1, c2, c3, c4;
    int cx = 0, cy = 0;
    string ctrl_side;
};

struct ProofNode {
    int id;
    CNFKey key;
    int lb;
    string rule; // BASE_CONST, BASE_ESS, BASE_NON_RO, REDUCE_UNIT, REDUCE_DUP, REDUCE_RO_COMP, PIN_1, SPLIT_2, FIRST_GATE
    int u = -1, v = -1, val = -1;
    vector<int> comp_vars;
    ChildRef ch0, ch1;
    vector<FGCase> fg_cases;
};

// Local solver that records exact proofs for every proved state, and can be merged into a global DAG!
struct CertSolver {
    vector<ProofNode> nodes;
    // key -> (best_lb_proved, proof_node_id, fail_t)
    struct Entry { int lb = -1; int pid = -1; int fail_t = 1000; };
    unordered_map<CNFKey, Entry, CNFKeyHash> memo;
    uint64_t nodes_visited = 0;
    uint64_t node_limit = 2000000;
    bool hit_limit = false;

    int add_node(ProofNode&& pn) {
        int id = (int)nodes.size();
        pn.id = id;
        CNFKey k = pn.key;
        int lb = pn.lb;
        nodes.push_back(std::move(pn));
        auto& ent = memo[k];
        if (lb > ent.lb) { ent.lb = lb; ent.pid = id; }
        return id;
    }

    // Prove raw_f >= target, returning ChildRef (node_id + explicit perm from raw_f to node) or {-1, {}} on fail.
    ChildRef prove(const CNF& raw_f, int target) {
        if (target <= 0) {
            auto [k, p] = canon_with_perm(raw_f);
            auto it = memo.find(k);
            if (it != memo.end() && it->second.lb >= 0) return {it->second.pid, std::move(p)};
            ProofNode pn; pn.key = k; pn.lb = 0; pn.rule = "BASE_CONST";
            int id = add_node(std::move(pn));
            return {id, std::move(p)};
        }
        if (raw_f.is_const() || raw_f.num_ess() <= 1) return {-1, {}};

        auto [key, perm] = canon_with_perm(raw_f);
        auto it = memo.find(key);
        if (it != memo.end()) {
            if (it->second.lb >= target) return {it->second.pid, std::move(perm)};
            if (it->second.fail_t <= target) return {-1, {}};
        }

        // Work directly on canonical CNF `f` (vars 0..n-1)!
        CNF f = key_to_cnf(key);

        // 1. Check base bound
        int n = f.num_ess();
        if (n - 1 >= target) {
            ProofNode pn; pn.key = key; pn.lb = n - 1; pn.rule = "BASE_ESS";
            int id = add_node(std::move(pn));
            return {id, std::move(perm)};
        }
        if (n >= target && n >= 4 && !is_read_once(f)) {
            ProofNode pn; pn.key = key; pn.lb = n; pn.rule = "BASE_NON_RO";
            int id = add_node(std::move(pn));
            return {id, std::move(perm)};
        }

        // 2. Check one exact reduction step (unit / dup / read-once component)
        auto rs = find_one_reduction(f);
        if (rs.kind != 0) {
            ChildRef ch = prove(rs.next, target - rs.delta);
            if (ch.node_id < 0) {
                if (!hit_limit) memo[key].fail_t = min(memo[key].fail_t, target);
                return {-1, {}};
            }
            ProofNode pn; pn.key = key; pn.lb = nodes[ch.node_id].lb + rs.delta;
            pn.ch0 = std::move(ch);
            if (rs.kind == 1) { pn.rule = "REDUCE_UNIT"; pn.v = rs.v; }
            else if (rs.kind == 2) { pn.rule = "REDUCE_DUP"; pn.u = rs.u; pn.v = rs.v; }
            else { pn.rule = "REDUCE_RO_COMP"; pn.comp_vars = std::move(rs.comp_vars); }
            int id = add_node(std::move(pn));
            return {id, std::move(perm)};
        }

        if (nodes_visited >= node_limit) { hit_limit = true; return {-1, {}}; }
        nodes_visited++;

        int nv = n; // vars are 0..nv-1!
        vector<CNF> f0(nv), f1(nv);
        int qlb0[64], qlb1[64];
        for (int i = 0; i < nv; i++) {
            f0[i] = f.restrict_var(i, 0);
            f1[i] = f.restrict_var(i, 1);
            qlb0[i] = quick_lb(f0[i]);
            qlb1[i] = quick_lb(f1[i]);
            if (qlb0[i] >= target - 1) {
                ChildRef ch = prove(f0[i], target - 1);
                if (ch.node_id >= 0) {
                    ProofNode pn; pn.key = key; pn.lb = nodes[ch.node_id].lb + 1;
                    pn.rule = "PIN_1"; pn.v = i; pn.val = 0; pn.ch0 = std::move(ch);
                    return {add_node(std::move(pn)), std::move(perm)};
                }
            }
            if (qlb1[i] >= target - 1) {
                ChildRef ch = prove(f1[i], target - 1);
                if (ch.node_id >= 0) {
                    ProofNode pn; pn.key = key; pn.lb = nodes[ch.node_id].lb + 1;
                    pn.rule = "PIN_1"; pn.v = i; pn.val = 1; pn.ch0 = std::move(ch);
                    return {add_node(std::move(pn)), std::move(perm)};
                }
            }
            if (!f0[i].is_const() && !f1[i].is_const() && min(qlb0[i], qlb1[i]) >= target - 2) {
                ChildRef c0 = prove(f0[i], target - 2);
                ChildRef c1 = (c0.node_id >= 0) ? prove(f1[i], target - 2) : ChildRef{-1, {}};
                if (c0.node_id >= 0 && c1.node_id >= 0) {
                    ProofNode pn; pn.key = key; pn.lb = min(nodes[c0.node_id].lb, nodes[c1.node_id].lb) + 2;
                    pn.rule = "SPLIT_2"; pn.v = i; pn.ch0 = std::move(c0); pn.ch1 = std::move(c1);
                    return {add_node(std::move(pn)), std::move(perm)};
                }
            }
        }

        ChildRef p0[64], p1[64];
        int p0_lb[64], p1_lb[64], f0_fail[64], f1_fail[64];
        for (int i = 0; i < nv; i++) {
            p0[i].node_id = p1[i].node_id = -1;
            p0_lb[i] = p1_lb[i] = -1;
            f0_fail[i] = f1_fail[i] = 1000;
        }
        auto get_single = [&](int idx, int val, int req) -> ChildRef {
            if (req <= 0) return prove((val == 0) ? f0[idx] : f1[idx], 0);
            ChildRef& cr = (val == 0) ? p0[idx] : p1[idx];
            int& plb = (val == 0) ? p0_lb[idx] : p1_lb[idx];
            int& fl = (val == 0) ? f0_fail[idx] : f1_fail[idx];
            if (cr.node_id >= 0 && plb >= req) return cr;
            if (fl <= req) return {-1, {}};
            ChildRef res = prove((val == 0) ? f0[idx] : f1[idx], req);
            if (!hit_limit) {
                if (res.node_id >= 0) { cr = res; plb = nodes[res.node_id].lb; }
                else fl = min(fl, req);
            }
            return res;
        };

        // Fast 2-way splits on top 3 variables
        int vdeg[64] = {0};
        for (uint64_t c : f.clauses) { uint64_t t = c; while (t) { vdeg[__builtin_ctzll(t)]++; t &= t - 1; } }
        int vorder[64]; for (int i = 0; i < nv; i++) vorder[i] = i;
        sort(vorder, vorder + nv, [&](int i, int j) {
            int mi = min(qlb0[i], qlb1[i]), mj = min(qlb0[j], qlb1[j]);
            if (mi != mj) return mi > mj;
            int Mi = max(qlb0[i], qlb1[i]), Mj = max(qlb0[j], qlb1[j]);
            if (Mi != Mj) return Mi > Mj;
            return vdeg[i] < vdeg[j];
        });
        for (int t = 0; t < min(nv, 3); t++) {
            int i = vorder[t];
            if (f0[i].is_const() || f1[i].is_const()) continue;
            int fv = (qlb0[i] <= qlb1[i]) ? 0 : 1;
            ChildRef ca = get_single(i, fv, target - 2);
            if (hit_limit) return {-1, {}};
            if (ca.node_id >= 0) {
                ChildRef cb = get_single(i, 1 - fv, target - 2);
                if (hit_limit) return {-1, {}};
                if (cb.node_id >= 0) {
                    ChildRef c0 = (fv == 0) ? ca : cb;
                    ChildRef c1 = (fv == 0) ? cb : ca;
                    ProofNode pn; pn.key = key; pn.lb = min(nodes[c0.node_id].lb, nodes[c1.node_id].lb) + 2;
                    pn.rule = "SPLIT_2"; pn.v = i; pn.ch0 = std::move(c0); pn.ch1 = std::move(c1);
                    return {add_node(std::move(pn)), std::move(perm)};
                }
            }
        }
        int best_pin_i = -1, best_pin_val = 0, best_pin_q = -1;
        for (int i = 0; i < nv; i++) {
            if (qlb0[i] > best_pin_q) { best_pin_q = qlb0[i]; best_pin_i = i; best_pin_val = 0; }
            if (qlb1[i] > best_pin_q) { best_pin_q = qlb1[i]; best_pin_i = i; best_pin_val = 1; }
        }
        if (best_pin_i >= 0 && best_pin_q >= target - 3) {
            ChildRef ch = get_single(best_pin_i, best_pin_val, target - 1);
            if (hit_limit) return {-1, {}};
            if (ch.node_id >= 0) {
                ProofNode pn; pn.key = key; pn.lb = nodes[ch.node_id].lb + 1;
                pn.rule = "PIN_1"; pn.v = best_pin_i; pn.val = best_pin_val; pn.ch0 = std::move(ch);
                return {add_node(std::move(pn)), std::move(perm)};
            }
        }

        // Full signed FIRST_GATE enumeration (all 4 * C(nv, 2) cases)
        struct Case { uint8_t i, j, a, b, dx, dy; int qbound; };
        vector<Case> cases; cases.reserve(nv * (nv - 1) * 2);
        for (int i = 0; i < nv; i++) {
            for (int j = i + 1; j < nv; j++) {
                for (int a = 0; a <= 1; a++) {
                    const CNF& fx_c = (a == 0) ? f0[i] : f1[i];
                    int dy = fx_c.depends_on(j) ? 2 : 1;
                    for (int b = 0; b <= 1; b++) {
                        const CNF& fy_c = (b == 0) ? f0[j] : f1[j];
                        int dx = fy_c.depends_on(i) ? 2 : 1;
                        int qb = 0;
                        if (!fx_c.is_const()) qb = max(qb, ((a == 0) ? qlb0[i] : qlb1[i]) + dx + 1);
                        if (!fy_c.is_const()) qb = max(qb, ((b == 0) ? qlb0[j] : qlb1[j]) + dy + 1);
                        const CNF& fx_nc = (a == 0) ? f1[i] : f0[i];
                        const CNF& fy_nc = (b == 0) ? f1[j] : f0[j];
                        if (dx >= 2 && !fx_nc.is_const()) qb = max(qb, ((a == 0) ? qlb1[i] : qlb0[i]) + dx);
                        if (dy >= 2 && !fy_nc.is_const()) qb = max(qb, ((b == 0) ? qlb1[j] : qlb0[j]) + dy);
                        if (dx >= 2 && !fx_c.is_const() && !fx_nc.is_const())
                            qb = max(qb, min(((a == 0) ? qlb0[i] : qlb1[i]) + 4, ((a == 0) ? qlb1[i] : qlb0[i]) + 3));
                        if (dy >= 2 && !fy_c.is_const() && !fy_nc.is_const())
                            qb = max(qb, min(((b == 0) ? qlb0[j] : qlb1[j]) + 4, ((b == 0) ? qlb1[j] : qlb0[j]) + 3));
                        cases.push_back({(uint8_t)i, (uint8_t)j, (uint8_t)a, (uint8_t)b, (uint8_t)dx, (uint8_t)dy, qb});
                    }
                }
            }
        }
        sort(cases.begin(), cases.end(), [](const Case& u, const Case& v) { return u.qbound < v.qbound; });

        vector<FGCase> witnesses; witnesses.reserve(cases.size());
        bool all_ok = true;
        for (const auto& cs : cases) {
            if (hit_limit) return {-1, {}};
            int i = cs.i, j = cs.j, a = cs.a, b = cs.b, dx = cs.dx, dy = cs.dy;
            const CNF& fx_c = (a == 0) ? f0[i] : f1[i];
            const CNF& fy_c = (b == 0) ? f0[j] : f1[j];
            const CNF& fx_nc = (a == 0) ? f1[i] : f0[i];
            const CNF& fy_nc = (b == 0) ? f1[j] : f0[j];

            bool ok = false;
            FGCase w; w.x = i; w.a = a; w.y = j; w.b = b;

            struct Branch { int idx, val, req, slack; string kind; };
            Branch br[4]; int nb = 0;
            if (!fx_c.is_const()) br[nb++] = {i, a, target - (dx + 1), ((a == 0) ? qlb0[i] : qlb1[i]) - (target - (dx + 1)), "CTRL_X"};
            if (!fy_c.is_const()) br[nb++] = {j, b, target - (dy + 1), ((b == 0) ? qlb0[j] : qlb1[j]) - (target - (dy + 1)), "CTRL_Y"};
            if (dx >= 2 && !fx_nc.is_const()) br[nb++] = {i, 1 - a, target - dx, ((a == 0) ? qlb1[i] : qlb0[i]) - (target - dx), "NCTRL_X"};
            if (dy >= 2 && !fy_nc.is_const()) br[nb++] = {j, 1 - b, target - dy, ((b == 0) ? qlb1[j] : qlb0[j]) - (target - dy), "NCTRL_Y"};
            sort(br, br + nb, [](const Branch& u, const Branch& v) { return u.slack > v.slack; });

            for (int t = 0; t < nb && !ok; t++) {
                ChildRef ch = get_single(br[t].idx, br[t].val, br[t].req);
                if (hit_limit) return {-1, {}};
                if (ch.node_id >= 0) { w.kind = br[t].kind; w.c1 = std::move(ch); ok = true; }
            }
            if (!ok && dx >= 2 && !fx_c.is_const() && !fx_nc.is_const()) {
                int qc = ((a == 0) ? qlb0[i] : qlb1[i]) - (target - 4);
                int qnc = ((a == 0) ? qlb1[i] : qlb0[i]) - (target - 3);
                ChildRef c_c{-1,{}}, c_nc{-1,{}};
                if (qc <= qnc) {
                    c_c = get_single(i, a, target - 4);
                    if (!hit_limit && c_c.node_id >= 0) c_nc = get_single(i, 1 - a, target - 3);
                } else {
                    c_nc = get_single(i, 1 - a, target - 3);
                    if (!hit_limit && c_nc.node_id >= 0) c_c = get_single(i, a, target - 4);
                }
                if (hit_limit) return {-1, {}};
                if (c_c.node_id >= 0 && c_nc.node_id >= 0) {
                    w.kind = "SPLIT_POL_X"; w.c1 = std::move(c_c); w.c2 = std::move(c_nc); ok = true;
                }
            }
            if (!ok && dy >= 2 && !fy_c.is_const() && !fy_nc.is_const()) {
                int qc = ((b == 0) ? qlb0[j] : qlb1[j]) - (target - 4);
                int qnc = ((b == 0) ? qlb1[j] : qlb0[j]) - (target - 3);
                ChildRef c_c{-1,{}}, c_nc{-1,{}};
                if (qc <= qnc) {
                    c_c = get_single(j, b, target - 4);
                    if (!hit_limit && c_c.node_id >= 0) c_nc = get_single(j, 1 - b, target - 3);
                } else {
                    c_nc = get_single(j, 1 - b, target - 3);
                    if (!hit_limit && c_nc.node_id >= 0) c_c = get_single(j, b, target - 4);
                }
                if (hit_limit) return {-1, {}};
                if (c_c.node_id >= 0 && c_nc.node_id >= 0) {
                    w.kind = "SPLIT_POL_Y"; w.c1 = std::move(c_c); w.c2 = std::move(c_nc); ok = true;
                }
            }
            if (!ok && dx + dy >= 3) {
                struct PBr { int cx, cy; CNF sub; int ql; };
                vector<PBr> pbrs; int req = target - (dx + dy);
                for (int c = 0; c <= 1; c++) {
                    const CNF& fc = (c == 0) ? f0[i] : f1[i];
                    if (fc.is_const()) continue;
                    for (int d = 0; d <= 1; d++) {
                        CNF fcd = fc.restrict_var(j, d);
                        if (fcd.is_const()) continue;
                        pbrs.push_back({c, d, std::move(fcd), quick_lb(fcd)});
                    }
                }
                sort(pbrs.begin(), pbrs.end(), [](const PBr& u, const PBr& v) { return u.ql > v.ql; });
                for (auto& pb : pbrs) {
                    ChildRef ch = prove(pb.sub, req);
                    if (hit_limit) return {-1, {}};
                    if (ch.node_id >= 0) {
                        w.kind = "PAIR_XY"; w.cx = pb.cx; w.cy = pb.cy; w.c1 = std::move(ch); ok = true; break;
                    }
                }
            }
            if (!ok) { all_ok = false; break; }
            witnesses.push_back(std::move(w));
        }

        if (!all_ok) {
            if (!hit_limit) memo[key].fail_t = min(memo[key].fail_t, target);
            return {-1, {}};
        }
        ProofNode pn; pn.key = key; pn.lb = target; pn.rule = "FIRST_GATE";
        pn.fg_cases = std::move(witnesses);
        return {add_node(std::move(pn)), std::move(perm)};
    }
};

// Serialize a single ProofNode as JSON
string clauses_json(const vector<uint64_t>& cls) {
    string s = "[";
    for (size_t i = 0; i < cls.size(); i++) {
        if (i) s += ",";
        s += "[";
        uint64_t c = cls[i]; bool first = true;
        while (c) {
            int v = __builtin_ctzll(c); c &= c - 1;
            if (!first) s += ",";
            s += to_string(v);
            first = false;
        }
        s += "]";
    }
    s += "]";
    return s;
}
string child_json(int gid, const vector<pair<int,int>>& perm) {
    if (perm.empty()) return to_string(gid);
    string s = "[" + to_string(gid) + ",{";
    for (size_t i = 0; i < perm.size(); i++) {
        if (i) s += ",";
        s += "\"" + to_string(perm[i].first) + "\":" + to_string(perm[i].second);
    }
    s += "}]";
    return s;
}

// Global DAG merger for compact, deduplicated JSONL emission!
struct GlobalDAG {
    vector<ProofNode> nodes;
    unordered_map<CNFKey, pair<int,int>, CNFKeyHash> key_to_id_lb; // key -> (gid, lb)

    // Merge a reachable sub-DAG rooted at local_id from solver `S` into this GlobalDAG!
    int import_rec(const CertSolver& S, int local_id, unordered_map<int, int>& loc_to_glob) {
        auto it = loc_to_glob.find(local_id);
        if (it != loc_to_glob.end()) return it->second;
        const ProofNode& src = S.nodes[local_id];
        auto git = key_to_id_lb.find(src.key);
        if (git != key_to_id_lb.end() && git->second.second >= src.lb) {
            loc_to_glob[local_id] = git->second.first;
            return git->second.first;
        }
        ProofNode dst;
        dst.key = src.key;
        dst.lb = src.lb;
        dst.rule = src.rule;
        dst.u = src.u; dst.v = src.v; dst.val = src.val;
        dst.comp_vars = src.comp_vars;
        if (src.rule == "REDUCE_UNIT" || src.rule == "REDUCE_DUP" || src.rule == "REDUCE_RO_COMP" || src.rule == "PIN_1") {
            dst.ch0 = {import_rec(S, src.ch0.node_id, loc_to_glob), src.ch0.perm};
        } else if (src.rule == "SPLIT_2") {
            dst.ch0 = {import_rec(S, src.ch0.node_id, loc_to_glob), src.ch0.perm};
            dst.ch1 = {import_rec(S, src.ch1.node_id, loc_to_glob), src.ch1.perm};
        } else if (src.rule == "FIRST_GATE") {
            dst.fg_cases.reserve(src.fg_cases.size());
            for (const auto& w : src.fg_cases) {
                FGCase nw = w;
                nw.c1.node_id = import_rec(S, w.c1.node_id, loc_to_glob);
                if (w.kind == "SPLIT_POL_X" || w.kind == "SPLIT_POL_Y") {
                    nw.c2.node_id = import_rec(S, w.c2.node_id, loc_to_glob);
                }
                dst.fg_cases.push_back(std::move(nw));
            }
        }
        int gid = (int)nodes.size();
        dst.id = gid;
        nodes.push_back(std::move(dst));
        if (git == key_to_id_lb.end() || src.lb > git->second.second)
            key_to_id_lb[src.key] = {gid, src.lb};
        loc_to_glob[local_id] = gid;
        return gid;
    }

    int add_custom(ProofNode&& pn) {
        int gid = (int)nodes.size();
        pn.id = gid;
        CNFKey k = pn.key;
        int lb = pn.lb;
        nodes.push_back(std::move(pn));
        auto git = key_to_id_lb.find(k);
        if (git == key_to_id_lb.end() || lb > git->second.second)
            key_to_id_lb[k] = {gid, lb};
        return gid;
    }

    void write_jsonl(const string& path, const string& mode, const string& name, const CNF& root_cnf, int root_id, int target) const {
        ofstream out(path);
        out << "{\"name\":\"" << name << "\",\"mode\":\"" << mode << "\",\"target\":" << target
            << ",\"root_id\":" << root_id << ",\"root_clauses\":" << clauses_json(root_cnf.clauses) << "}\n";
        for (const auto& pn : nodes) {
            out << "{\"id\":" << pn.id << ",\"lb\":" << pn.lb << ",\"rule\":\"" << pn.rule
                << "\",\"clauses\":" << clauses_json(pn.key.clauses);
            if (pn.rule == "REDUCE_UNIT") {
                out << ",\"args\":{\"v\":" << pn.v << ",\"child\":" << child_json(pn.ch0.node_id, pn.ch0.perm) << "}";
            } else if (pn.rule == "REDUCE_DUP") {
                out << ",\"args\":{\"u\":" << pn.u << ",\"v\":" << pn.v << ",\"child\":" << child_json(pn.ch0.node_id, pn.ch0.perm) << "}";
            } else if (pn.rule == "REDUCE_RO_COMP") {
                out << ",\"args\":{\"comp_vars\":[";
                for (size_t i = 0; i < pn.comp_vars.size(); i++) { if (i) out << ","; out << pn.comp_vars[i]; }
                out << "],\"child\":" << child_json(pn.ch0.node_id, pn.ch0.perm) << "}";
            } else if (pn.rule == "PIN_1") {
                out << ",\"args\":{\"v\":" << pn.v << ",\"val\":" << pn.val << ",\"child\":" << child_json(pn.ch0.node_id, pn.ch0.perm) << "}";
            } else if (pn.rule == "SPLIT_2") {
                out << ",\"args\":{\"v\":" << pn.v << ",\"child0\":" << child_json(pn.ch0.node_id, pn.ch0.perm)
                    << ",\"child1\":" << child_json(pn.ch1.node_id, pn.ch1.perm) << "}";
            } else if (pn.rule == "FIRST_GATE") {
                out << ",\"args\":{\"cases\":{";
                for (size_t i = 0; i < pn.fg_cases.size(); i++) {
                    if (i) out << ",";
                    const auto& w = pn.fg_cases[i];
                    out << "\"" << w.x << "," << w.a << "," << w.y << "," << w.b << "\":{\"k\":\"" << w.kind << "\"";
                    if (w.kind == "CTRL_X" || w.kind == "CTRL_Y" || w.kind == "NCTRL_X" || w.kind == "NCTRL_Y") {
                        out << ",\"c\":" << child_json(w.c1.node_id, w.c1.perm);
                    } else if (w.kind == "SPLIT_POL_X" || w.kind == "SPLIT_POL_Y") {
                        out << ",\"c1\":" << child_json(w.c1.node_id, w.c1.perm)
                            << ",\"c2\":" << child_json(w.c2.node_id, w.c2.perm);
                    } else if (w.kind == "PAIR_XY") {
                        out << ",\"cx\":" << w.cx << ",\"cy\":" << w.cy << ",\"c\":" << child_json(w.c1.node_id, w.c1.perm);
                    } else if (w.kind == "MON_DICHOT_5") {
                        out << ",\"ctrl_side\":\"" << w.ctrl_side
                            << "\",\"x_nc\":" << child_json(w.c1.node_id, w.c1.perm)
                            << ",\"y_nc\":" << child_json(w.c2.node_id, w.c2.perm)
                            << ",\"ctrl\":" << child_json(w.c3.node_id, w.c3.perm)
                            << ",\"nc_nc\":" << child_json(w.c4.node_id, w.c4.perm);
                    }
                    out << "}";
                }
                out << "}}";
            }
            out << "}\n";
        }
    }
};

// Compose a permutation on Q_4 edges (restricting to essential vars of sub_cnf) with a canon perm!
vector<pair<int,int>> compose_aut_perm(const CNF& sub_cnf, const array<int, 32>& aut, const vector<pair<int,int>>& rep_perm) {
    int rmap[64]; for (int i = 0; i < 64; i++) rmap[i] = -1;
    for (auto [o, nw] : rep_perm) rmap[o] = nw;
    vector<pair<int,int>> res;
    uint64_t em = sub_cnf.ess_mask;
    while (em) {
        int v = __builtin_ctzll(em); em &= em - 1;
        int av = aut[v];
        assert(rmap[av] >= 0);
        res.push_back({v, rmap[av]});
    }
    return res;
}

int main() {
    auto t_start = chrono::steady_clock::now();
    vector<pair<int,int>> e4; map<pair<int,int>, int> e2id;
    CNF q4; q4.clauses.assign(16, 0);
    for (int u = 0; u < 16; u++)
        for (int b = 0; b < 4; b++) {
            int v = u ^ (1 << b);
            if (u < v) {
                int id = (int)e4.size(); e4.push_back({u, v}); e2id[{u, v}] = id;
                q4.clauses[u] |= 1ULL << id; q4.clauses[v] |= 1ULL << id;
            }
        }
    q4.normalize();

    // Full 384-element Aut(Q_4)
    vector<array<int, 32>> auts;
    int p[4] = {0, 1, 2, 3};
    do {
        for (int mask = 0; mask < 16; mask++) {
            array<int, 32> ep;
            auto map_v = [&](int u) {
                int res = 0; for (int k = 0; k < 4; k++) if ((u >> k) & 1) res |= (1 << p[k]);
                return res ^ mask;
            };
            for (int i = 0; i < 32; i++) {
                int nu = map_v(e4[i].first), nv = map_v(e4[i].second);
                if (nu > nv) swap(nu, nv); ep[i] = e2id[{nu, nv}];
            }
            auts.push_back(ep);
        }
    } while (next_permutation(p, p + 4));

    // Orbit tables for 1-edge, 2-edge, 3-edge subsets
    auto find_orbit_3z = [&](int a, int b, int c) -> pair<tuple<int,int,int>, int> {
        tuple<int,int,int> best = {99,99,99}; int best_aut = 0;
        for (int ai = 0; ai < 384; ai++) {
            int x[3] = {auts[ai][a], auts[ai][b], auts[ai][c]}; sort(x, x + 3);
            tuple<int,int,int> t = {x[0], x[1], x[2]};
            if (t < best) { best = t; best_aut = ai; }
        }
        return {best, best_aut};
    };
    auto find_orbit_1o2z = [&](int o, int z1, int z2) -> pair<tuple<int,int,int>, int> {
        tuple<int,int,int> best = {99,99,99}; int best_aut = 0;
        for (int ai = 0; ai < 384; ai++) {
            int mo = auts[ai][o], m1 = auts[ai][z1], m2 = auts[ai][z2];
            if (m1 > m2) swap(m1, m2);
            tuple<int,int,int> t = {mo, m1, m2};
            if (t < best) { best = t; best_aut = ai; }
        }
        return {best, best_aut};
    };
    auto find_orbit_2z = [&](int a, int b) -> pair<pair<int,int>, int> {
        pair<int,int> best = {99,99}; int best_aut = 0;
        for (int ai = 0; ai < 384; ai++) {
            int m1 = auts[ai][a], m2 = auts[ai][b]; if (m1 > m2) swap(m1, m2);
            pair<int,int> t = {m1, m2};
            if (t < best) { best = t; best_aut = ai; }
        }
        return {best, best_aut};
    };
    auto find_orbit_1z1o = [&](int z, int o) -> pair<pair<int,int>, int> {
        pair<int,int> best = {99,99}; int best_aut = 0;
        for (int ai = 0; ai < 384; ai++) {
            pair<int,int> t = {auts[ai][z], auts[ai][o]};
            if (t < best) { best = t; best_aut = ai; }
        }
        return {best, best_aut};
    };
    auto find_orbit_1 = [&](int a) -> int {
        for (int ai = 0; ai < 384; ai++) if (auts[ai][a] == 0) return ai;
        assert(false); return 0;
    };

    // Collect all base jobs to prove in parallel:
    //  - 24 x Q4_e000 >= 41
    //  - 54 x Q4_e001 >= 40
    //  -  6 x Q4_e01  >= 42
    //  -  1 x Q4_e1   >= 44
    set<tuple<int,int,int>> s_e000, s_e001;
    set<pair<int,int>> s_e00, s_e01;
    for (int j = 1; j < 32; j++) {
        s_e00.insert(find_orbit_2z(0, j).first);
        s_e01.insert(find_orbit_1z1o(0, j).first);
        for (int k = j + 1; k < 32; k++) {
            s_e000.insert(find_orbit_3z(0, j, k).first);
            s_e001.insert(find_orbit_1o2z(0, j, k).first);
        }
    }
    assert(s_e00.size() == 6 && s_e01.size() == 6 && s_e000.size() == 24 && s_e001.size() == 54);

    struct BaseJob { int type; int a, b, c; CNF f; int target; };
    vector<BaseJob> jobs;
    for (auto [a, b, c] : s_e000) jobs.push_back({0, a, b, c, q4.restrict_var(a, 0).restrict_var(b, 0).restrict_var(c, 0), 41});
    for (auto [o, z1, z2] : s_e001) jobs.push_back({1, o, z1, z2, q4.restrict_var(o, 1).restrict_var(z1, 0).restrict_var(z2, 0), 40});
    for (auto [z, o] : s_e01) jobs.push_back({2, z, o, -1, q4.restrict_var(z, 0).restrict_var(o, 1), 42});
    jobs.push_back({3, 0, -1, -1, q4.restrict_var(0, 1), 44});

    cout << "Solving " << jobs.size() << " base certificate components in parallel on 32 cores..." << endl;
    vector<CertSolver> solvers(jobs.size());
    vector<ChildRef> roots(jobs.size());

    #pragma omp parallel for schedule(dynamic, 1)
    for (int idx = 0; idx < (int)jobs.size(); idx++) {
        solvers[idx].node_limit = 2000000;
        roots[idx] = solvers[idx].prove(jobs[idx].f, jobs[idx].target);
        assert(roots[idx].node_id >= 0);
    }

    cout << "All " << jobs.size() << " base components PROVED! Merging reachable proof DAGs..." << endl;
    GlobalDAG dag;
    map<tuple<int,int,int>, ChildRef> map_e000, map_e001;
    map<pair<int,int>, ChildRef> map_e01, map_e00;
    ChildRef ref_e1;

    for (size_t idx = 0; idx < jobs.size(); idx++) {
        unordered_map<int, int> l2g;
        int gid = dag.import_rec(solvers[idx], roots[idx].node_id, l2g);
        ChildRef cr{gid, roots[idx].perm};
        const auto& jb = jobs[idx];
        if (jb.type == 0) map_e000[{jb.a, jb.b, jb.c}] = cr;
        else if (jb.type == 1) map_e001[{jb.a, jb.b, jb.c}] = cr;
        else if (jb.type == 2) map_e01[{jb.a, jb.b}] = cr;
        else ref_e1 = cr;
        // Free solver memory immediately
        solvers[idx].nodes.clear(); solvers[idx].memo.clear();
    }
    cout << "Merged base DAG declarations: " << dag.nodes.size() << endl;

    // Layer 1: Construct the 6 Q4_e00 >= 44 nodes (each is 1 FIRST_GATE node over e000>=41 and e001>=40!)
    for (auto [e1, e2] : s_e00) {
        CNF sub = q4.restrict_var(e1, 0).restrict_var(e2, 0);
        // Use original var IDs directly (key = sub.clauses, identity perm!)
        ProofNode pn;
        pn.key = CNFKey{sub.clauses};
        pn.lb = 44;
        pn.rule = "FIRST_GATE";
        vector<int> ev; uint64_t em = sub.ess_mask;
        while (em) { ev.push_back(__builtin_ctzll(em)); em &= em - 1; }
        int nev = (int)ev.size();
        for (int i = 0; i < nev; i++) {
            int x = ev[i];
            CNF fx0 = sub.restrict_var(x, 0), fx1 = sub.restrict_var(x, 1);
            auto [o3x, aut3x] = find_orbit_3z(e1, e2, x);
            ChildRef cr_x0{map_e000[o3x].node_id, compose_aut_perm(fx0, auts[aut3x], map_e000[o3x].perm)};
            auto [o12x, aut12x] = find_orbit_1o2z(x, e1, e2);
            ChildRef cr_x1{map_e001[o12x].node_id, compose_aut_perm(fx1, auts[aut12x], map_e001[o12x].perm)};
            for (int j = i + 1; j < nev; j++) {
                int y = ev[j];
                CNF fy0 = sub.restrict_var(y, 0);
                auto [o3y, aut3y] = find_orbit_3z(e1, e2, y);
                ChildRef cr_y0{map_e000[o3y].node_id, compose_aut_perm(fy0, auts[aut3y], map_e000[o3y].perm)};
                for (int a = 0; a <= 1; a++) {
                    for (int b = 0; b <= 1; b++) {
                        FGCase w; w.x = x; w.a = a; w.y = y; w.b = b;
                        if (a == 0) { w.kind = "CTRL_X"; w.c1 = cr_x0; }
                        else if (b == 0) { w.kind = "CTRL_Y"; w.c1 = cr_y0; }
                        else { w.kind = "SPLIT_POL_X"; w.c1 = cr_x1; w.c2 = cr_x0; }
                        pn.fg_cases.push_back(std::move(w));
                    }
                }
            }
        }
        int gid = dag.add_custom(std::move(pn));
        vector<pair<int,int>> idp; for (int v : ev) idp.push_back({v, v});
        map_e00[{e1, e2}] = {gid, std::move(idp)};
    }

    // Layer 2: Construct Q4_e0 >= 46 (1 FIRST_GATE node over e00>=44 and e01>=42!)
    CNF q4_e0 = q4.restrict_var(0, 0);
    ChildRef ref_e0;
    {
        ProofNode pn;
        pn.key = CNFKey{q4_e0.clauses};
        pn.lb = 46;
        pn.rule = "FIRST_GATE";
        vector<int> ev; uint64_t em = q4_e0.ess_mask;
        while (em) { ev.push_back(__builtin_ctzll(em)); em &= em - 1; }
        int nev = (int)ev.size();
        for (int i = 0; i < nev; i++) {
            int x = ev[i];
            CNF fx0 = q4_e0.restrict_var(x, 0), fx1 = q4_e0.restrict_var(x, 1);
            auto [o2x, aut2x] = find_orbit_2z(0, x);
            ChildRef cr_x0{map_e00[o2x].node_id, compose_aut_perm(fx0, auts[aut2x], map_e00[o2x].perm)};
            auto [o01x, aut01x] = find_orbit_1z1o(0, x);
            ChildRef cr_x1{map_e01[o01x].node_id, compose_aut_perm(fx1, auts[aut01x], map_e01[o01x].perm)};
            for (int j = i + 1; j < nev; j++) {
                int y = ev[j];
                CNF fy0 = q4_e0.restrict_var(y, 0);
                auto [o2y, aut2y] = find_orbit_2z(0, y);
                ChildRef cr_y0{map_e00[o2y].node_id, compose_aut_perm(fy0, auts[aut2y], map_e00[o2y].perm)};
                for (int a = 0; a <= 1; a++) {
                    for (int b = 0; b <= 1; b++) {
                        FGCase w; w.x = x; w.a = a; w.y = y; w.b = b;
                        if (a == 0) { w.kind = "CTRL_X"; w.c1 = cr_x0; }
                        else if (b == 0) { w.kind = "CTRL_Y"; w.c1 = cr_y0; }
                        else { w.kind = "SPLIT_POL_X"; w.c1 = cr_x1; w.c2 = cr_x0; }
                        pn.fg_cases.push_back(std::move(w));
                    }
                }
            }
        }
        int gid = dag.add_custom(std::move(pn));
        vector<pair<int,int>> idp; for (int v : ev) idp.push_back({v, v});
        ref_e0 = {gid, std::move(idp)};
    }

    // Layer 3A: Free-complement root B(COVER(Q_4)) >= 48!
    int fc_root_id = -1;
    {
        ProofNode pn;
        pn.key = CNFKey{q4.clauses};
        pn.lb = 48;
        pn.rule = "FIRST_GATE";
        for (int x = 0; x < 32; x++) {
            int autx = find_orbit_1(x);
            CNF fx0 = q4.restrict_var(x, 0), fx1 = q4.restrict_var(x, 1);
            ChildRef cr_x0{ref_e0.node_id, compose_aut_perm(fx0, auts[autx], ref_e0.perm)};
            ChildRef cr_x1{ref_e1.node_id, compose_aut_perm(fx1, auts[autx], ref_e1.perm)};
            for (int y = x + 1; y < 32; y++) {
                int auty = find_orbit_1(y);
                CNF fy0 = q4.restrict_var(y, 0);
                ChildRef cr_y0{ref_e0.node_id, compose_aut_perm(fy0, auts[auty], ref_e0.perm)};
                for (int a = 0; a <= 1; a++) {
                    for (int b = 0; b <= 1; b++) {
                        FGCase w; w.x = x; w.a = a; w.y = y; w.b = b;
                        if (a == 0) { w.kind = "CTRL_X"; w.c1 = cr_x0; }
                        else if (b == 0) { w.kind = "CTRL_Y"; w.c1 = cr_y0; }
                        else { w.kind = "SPLIT_POL_X"; w.c1 = cr_x1; w.c2 = cr_x0; }
                        pn.fg_cases.push_back(std::move(w));
                    }
                }
            }
        }
        fc_root_id = dag.add_custom(std::move(pn));
    }

    string dir = "./";
    dag.write_jsonl(dir + "cert_s4_fc48.jsonl", "free_complement", "COVER(Q_4) free-complement >= 48", q4, fc_root_id, 48);
    cout << "Wrote cert_s4_fc48.jsonl (" << dag.nodes.size() << " declarations)" << endl;

    // Layer 3B: Monotone root B_mon(COVER(Q_4)) >= 49 (reusing all the exact same free-complement nodes,
    // since every monotone circuit IS a free-complement circuit, plus 1 monotone root node using MON_DICHOT_5!)
    // Pop the FC root node first so the monotone file has pure monotone-valid declarations!
    dag.nodes.pop_back();
    int mon_root_id = -1;
    {
        ProofNode pn;
        pn.key = CNFKey{q4.clauses};
        pn.lb = 49;
        pn.rule = "FIRST_GATE";
        for (int x = 0; x < 32; x++) {
            int autx = find_orbit_1(x);
            CNF fx0 = q4.restrict_var(x, 0), fx1 = q4.restrict_var(x, 1);
            ChildRef cr_x0{ref_e0.node_id, compose_aut_perm(fx0, auts[autx], ref_e0.perm)};
            ChildRef cr_x1{ref_e1.node_id, compose_aut_perm(fx1, auts[autx], ref_e1.perm)};
            for (int y = x + 1; y < 32; y++) {
                int auty = find_orbit_1(y);
                CNF fy0 = q4.restrict_var(y, 0);
                ChildRef cr_y0{ref_e0.node_id, compose_aut_perm(fy0, auts[auty], ref_e0.perm)};
                CNF fxy00 = fx0.restrict_var(y, 0);
                auto [o2xy, aut2xy] = find_orbit_2z(x, y);
                ChildRef cr_xy00{map_e00[o2xy].node_id, compose_aut_perm(fxy00, auts[aut2xy], map_e00[o2xy].perm)};

                // (a=0, b=0): x & y -> CTRL_X gives Q4_e0(>=46) + 3 = 49!
                {
                    FGCase w; w.x = x; w.a = 0; w.y = y; w.b = 0;
                    w.kind = "CTRL_X"; w.c1 = cr_x0;
                    pn.fg_cases.push_back(std::move(w));
                }
                // (a=1, b=1): x | y -> MON_DICHOT_5 gives min(x0+3=49, y0+3=49, x1+5=49, xy00+5=49) = 49!
                {
                    FGCase w; w.x = x; w.a = 1; w.y = y; w.b = 1;
                    w.kind = "MON_DICHOT_5"; w.ctrl_side = "x";
                    w.c1 = cr_x0; w.c2 = cr_y0; w.c3 = cr_x1; w.c4 = cr_xy00;
                    pn.fg_cases.push_back(std::move(w));
                }
            }
        }
        mon_root_id = dag.add_custom(std::move(pn));
    }
    dag.write_jsonl(dir + "cert_s4_mon49.jsonl", "monotone", "COVER(Q_4) monotone >= 49", q4, mon_root_id, 49);
    auto t_end = chrono::steady_clock::now();
    cout << "Wrote cert_s4_mon49.jsonl (" << dag.nodes.size() << " declarations) in "
         << fixed << setprecision(2) << chrono::duration<double>(t_end - t_start).count() << " s!" << endl;
    return 0;
}
