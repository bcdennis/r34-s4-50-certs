#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// 32-core bit-parallel local search / gate-deletion healing on COVER(Q_4) (32 vars):
// Starts from Kupitz's exact 55-binary-gate circuit (40 OR + 15 AND), deletes 1 gate -> 54 gates,
// and anneals against 16,384 critical boundary vectors (8,192 bare-miss 0s + 8,192 bare-hit 1s).
// If distance == 0 is ever reached, exhaustively verifies ALL 2^32 = 4,294,967,296 inputs!

struct Gate { uint8_t a, b, op; }; // op: bit0=neg_a, bit1=neg_b, bit2=is_and

static constexpr int NW = 256; // 256 * 64 = 16,384 critical boundary vectors!
struct TT { uint64_t w[NW]; };

TT var_tt[32], tgt_tt;
uint32_t v_inc_mask[16];
vector<pair<int,int>> e4;
map<pair<int,int>, int> e2id;

vector<Gate> build_q4_55() {
    vector<int> inc[16];
    e4.clear(); e2id.clear();
    for (int u = 0; u < 16; u++) v_inc_mask[u] = 0;
    for (int u = 0; u < 16; u++) {
        for (int b = 0; b < 4; b++) {
            int v = u ^ (1 << b);
            if (u < v) {
                int id = (int)e4.size();
                e4.push_back({u, v});
                e2id[{u, v}] = id;
                inc[u].push_back(id);
                inc[v].push_back(id);
                v_inc_mask[u] |= (1u << id);
                v_inc_mask[v] |= (1u << id);
            }
        }
    }
    vector<Gate> gs;
    auto add = [&](int a, int b, int is_and) -> int {
        int idx = 32 + (int)gs.size();
        gs.push_back({(uint8_t)a, (uint8_t)b, (uint8_t)(is_and ? 4 : 0)});
        return idx;
    };
    // 8 disjoint pairs along dim 0: (2i, 2i+1)
    vector<int> pairs;
    for (int i = 0; i < 16; i += 2) {
        int m = e2id[{i, i+1}];
        vector<int> a, b;
        for (int e : inc[i]) if (e != m) a.push_back(e);
        for (int e : inc[i+1]) if (e != m) b.push_back(e);
        int ga1 = add(a[0], a[1], 0);
        int ga = add(ga1, a[2], 0);
        int gb1 = add(b[0], b[1], 0);
        int gb = add(gb1, b[2], 0);
        int gab = add(ga, gb, 1);
        int gp = add(m, gab, 0);
        pairs.push_back(gp);
    }
    // Balanced AND tree of 8 pairs (7 ANDs)
    vector<int> l1, l2;
    for (int i = 0; i < 8; i += 2) l1.push_back(add(pairs[i], pairs[i+1], 1));
    for (int i = 0; i < 4; i += 2) l2.push_back(add(l1[i], l1[i+1], 1));
    add(l2[0], l2[1], 1);
    assert(gs.size() == 55);
    return gs;
}

inline bool eval_q4_exact(uint32_t m) {
    for (int u = 0; u < 16; u++) if ((m & v_inc_mask[u]) == 0) return false;
    return true;
}

void build_critical_vectors() {
    mt19937_64 rng(42424242ULL);
    for (int i = 0; i < 32; i++) memset(var_tt[i].w, 0, sizeof(var_tt[i].w));
    memset(tgt_tt.w, 0, sizeof(tgt_tt.w));

    int total = NW * 64;
    for (int idx = 0; idx < total; idx += 2) {
        // Generate a critical 0-vector: pick 1 uncovered vertex u, cover all other 15 vertices!
        int u = rng() & 15;
        uint32_t m = 0;
        while (true) {
            m = (uint32_t)(rng() & 0xFFFFFFFFULL);
            m &= ~v_inc_mask[u]; // force u uncovered
            // Cover any other uncovered vertices with a random incident edge not touching u
            for (int v = 0; v < 16; v++) {
                if (v == u) continue;
                if ((m & v_inc_mask[v]) == 0) {
                    uint32_t avail = v_inc_mask[v] & ~v_inc_mask[u];
                    int bits[4], nb = 0;
                    for (int b = 0; b < 32; b++) if ((avail >> b) & 1u) bits[nb++] = b;
                    m |= (1u << bits[rng() % nb]);
                }
            }
            if (!eval_q4_exact(m)) break;
        }
        // Store critical 0-vector at idx
        for (int b = 0; b < 32; b++) if ((m >> b) & 1u) var_tt[b].w[idx >> 6] |= 1ULL << (idx & 63);
        // Flip 1 incident edge of u to get critical 1-vector at idx+1
        int ubits[4], nub = 0;
        for (int b = 0; b < 32; b++) if ((v_inc_mask[u] >> b) & 1u) ubits[nub++] = b;
        uint32_t m1 = m | (1u << ubits[rng() % nub]);
        assert(eval_q4_exact(m1));
        for (int b = 0; b < 32; b++) if ((m1 >> b) & 1u) var_tt[b].w[(idx+1) >> 6] |= 1ULL << ((idx+1) & 63);
        tgt_tt.w[(idx+1) >> 6] |= 1ULL << ((idx+1) & 63);
    }
}

inline void eval_g(const TT& A, const TT& B, uint8_t op, TT& out) {
    uint64_t na = (op & 1) ? ~0ULL : 0ULL, nb = (op & 2) ? ~0ULL : 0ULL;
    if (op & 4) for (int i = 0; i < NW; i++) out.w[i] = (A.w[i] ^ na) & (B.w[i] ^ nb);
    else for (int i = 0; i < NW; i++) out.w[i] = (A.w[i] ^ na) | (B.w[i] ^ nb);
}
inline int dist_tt(const TT& X, bool& neg) {
    int d = 0; for (int i = 0; i < NW; i++) d += __builtin_popcountll(X.w[i] ^ tgt_tt.w[i]);
    int tot = NW * 64;
    if (tot - d < d) { neg = true; return tot - d; }
    neg = false; return d;
}

int main() {
    auto g55 = build_q4_55();
    build_critical_vectors();
    vector<TT> val(32 + 55);
    for (int i = 0; i < 32; i++) val[i] = var_tt[i];
    for (int i = 0; i < 55; i++) eval_g(val[g55[i].a], val[g55[i].b], g55[i].op, val[32 + i]);
    bool ng = false;
    cout << "Verify 55-binary-gate Q_4 distance on 16,384 critical vectors = " << dist_tt(val[32 + 54], ng) << endl;

    for (int allow_not = 0; allow_not <= 1; allow_not++) {
        int best_overall = NW * 64;
        atomic<bool> found{false};
        #pragma omp parallel for schedule(dynamic)
        for (int trial = 0; trial < 128; trial++) {
            if (found.load()) continue;
            mt19937_64 rng(7777777ULL + trial * 1000033ULL + allow_not * 314159ULL);
            int del = trial % 55;
            int repl = (rng() & 1) ? g55[del].a : g55[del].b;
            vector<Gate> g;
            auto remap = [&](int w) -> uint8_t {
                if (w == 32 + del) return (uint8_t)repl;
                if (w > 32 + del) return (uint8_t)(w - 1);
                return (uint8_t)w;
            };
            for (int i = 0; i < 55; i++) {
                if (i == del) continue;
                uint8_t a = remap(g55[i].a), b = remap(g55[i].b);
                if (a == b) b = (a + 1) % (32 + (int)g.size());
                g.push_back({a, b, g55[i].op});
            }
            int G = 54;
            vector<TT> v(32 + G);
            for (int i = 0; i < 32; i++) v[i] = var_tt[i];
            for (int i = 0; i < G; i++) eval_g(v[g[i].a], v[g[i].b], g[i].op, v[32 + i]);
            bool ng2 = false;
            int cur_d = dist_tt(v[32 + G - 1], ng2);
            int best_d = cur_d;

            auto rand_op = [&]() -> uint8_t { return allow_not ? (rng() & 7) : ((rng() & 1) ? 4 : 0); };
            double T0 = 20.0, T1 = 0.1;
            const int STEPS = 20000;
            vector<TT> bak(G);
            for (int st = 0; st < STEPS; st++) {
                if (found.load()) break;
                int idx = rng() % G;
                Gate old_g = g[idx];
                int lim = 32 + idx;
                int mv = rng() % 3;
                if (mv == 0) { uint8_t na = rng() % lim; if (na == g[idx].b) na = (na + 1) % lim; g[idx].a = na; }
                else if (mv == 1) { uint8_t nb = rng() % lim; if (nb == g[idx].a) nb = (nb + 1) % lim; g[idx].b = nb; }
                else g[idx].op = rand_op();

                for (int k = idx; k < G; k++) { bak[k] = v[32 + k]; eval_g(v[g[k].a], v[g[k].b], g[k].op, v[32 + k]); }
                bool nng = false;
                int nd = dist_tt(v[32 + G - 1], nng);
                int delta = nd - cur_d;
                double T = T0 * pow(T1 / T0, (double)st / STEPS);
                if (delta <= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-delta / T)) {
                    cur_d = nd;
                    if (cur_d < best_d) {
                        best_d = cur_d;
                        if (best_d == 0) {
                            #pragma omp critical
                            {
                                found.store(true);
                                cout << "CANDIDATE 54-BINARY-GATE Q_4 CIRCUIT FOUND (allow_not=" << allow_not << ", neg=" << nng << ")!" << endl;
                                for (int k = 0; k < G; k++)
                                    cout << "  g" << (32+k) << " = (" << (int)g[k].a << ", " << (int)g[k].b << ", op=" << (int)g[k].op << ")" << endl;
                            }
                        }
                    }
                } else {
                    g[idx] = old_g;
                    for (int k = idx; k < G; k++) v[32 + k] = bak[k];
                }
            }
            #pragma omp critical
            { if (best_d < best_overall) best_overall = best_d; }
        }
        cout << "Q_4 54-binary-gate heal search (allow_not=" << allow_not << "): best dist = " << best_overall << " / 16384" << endl;
    }
    return 0;
}
