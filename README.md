> [!IMPORTANT]
> **Consolidated Repository Notice:** This repository has been consolidated into **[`bcdennis/protected-graph-circuit-complexity`](https://github.com/bcdennis/protected-graph-circuit-complexity)** (under [`prior_tracks/r34-circuit-bounds/s4-lower-bound/`](https://github.com/bcdennis/protected-graph-circuit-complexity/tree/main/prior_tracks/r34-circuit-bounds/s4-lower-bound)).
>
> See **[`LEAN_VERIFICATION_STATUS.md`](https://github.com/bcdennis/protected-graph-circuit-complexity/blob/main/LEAN_VERIFICATION_STATUS.md)** for what is now pure Lean 4.36.0 verified vs. what remains Python/C++ verified (`50 <= C(S_4) <= 56` JSONL certificates remain hosted on this repo's `v1.0.0` release for backward-compatible downloads).

---

# R34 Results: `50 ≤ C(S_4) ≤ 56` (Verified) & Ladder Pendant Findings

**Headline Result (Independently Verified in Zero-Dependency Python):**
We improved Colin N. Kupitz's published circuit-size window for canonical 4-variable 3-SAT (`S_4 = NOT COVER(Q_4)` in the counted binary AND/OR + unary NOT basis, `e20-p-vs-np.html` v0.3) from **`45 ≤ C(S_4) ≤ 56`** to **`50 ≤ C(S_4) ≤ 56`**—raising the proved lower bound by **+5 gates** and cutting the open gap from 11 gates down to **6**.

> **Disclosure:** **99% Gemini-Neon-assisted, not yet human-reviewed.** All proof certificates and lemmas were discovered and implemented with AI assistance and checked mechanically by the standalone zero-dependency Python verifier (`verify_cert.py`) and exhaustive small-circuit test suite (`test_lemmas_exhaustive.py`). Independent human mathematical review of Lemmas 1–2 and `verify_cert.py` is pending.

---

## Quick Replay

Because each uncompressed `.jsonl` certificate is ~252.5 MB (exceeding GitHub's 100 MB per-file Git limit), both certificates are published as lossless `.jsonl.gz` archives on the **[v1.0.0 GitHub Release](https://github.com/bcdennis/r34-s4-50-certs/releases/tag/v1.0.0)**. Once decompressed, both `.jsonl` files—along with `verify_cert.py`, `test_lemmas_exhaustive.py`, `gen_s4_50_cert.cpp`, and `ub_q4_heal.cpp`—are byte-for-byte identical to the original SHA-256 digests.

```bash
# 1. Clone this repository
git clone https://github.com/bcdennis/r34-s4-50-certs.git
cd r34-s4-50-certs

# 2. Download and decompress both JSONL certificates from the v1.0.0 GitHub Release
curl -fLO https://github.com/bcdennis/r34-s4-50-certs/releases/download/v1.0.0/cert_s4_fc48.jsonl.gz
curl -fLO https://github.com/bcdennis/r34-s4-50-certs/releases/download/v1.0.0/cert_s4_mon49.jsonl.gz
gunzip cert_s4_fc48.jsonl.gz cert_s4_mon49.jsonl.gz

# 3. Verify file integrity
sha256sum -c SHA256SUMS.txt

# 4. Independently verify both certificates from scratch (zero external dependencies, ~50s total)
python3 verify_cert.py cert_s4_fc48.jsonl
python3 verify_cert.py cert_s4_mon49.jsonl

# 5. Exhaustive small-circuit soundness check of both lemmas (~2s)
python3 test_lemmas_exhaustive.py

# 6. Optional: regenerate both certificates from scratch (32 cores ~13s)
g++ -O3 -fopenmp -std=c++20 gen_s4_50_cert.cpp -o gen_s4_50_cert && ./gen_s4_50_cert
```

---

## Included Files

- `verify_cert.py`: Zero-dependency standalone Python certificate verifier (checks every clause, explicit variable bijection `perm`, read-once predicate, and complete first-gate enumeration from scratch with zero trust in C++).
- `cert_s4_fc48.jsonl`: Verified free-complement binary circuit lower-bound certificate (`211,640` declarations, `1,341,372` signed first-gate cases → `B(COVER(Q_4)) ≥ 48`).
- `cert_s4_mon49.jsonl`: Verified monotone binary circuit lower-bound certificate (`211,640` declarations, `670,686` monotone first-gate cases → `B_mon(COVER(Q_4)) ≥ 49`).
- `gen_s4_50_cert.cpp`: OpenMP C++20 generator that produces both certificates in `./`.
- `test_lemmas_exhaustive.py`: Exhaustive small-circuit soundness checker (0 violations across all 256 3-variable free-complement functions and all 144 non-trivial 4-variable monotone functions of size ≤ 5).
- `ub_q4_heal.cpp`: 54-binary-gate heuristic healing search starting from the 55-binary-gate matching circuit over 16,384 critical boundary vectors (non-exhaustive; best Hamming distance `467 / 16,384`).
- `SHA256SUMS.txt`: SHA-256 checksums for all files in this bundle.

---

## 1. Target B: `50 ≤ C(S_4) ≤ 56` Comparison Table

| Quantity | Kupitz (`e20-p-vs-np.html` v0.3) | Verified Here | Gain |
|---|---|---|---|
| 3-edge absent `Q4_e000` (24/24 `Aut(Q_4)` orbits) | — | **`≥ 41`** | base layer |
| 2-absent + 1-present `Q4_e001` (54/54 `Aut(Q_4)` orbits) | — | **`≥ 40`** | base layer |
| 2-edge absent `Q4_e00` (6/6 symmetry classes) | `≥ 38` | **`≥ 44`** | **+6** |
| 1-absent + 1-present `Q4_e01` (6/6 symmetry classes) | — | **`≥ 42`** | base layer |
| 1-edge absent `Q4_e0` (free-complement) | `≥ 41` | **`≥ 46`** | **+5** |
| 1-edge present `Q4_e1` (free-complement) | `≥ 40` | **`≥ 44`** | **+4** |
| `COVER(Q_4)` free-complement `B(COVER(Q_4))` | `≥ 43` | **`≥ 48`** | **+5** |
| `COVER(Q_4)` monotone `B_mon(COVER(Q_4))` (1-NOT) | `≥ 44` | **`≥ 49`** | **+5** |
| **4-variable 3-SAT `C(S_4)` (counted AND/OR/NOT)** | **`45 ≤ C(S_4) ≤ 56`** | **`50 ≤ C(S_4) ≤ 56`** | **+5 (gap 11 → 6)** |

### Counted-NOT Assembly (`C(S_4) ≥ 50`)
- **0 NOT gates:** Impossible since `S_4(0^32) = 1 > 0 = S_4(1^32)`.
- **≥ 2 NOT gates:** Binary gates form a free-complement circuit for `COVER(Q_4)` (up to output negation), giving `B(COVER(Q_4)) + 2 ≥ 48 + 2 = 50`.
- **1 NOT gate:** By Kupitz's 1-NOT isolation lemma (`e20-p-vs-np.html` §7), the remaining binary gates compute `COVER(Q_4)` as a pure monotone (AND/OR-only) circuit, giving `B_mon(COVER(Q_4)) + 1 ≥ 49 + 1 = 50`.

---

## 2. Two New Elementary Lemmas (Self-Contained Proofs)

Both lemmas follow from the exact **DAG Constant-Propagation Conservation Identity**:

Let `C` be a minimum-size binary AND/OR circuit (with optional free wire inversions) for `f`, and let `rho` restrict primary inputs `dom(rho)` such that `f|_rho` is non-constant. Propagating constants greedily in topological order deletes a set `D` of gates, where each `v in D` receives `i(v) in {1, 2}` constant inputs and emits `o(v)` constant wire-inputs to downstream gates in `D`. Because `f|_rho` is non-constant and `C` has no dead code, every gate becoming constant has `o(v) >= 1`. Hence `1 - i(v) + o(v) >= 0` for all `v in D`, and counting constant wire-inputs gives:

    |D| = sum_{z in dom(rho)} fanout(z) + sum_{v in D} (1 - i(v) + o(v)).

Any gate `v in D` receiving a single constant input (`i(v) = 1`) that still forces `v` constant (`o(v) >= 1`) contributes at least `+1` bonus gate to `|D|`.

### Lemma 1 — Split-Polarity Fanout-2 Lemma (Free-Complement Basis)
Let `g = (x = a) OR (y = b)` be a first gate of a minimum free-complement circuit `C` for `f`. If `f|_{y=b}` depends on `x` (forcing `fanout(x) >= 2`) and both `f|_{x=a}` and `f|_{x=1-a}` are non-constant, then:

    B_g(f) >= min(B(f|_{x=a}) + 4, B(f|_{x=1-a}) + 3).

**Proof.** If `fanout(x) >= 3`, then `x = a` gives `|D| >= 3 + 1 = 4` (from `g` alone) and `x = 1 - a` gives `|D| >= 3`. Otherwise `fanout(x) = 2`, so `x` feeds only `g` and one other gate `g_x != g`, which has a unique controlling value `c in {a, 1 - a}` on `x`.
- If `c = 1 - a`: under `x = 1 - a`, gate `g` becomes a non-constant pass-through wire, so no ancestor of `g_x` becomes constant. Thus `i(g_x) = 1` and `o(g_x) >= 1`, giving `|D| >= 2 + 1 = 3`.
- If `c = a`: under `x = a`, gate `g` has `i(g) = 1, o(g) >= 1`. If `i(g_x) = 1`, both `g` and `g_x` contribute `+1`, giving `|D| >= 4`. If `i(g_x) = 2` with `g` feeding `g_x` directly, minimality forbids `o(g) = 1` (any 2-gate subgraph `(g, g_x)` on `(x, y)` collapses to `<= 1` binary gate), so `o(g) >= 2` and `g` contributes `+2`, giving `|D| >= 4`. Otherwise, the earliest intermediate gate `u not in {g, g_x}` becoming constant precedes `g_x`, does not read `x`, and receives its only constant from `g`, so `i(u) = 1, o(u) >= 1`, giving `|D| >= 2 + 1 + 1 = 4`. QED.

### Lemma 2 — Monotone 5-Gate Dichotomy Lemma (Monotone AND/OR Basis)
Let `g = x OR y` be a first gate of a minimum **monotone** (AND/OR-only) circuit `C` for `f` with `dx = dy = 2`, and suppose `f|_{x=0}, f|_{x=1}, f|_{y=0}, f|_{y=1}, f|_{x=0,y=0}` are all non-constant. Then:

    B_mon,g(f) >= min(B_mon(f|_{x=0}) + 3, B_mon(f|_{y=0}) + 3,
                      B_mon(f|_{x=1}) + 5, B_mon(f|_{x=0,y=0}) + 5).

**Proof.** Suppose `x = 0` and `y = 0` each delete `<= 2` gates, and `x = 1` deletes `<= 4` gates.
1. From `x = 0` and `y = 0` deleting `<= 2` gates, `fanout(x) = fanout(y) = 2`, and the unique other gates reading `x` and `y` are OR gates `g_x = x OR W_x` and `g_y = y OR W_y` (else an AND gate would be controlled by `0`, deleting `>= 3` gates by Lemma 1). Also `g_x != g_y`, else `g_x = x OR y = g` duplicates `g`.
2. Under `x = 1`, `W_x` cannot become constant: monotonicity forbids `W_x|_{x=1} = 0` (which would make `W_x = 0`), while `W_x|_{x=1} = 1` implies `x OR W_x = W_x`, making `g_x` redundant. Hence `i(g_x) = 1`, so `g` and `g_x` each contribute `+1` to `|D_{x=1}| >= 4`.
3. Because `|D_{x=1}| <= 4`, we must have `o(g) = o(g_x) = 1` with unique successors `h_g, h_x`. Moreover `h_g != h_x`: if `g = x OR y` and `g_x = x OR W_x` fed only a common successor `h`, replacing the 3-gate block by `x OR (y AND W_x)` or `x OR (y OR W_x)` would save 1 gate. Thus `i(h_g) = 1`, and `h_g` must be an AND gate `h_g = g AND A` (an OR gate would become `1` with `o(h_g) >= 1`, giving `|D_{x=1}| >= 5`).
4. Now set `(x = 0, y = 0)`: both `g_x` and `g_y` become non-constant pass-throughs, and `g` becomes `0` with unique successor `h_g = g AND A`. Hence no other constant gate exists anywhere before `h_g`, so `i(h_g) = 1`, `h_g` becomes `0` with `o(h_g) >= 1`, and `|D_{00}| >= 2 + 2 + 1 = 5`. QED.

---

## 3. Target A: Infinite Ladder Pendant Challenge (`P(k) = S(k) + 3`)

- **Status:** Remains **OPEN** for all `k` (neither proved for all `k` nor refuted by a 2-gate counterexample).
- **Unconditional 2-Gate Splice Characterization (all `k`):** Any counterexample `P(k) <= S(k) + 2` must have `fanout(v) = 1` (`g = v AND Z`, controlling at `v = 0`), `fanout(e) = 1` (`h = e OR U`, controlling at `e = 1`), and `g != h`, such that `(e=0, v=1)` leaves a minimum `S(k)`-gate circuit `C_0` for `F_k` into which splicing `h` alone computes `F_k|_{x_1 <- x_1 OR e}` and splicing `g` alone computes `v AND F_k`.
- **Bipartition-Parity Observation (C++ runs, hypothesis for `S(10) = 65`):** Under our gate-elimination solver, proving `D_k = S(k) + 6` alternates rails by parity of `k`: odd `k = 5` proved same-rail `D_same(5) = 36` (2.54 s) while opposite-rail failed; even `k = 6` proved opposite-rail `D_opp(6) = 43` (64.71 s) while same-rail failed—matching Kupitz's odd `k = 7` same-rail `D_same(7) = 50` and pointing to opposite-rail `D_opp(8) = 57` as the natural target for extending `S(9) = 58` to `S(10) = 65`.

---

## 4. Disclosure & Scope
- **99% Gemini-Neon-assisted, not yet human-reviewed.** Discovery, implementation, and certificate generation were AI-assisted, with deterministic standalone Python verification (`verify_cert.py`, `test_lemmas_exhaustive.py`) and Janus 3.2 verification/audit (`janus_deduct` 6/6 entailed; `janus_ascent` `artifact_attested_passed`, `goodhart_audit.flagged = false`).
- Independent human peer review of Lemmas 1–2 and `verify_cert.py` is pending.
- These are finite Boolean circuit complexity bounds and do not bridge the asymptotic barrier to `P != NP`.
