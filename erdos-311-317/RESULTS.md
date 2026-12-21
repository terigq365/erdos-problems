# Erdős 311 / 317: results proved in this work

Labels as in the main README. Extracted from the work log; dead ends and evidence-only items are omitted.

## Results

| # | Result | Status | Where |
|---|---|---|---|
| 1 | Translation check: the Lean statement matches Erdős's question | done | notes #2945888 (POSTED) |
| 2 | Hneg ⇒ ¬erdos_311, where Hneg: ∀ε>0, δ(N) ≥ e^{−εN} infinitely often | **PROVED in Lean** (axioms propext, Classical.choice, Quot.sound only) | `Erdos311_Hneg.lean`, note #2945889 (POSTED) |
| 3 | Exact δ(N) for N = 1..72 (earlier table stopped at 25) | **CERTIFIED** (exact fractions, matches Kovac to 25) | `delta_table.tsv`, note #2946700 (POSTED) |
| 4 | δ(N) > 1/L(N) for every 5 ≤ N ≤ 10⁶ (exceptions exactly N = 1..4) | **CERTIFIED** (two independent scripts) | `beats_trivial.py`, `verify_sample.py`, note #2947692 (POSTED) |
| 5 | Persistence lemma: a failure of δ = 1/L cannot survive past a proper prime power | **PROVED** | note #2947692 (POSTED) |
| 6 | CRT lower bound: δ(N) ≥ e^{−0.704N} for 5 ≤ N ≤ 200, ≥ e^{−0.538N} for 73 ≤ N ≤ 200 | **CERTIFIED** (fast search = brute force to N = 120; never exceeds exact δ to 72) | `crt_bound.py`, `crt_bound2.py`, `crt2_*.txt` |
| 7 | **Two-point theorem**: if N₁ ≥ 100, N₁ < N₂ ≤ 1.25N₁ and δ = 1/L at both, they lie in one run | **PROVED** (exact check to 6·10⁶ + Dusart Thm 5.2, verified in the paper + ∏p < 4^y) | `two_point_theorem.md`, `pair_lemma_check.py` |
| 8 | Corollary: δ(N) > 1/L(N) for all N outside a set of size O(X^0.525) up to X (density zero) | **PROVED** (uses Baker–Harman–Pintz for the exponent) | `two_point_theorem.md` |
| 9 | Near-trivial theorem: {N : δ(N) ≤ e^{ηN}/L(N)} has upper density ≤ 6.25η, for 0 < η ≤ 0.03 | **PROVED** | `two_point_theorem.md` |
| 10 | Rough-number reformulation: the CRT bound over all primes > √N equals the "rough part" relaxation | **PROVED**, verified N = 10..32 | `crt_bound2.py` |
| 11 | Reduction: anti-concentration of e^{o(N)} rough sums at scale e^{−εN} ⇒ Hneg ⇒ answer "no" | **PROVED** (implication); hypothesis **OPEN** | this file |
| 12 | Reduction T_η ⇒ δ(N) ≥ e^{−(1−η)N} for all large N; random model says η < 1/4 works | **PROVED** (implication); T_η **OPEN** | this file |
| 13 | Conjecture C (subset sums of frac(L/p²)) matches the random model within a few % (N = 150–400) | **EVIDENCE** | this file |
| 14 | L/p mod p, for p ∈ (N/2, N], equidistributed (KS test at N = 2·10⁴, 10⁵); quadratic-residue share ≈ 1/2 | **EVIDENCE** | this file |
| 15 | Records argument can't beat 5/6 under adversarial spacing; Fekete, Baker/Schmidt, large sieve: each stops at a named barrier | **PROVED** (as limits of those methods) | note #2946700 (POSTED) |

## Spin-off: Erdős 317 (second question)
Question: for large n, is every nonzero Σ_{k≤n} δ_k/k (δ_k ∈ {−1,0,1}) strictly bigger than 1/L(n)?

| # | Result | Status | Where |
|---|---|---|---|
| 16 | Signed two-point theorem: if n₁ ≥ 149, n₁ < n₂ ≤ 1.15n₁ and both reach 1/L, they lie in one run (Π divides Q² − 1) | **PROVED** (exact check 149..7·10⁶, tail margin ≥ 0.117·n₁) | `pair_lemma_check_317.py`, `two_point_theorem.md` |
| 17 | Corollary: 317's second question holds for all n outside a set of size O(X^0.525) (density zero) | **PROVED** | same |
| 18 | 317 second question true for every 5 ≤ n ≤ 200 (exceptions exactly 2, 3, 4; brute force agrees to 14) | **CERTIFIED** | `beats_trivial_317.py` |
| 19 | Same for every 5 ≤ n ≤ 10⁶ (exceptions exactly 2, 3, 4) | **CERTIFIED** | `beats_trivial_317_1e6.txt` |
| 20 | Literature check: the 317 thread (8 comments, now closed) has no partial result on the second question; Kovac expects "yes" | done (that thread only; not a full literature search) | erdosproblems.com/forum/thread/317 |

## 2026-12-20 — Wilson reformulation (317/311), PROVED identity
- Let D(n) = n!/lcm(1..n) = ∏_{k≤n} k·e^{−Λ(k)}. For a prime n/2 < p ≤ n, Wilson's theorem gives
  n!/p ≡ −(n−p)! (mod p), and p ∤ D(n), so **L(n)/p ≡ −(n−p)!/D(n) (mod p)**.
  Checked exactly: 84,933 cases, n ≤ 1500, 0 mismatches (scratchpad attack/wilson.py).
- So n fails the 317 test iff **D(n) ≡ ±(n−p)! (mod p) for every odd prime p in (n/2, n]**:
  one fixed integer D(n) must match a factorial residue modulo every such prime.
- DEAD END (single-n neighbour trick): the two-point method needs two failing n; for one n,
  D(n) mod p reduces back to lcm(1..p−1) mod p, the same unknown quantity. No contradiction yet.


## 2026-12-20 — layer formulas + same-run lemma (317), PROVED (paper proof)
- Layer formulas (G = {n : some signs give L·Σ ε_k/k = ±1}). For a prime p ≥ 5 with p² > n:
  - p in (n/2, n]: L·S ≡ (L/p)·ε_p (mod p), so n ∈ G ⇒ L/p ≡ ±1.
  - p in (n/3, n/2]: L·S ≡ (L/p)(2ε_p + ε_{2p})/2 (mod p), so n ∈ G ⇒ L/p ≡ ±2 or ±2/3.
  - Checked on random signs: 50,240 cases, n < 400, 0 mismatches (scratchpad attack/layer2.py).
- **Same-run lemma.** Let n1 < n2 < 2·n1 be in G with L(n1) = L(n2), and let p ≥ 7 be a prime with n1/2 < p ≤ n2/2.
  Then n1 gives L/p ≡ ±1 and n2 gives L/p ∈ {±2, ±2/3} (mod p). These agree only if p divides 1, 3 or 5: contradiction.
  - Theorem 3 never covered same-run pairs, because there Q = 1 and Q² − 1 = 0.
  - With Theorem 3: for n1 ≥ 149, all of G ∩ [n1, 1.15·n1] lies in one run with no prime ≥ 7 in (n1/2, n2/2].
  - Higher layers (j vs j+1) give the same kind of clash for large p (sketch, NOT yet written out).
- Limit (honest): layers applied to ONE n cannot clash, because L mod p is unknown. Clashes need two n with related L.
  This sharpens the "almost all n" results; the full single-n proof is still OPEN.

## 2026-12-20 — multi-layer same-run lemma (317), PROVED (paper proof + exact finite check)
- Layer j (n/(j+1) < p ≤ n/j, p² > n, p > j): n ∈ G ⇒ L/p ≡ ±1/s (mod p), with s = Σ_{i≤j} ε_i/i for some signs.
- Two layers j < j' clash for prime p unless p divides lcm(1..j')·(s' ∓ s), a nonzero integer with |·| ≤ 2·lcm(1..j')·H_{j'},
  whenever the sets {±s} for layers j and j' are disjoint.
- Exact check for j, j' ≤ 20 (scratchpad attack/layers.py): the sets are disjoint for every pair EXCEPT
  (5,6), (9,10), (11,12), (14,15), (17,18), (19,20).
- **Lemma.** If n1 < n2 are in G with L(n1) = L(n2), then (n1, n2] contains no number j'·p with p prime,
  p > max(√n2, 2·lcm(1..j')·H_{j'}), j' ≤ 20 and j' ∉ {6, 10, 12, 15, 18, 20}. (j' = 1 is already excluded:
  p would be a prime in (n1, n2], which changes L.)
- Honest size of the gain: this restricts G within one run further, but the count bound stays O(x^0.525) per
  window [x, 1.15x] until almost-prime short-interval results are added. A single n is still OPEN.
- Overlapping pairs are genuine, not artefacts. Example for layers 5/6:
  1 + 1/2 + 1/3 − 1/4 + 1/5 = 1 + 1/2 − 1/3 + 1/4 + 1/5 + 1/6 = 107/60 (because 2/3 = 1/2 + 1/6).
  So a prime p with 5p ≤ n1 < 6p ≤ n2 gives NO clash. The lemma's exclusion list is necessary. DEAD END for those pairs.


## 2026-12-20 — calibration: harmonic-number link; cyclotomic angle
- DEAD END: lcm(1..n) = ∏_{k≤n} Φ_k(1), but Φ_k(1) is 1 or a prime, so this is just L = ∏ e^{Λ(k)} again. No new information mod p.
- Link (trivial, proved): for a prime p in (n/2, n], L(n)/k ≡ 0 (mod p) for k ≠ p, so **L(n)·H_n ≡ L(n)/p (mod p)**.
  So the core step says: for some p in (n/2, n], the integer L(n)·H_n is not ≡ ±1 (mod p).
- This is the same kind of question as the Eswarathasan–Levine / Boyd conjecture (J_p = {n : p | numerator of H_n} is finite).
  That conjecture is open since the 1990s and is settled only prime by prime by computation (all p ≤ 16843 except 1381; 2025 paper).
  Honest calibration: our core is in a family of problems that experts have not cracked in general.

## 2026-12-20 — single-congruence form of the 311 core (PROVED equivalence of the necessary condition)
- For 311, Sawin's lemma gives one common sign: N ∈ F ⇒ L/p ≡ e (mod p) for every odd prime p in (N/2, N].
  Summing, U(N) := Σ_{p} L/p = L·Σ_{N/2<p≤N} 1/p satisfies U ≡ e (mod p) for each such p (the other terms vanish mod p).
- So the 311 core is ONE explicit divisibility: **P(N) ∤ U(N) − 1 and P(N) ∤ U(N) + 1**, with P(N) = ∏_{N/2<p≤N, p odd} p.
  Sizes: log P ≈ N/2 and log U ≈ N, so the quotient would be about e^{N/2}. Everything is explicit, but no tool controls it.
- Same for 317, with signs: P(n) | Σ_p e_p L/p − 1 for some choice of signs e_p (2^{π} choices).
- Tried and FAILED this round (each reduces to "L mod p is unknown"): second-order info mod p² (adds one unknown digit
  per digit of constraint); pair identity (aq + bp)·L/(pq) ≡ 1 (mod pq) (always solvable by CRT).

