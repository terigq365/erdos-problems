# Erdős 551: R(C_m, K_n) = (m−1)(n−1)+1 for m ≥ 4n−4 (n ≥ 8), so for K₈ every m ≥ 28

Vemir Michael Ambartsoumean (@terigq365), working with Claude (Anthropic). 2026-12-24.
Status: **[paper proof, unrefereed]**. Every path-order construction is also checked against exact computation, and
every case inequality is checked by an exhaustive parameter script (section 7). This does **not** solve Erdős 551.

## Result
**Theorem.** For n ≥ 8 and m ≥ 4n − 4, R(C_m, K_n) = (m−1)(n−1)+1.

- **What this improves.** Nikiforov (CPC 14, 2005; arXiv:math/0404501) proved m ≥ 4n+2. We found no explicit improvement of that bound: Keevash–Long–Skokan (arXiv:1807.06376) is ineffective, and Madarasi (arXiv:2003.12691) is the multicolour form with the same 4κ+2.
- **For K₈.** R(C_m, K_8) = 7m − 6 for every m ≥ 28.
- **What was known before for K₈:** m = 8 (Jaradat–Alzaleq 2007), m = 9 (Bataineh–Jaradat–Al-Zaleq 2011), 10 ≤ m ≤ 15 (Baniabedalruhman, JJMS 2023) and m ≥ 34 (Nikiforov, with the repair in `nikiforov_case41_repair.md`).
- **Still open for K₈: 16 ≤ m ≤ 27.**

The proof is Nikiforov's, run with exact constants. It uses two inputs of ours:
- a sharper description of the path orders inside a saw (section 3), which removes the slack in Cases 3 and 4;
- the repair of Case 4.1 and of the bridge end block (`nikiforov_case41_repair.md`).

With those, the only obstruction below 4n+2 is Nikiforov's Lemma le1.3. It needs p+1 ≥ 4r, which is exactly m ≥ 4n − 4.

## 1. Setting (shifted notation, as in Nikiforov)
- r = n−1 and p = m−1, so the claim is r(K_{r+1}, C_{p+1}) = pr+1 for p ≥ 4r−1 and r ≥ 7.
- We argue by induction on r. The base case is r ≤ 6, where the formula is known for all m ≥ n. For n = 7 this is Chen–Cheng–Zhang, Eur. J. Combin. 29 (2008) 1337–1352; n ≤ 6 is classical.
- The induction step uses the statement for r−1 with the same p, and p ≥ 4r−1 ≥ 4(r−1)−1, so the step goes through.

Let G be C_{p+1}-free with |G| = pr+1 and α(G) ≤ r. As in Nikiforov:
- δ(G) ≥ p (induction) and G is 2-connected (Lemma le3, induction).
- **Saw.** G has a saw S = (v_1, …, v_{2k+1}) of degree d ≥ p − r (Lemma le1). Its hubs are g = v_{2k} and h = v_{2k+1}.
- **Size of the saw.** Lemma le1.3 gives cycles of every order in [4r, 2k+1] when k ≥ 2r. So if 2k+1 ≥ p+1 ≥ 4r, then C_{p+1} ⊆ G, a contradiction. Hence 2k+1 ≤ p. **This is the only place p ≥ 4r−1 is needed.**
- **The parameter t.** Put t = 2k − d. Each hub misses at most t of the other 2k vertices of S. Moreover t ≤ r−1 and k − t ≥ (p+1)/2 − r ≥ r − 1/2.

For r = 7 and p ≥ 27 this means k ≥ t+7.

R_S(x, y) denotes the set of orders of x–y paths inside S.

## 2. Tools from Nikiforov (unchanged)
- **pr1(i).** A backbone segment of order q that avoids the edge v_1v_{2k+1} has reductions of every order in [⌈q/2⌉+1, q].
- **Lemma super.** If d ≥ 2(2k+1)/3, then [2, 2k+1] ⊆ R_S(g, h). This holds here because d ≥ p−r ≥ 2p/3 ≥ 2(2k+1)/3.
- **Lemma lux.** For consecutive x, y: [t+6, 2k+1] ⊆ R_S(x, y).
- **Chopping.** Reductions of a path of order l in a graph with α ≤ a hit every 2a-interval in [l].
- **Collating.** Suppose [a, b] ⊆ R₁ with b − a ≥ K − 1, and R₂ hits every K-interval in [L₁, L₂] with L₂ ∈ R₂. Then there are cycles of every order in [a + L₁ + K, b + L₂].
- **Erdős–Gallai path bounds** (Theorem thErGa, Lemma ErGa1).
- **Sharpened flat** (`nikiforov_case41_repair.md` §3). For x ≠ y there is l' ∈ [d+1, 2k+1] with [⌈l'/2⌉+6, l'] ⊆ R_S(x, y). Only the general-n statement uses this; for r = 7 it is not needed.

## 3. Path orders in a saw (new)
Let H = N(h) and G_N = N(g) within P = v_1 … v_{2k}. Both v_1 and v_{2k} lie in H, and v_{2k−1} lies in both H and G_N. Each hub misses at most t vertices of P.

**Ray lemma.** Let W = (w_1, …, w_m) be a segment of P, in either direction, and z a hub. Let s be the number of z-misses in W, and let q* be the last position adjacent to z. Then:
- the orders of w_1–(z-neighbour) paths inside W include [s+2, q*];
- they also include q* itself.

*Proof.*
- **For A ∈ [s+2, q*], we need a z-neighbour w_q with q ∈ [A, 2A−2].** Then pr1(i) applied to w_1…w_q gives order A.
- **If 2A−2 ≥ q*,** take q = q*.
- **Otherwise,** [A, 2A−2] ⊆ [1, q*) has A−1 > s positions, so it cannot consist only of misses. ∎

Concatenating disjoint rays through hubs adds their order sets (Minkowski sums). In every construction below the rays use disjoint parts of P, so their miss counts add to at most t per hub.

**Lemma Z (P-pairs).** Let x = v_i and y = v_j with i < j ≤ 2k, and put Δ = j − i. Let ρ_i be the run of h-misses just right of x, and ρ_j the run just left of y. Each construction below gives an interval [≤ t+5, upper]:
- **C1:** left ray x→v_1 side, then h, then the right ray from y. Upper end 2k+2−Δ.
- **C2:** left ray, then h, then the ray from y down to v_{i+ρ_i+1}. Upper end j+1−ρ_i.
- **C3:** the symmetric construction. Upper end 2k−i+2−ρ_j.

Hence R_S(x, y) ⊇ [t+5, U] with **U ≥ min(k+6, ⌈(3k−t)/2⌉)** (needs k ≥ t+5). Proof of the bound on U:
- If C1 < k+6, then Δ ≥ k−3.
- Some h-neighbour lies strictly between x and y; otherwise Δ ≤ t+1. So the runs are disjoint and ρ_i + ρ_j ≤ t.
- Therefore max(C2, C3) ≥ (2k+3+Δ−ρ_i−ρ_j)/2 ≥ (3k−t)/2.

**Lemma Z (H-pairs).** For y = v_j with j ≤ 2k:
- **H0:** y's left ray down to v_1, then h. Gives [t+3, j+1].
- **H1:** y's right ray, then h. Gives [t+3, 2k−j+2].
- **H2:** h, then v_1, then a ray up to a g-neighbour, then g, then a ray from v_{2k−1} down to y. Gives [t+6, 2k+1−λ], where λ ≤ t is the g-miss run below y. If g has no neighbour below y, then j ≤ t+1 and H1 already reaches k+6.

Since max(j+1, 2k−j+2) ≥ k+2, these combine to **R_S(h, v_j) ⊇ [t+3, k+6]**. The pair (h, g) is covered by Lemma super.

**Residual lemma (k, t) = (13, 6)**, needed only for m = 28:
- **Setup.** If U < 18 for a P-pair, the inequalities force Δ = 11, ρ_i + ρ_j = 6, x = v_{5+ρ} and y = v_{16+ρ}.
- **D:** left ray, then h, then v_{i+ρ+1}, then up to a g-neighbour, then g, then a ray from v_{25} down to y. Gives [≤ 14, 27−λ−ρ].
- **D':** the mirror path, using the h-run at y and the g-neighbours near x. Gives [≤ 14, 21+ρ−μ−e].
- **Why one of them reaches 18.** If D fails, then λ + ρ ≥ 10, which forces μ + e ≤ 3 because g has only 6 misses. Then D' reaches 18.
- **Conclusion.** R_S(x, y) ⊇ [11, 18].

## 4. The cases (r = 7, p ≥ 27; general r in section 6)
Notation:
- r₁ = α(B) ≤ ⌊(r+1)/2⌋ for the chosen end block B, and r₁ + r₂ ≤ r+1.
- l₁ ≤ 2r₂+1 is the shortest z–u₂ path.
- l ≥ ⌊p/2⌋+1 is the long path in B.

| Case | Ingredients | Conditions to check |
|---|---|---|
| 1 | super [2, 2k+1]; chopping in G*, K = 2r | 2k−1 ≥ 2r−1; 2r+3 ≤ p+1 ≤ 2k+1+l |
| 2 | lux [t+6, 2k+1]; chopping in B, K = 2r₁ | d−5 ≥ 2r₁−1; t+7+2r₁ ≤ p+1 |
| 3 | Lemma Z; chopping, K = 2r₁ with r₁ ≤ ⌊r/2⌋, l > p/2 | b−a ≥ 2r₁−1; a+1+2r₁ ≤ p+1 ≤ b+l |
| 4.1 | Lemma Z; chopped Q on [l₁, l+l₁−1] | b−a ≥ 2r₁−1; a+l₁+2r₁ ≤ p+1 ≤ b+l+l₁−1 |
| 4.2 | Lemma Z; chopping in B, path l ≥ p | b−a ≥ 2r₁−1; a+1+2r₁ ≤ p+1 ≤ b+p |
| 4, bridge end block | `nikiforov_case41_repair.md` §7 | 2r+2 ≤ p |

The (mind) steps and the choice of u₁ are as in Nikiforov; they use |S| ≤ p. The tightest point is Case 4.1 with:
- t = 6, k = 13, p = 27;
- r₁ + r₂ = 8 and l₁ = 2r₂+1.

There, P-pairs use [t+5, ·] = [11, 18] from the residual lemma, and H-pairs use [t+3, ·] = [9, 19]. The lower end is then at most 11 + 17 = 28 = p+1.

## 5. Conclusion for K₈
All conditions hold for every p ≥ 27 (`code/cases.py` with the H0 and residual bounds). So R(C_m, K_8) = 7m−6 for m ≥ 28.
- **p = 26** fails only at le1.3 (p+1 = 27 < 4r = 28) and at one residual Case 4.1 configuration.
- **Going lower** therefore needs a stronger form of le1.3.
- **How loose le1.3 is.** Small "ring of cliques" saws with α = r miss cycle lengths only up to about 2r−1. That suggests the true threshold is near 2r, far below 4r.

## 6. General n
**r ≥ 12 (n ≥ 13): analytic.** Assume p ≥ 4r−1. Then k − t ≥ (p+1)/2 − r ≥ r ≥ 12, so (3k−t)/2 ≥ k+6. No residual pairs occur, and U ≥ k+6.
- Lemma Z joins the sharpened flat interval [⌈l'/2⌉+6, l'] with no gap, because ⌈l'/2⌉+6 ≤ k+7.
- So R_S(x, y) ⊇ [t+5, l'] for P-pairs and ⊇ [t+3, l'] for H-pairs, with l' ≥ d+1.

The binding conditions then hold:
- **Case 4.1 lower end:** t+5 + l₁ + 2r₁ ≤ (r+4) + (2r+3) = 3r+7 ≤ p+1.
- **Interval length:** b − a ≥ d+1−t−5 = 2(k−t) − 4 ≥ 2r−4 ≥ r ≥ 2r₁−1.
- **Upper end:** l' + l + l₁ − 1 ≥ (p−r+1) + (⌊p/2⌋+1) + 1 > p+1.
- **Cases 1–3 and 4.2:** these have smaller lower ends and the same upper ends.
- **Cases 1 and 2:** these need only p ≥ 3r and p ≥ 2r+6.
- **Bridge end block:** needs only p ≥ 2r+2.

**7 ≤ r ≤ 27: by computation.** `code/cases.py` enumerates every condition, adversarially over (k, t, r₁, r₂, l₁, l') and both pair types.
- **r = 7:** every p ≥ 27 passes, using the residual lemma. Without it, p ≥ 28.
- **8 ≤ r ≤ 27:** every p in [4r−1, 4r+5] passes, and for r ≤ 16 the check runs up to 5r+11.
- **Larger p:** the analytic argument above (for r ≥ 12) and Nikiforov's argument as repaired (for p ≥ 4r+5) cover it.

Hence the theorem holds for all n ≥ 8 and m ≥ 4n−4.

## 7. Checks
- **`code/check_lemma.c`** compares C1–C3, H0–H2, D, D', the combined Lemma Z bounds and Lemma super against exact R_S(x, y). It ran on 240 random saws with k = 6–9, testing more than 1,000,000 path orders in total, with 0 violations.
- **`code/sawx.c`** is the earlier exhaustive search over hub miss sets for k ≤ 7, with 0 counterexamples.
- **`code/cases.py`** enumerates every case, every (k, t, r₁, r₂, l₁), every pair type, and (for general r) every flat length l'.
- **`code/sawgap.c`** is the search for saws missing a long cycle length (the le1.3 tightness probe).
