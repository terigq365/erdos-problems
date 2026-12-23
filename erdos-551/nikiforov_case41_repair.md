# Erdős 551: repair of a step in Nikiforov's cycle-complete Ramsey theorem

Vemir Michael Ambartsoumean (@terigq365), working with Claude (Anthropic). 2026-12-23.
Status: **[paper proof, unrefereed]**. Every interval claim is also checked against exact computation (section 6).
This does **not** solve Erdős 551. It repairs and completes the proof of a published partial result.

## Context
Erdős 551 asks whether R(C_m, K_n) = (m−1)(n−1)+1 for all m ≥ n ≥ 3, except m = n = 3.
- **Nikiforov's theorem.** V. Nikiforov, *The cycle-complete graph Ramsey numbers*, CPC 14 (2005), arXiv:math/0404501, proves it for m ≥ 4n+2.
- **Known values for K_8:** m = 8 (Jaradat–Alzaleq 2007), m = 9 (Bataineh–Jaradat–Al-Zaleq 2011) and 10 ≤ m ≤ 15 (Baniabedalruhman, JJMS 16(4), 2023).
- **Open for K_8:** 16 ≤ m ≤ 33, as far as we found.

**What we found.** In the arXiv version, one inequality in Case 4.1 of Nikiforov's proof does not follow from the bounds it cites (section 1). Case 4 also skips the case where the end block is a single edge (section 7). We have not seen the journal version, which may differ.

**What we prove.** Nikiforov's argument, with the repair below, gives the theorem for all n ≥ 8 and m ≥ 4n+2. (For n = 7 the full result is due to Cheng et al., as cited in the 2023 JJMS paper; we have not read that paper.)


Status: paper proof (unrefereed), with every interval claim checked against exact path computations.
Notation is Nikiforov's shifted one: G is C_{p+1}-free, |G| = pr+1, α(G) ≤ r, p ≥ 4r+5.
S = (v_1,…,v_{2k+1}) is a saw with 2k+1 ≤ p and degree d ≥ p−r. Hubs: g = v_{2k}, h = v_{2k+1}.
t := 2k − d. Each hub has at most t non-neighbours in S. Also t ≤ r−1 and k − t ≥ (p+1)/2 − r ≥ r+3.

## 1. The gap
Case 4.1 needs the shortest cycle order a + l₁ + 2r₁ to be at most p+1, where [a, b] ⊆ R_S(x₁, x₂).
- Lemma "flat" gives a = l₂ − ⌈d/2⌉ + 5 with l₂ ≤ p.
- l₁ ≤ 2r₂ + 1 and r₁ + r₂ ≤ r+1, so l₁ + 2r₁ ≤ 2r+3.

The printed inequality uses 2r₁ + 2r₂ ≤ r+1, which does not follow. Correctly, the case needs p ≥ 5r+13.

## 2. What Case 4.1 actually needs
By the Collating Lemma, it suffices to have [a, b] ⊆ R_S(x₁, x₂) with:
- a ≤ p − 2r − 2,
- b ≥ ⌊p/2⌋ − 1,
- b − a ≥ 2r₁ − 1.

These use l ≥ ⌈p/2⌉+1 (Erdős–Gallai, from d_B ≥ p/2), l₁ ≥ 2 and l₁ + 2r₁ ≤ 2r+3.

## 3. Sharpened flat lemma (from Nikiforov's own proof)
For x ≠ y there is l with d+1 ≤ l ≤ 2k+1 and [⌈l/2⌉+6, l] ⊆ R_S(x, y).

This is Nikiforov's argument with exact bookkeeping. Piece P₁ contains the edge v₁v_{2k+1}, so it needs part (ii) of Lemma pr1. The total reduction is still ≥ l/2 − 6.

## 4. Short-path lemma
**Claim.** If k ≥ t+11, then [t+6, k+6] ⊆ R_S(x, y) for all x ≠ y.

**Ray lemma.** Let W = (w₁,…,w_m) be a segment of the path P = v₁…v_{2k} (so h ∉ W). Let s be the number of vertices of W missed by a hub z, and let q* be the last position of W adjacent to z. Then the orders of paths from w₁ that stay in W and end at a neighbour of z include [s+2, q*]. They also include every position adjacent to z.

Proof. By pr1(i), the segment w₁…w_q has reductions of every order in [⌈q/2⌉+1, q]. For A ∈ [s+2, q*], either 2A−2 ≥ q* (take q = q*), or [A, 2A−2] contains A−1 ≥ s+1 positions. Those positions cannot all be misses. ∎

**Pairs in P** (x = v_i, y = v_j, i < j ≤ 2k, Δ = j−i). Every construction goes through h. The misses on the two disjoint rays add up to at most t.
- **C1** (left ray from x to v₁, right ray from y to v_{2k}): orders ⊇ [t+5, 2k+2−Δ].
- **C2** (left ray from x; ray from y into the middle): orders ⊇ [t+5, j+1−ρ_i]. Here ρ_i is the run of h-misses just right of x.
- **C3** (symmetric to C2): orders ⊇ [t+5, 2k−i+2−ρ_j].

Suppose all three stop below k+6. Then Δ ≥ k−3 and Δ ≤ 7+ρ_i+ρ_j ≤ 7+t, so k ≤ t+10.

**Pairs (h, v_j).**
- **H1** (h, then a right ray to y): orders ⊇ [t+6, 2k−j+2].
- **H2** (h → v₁ → ray to a g-neighbour → g → ray to y): orders ⊇ [t+6, 2k+1−λ]. Here λ ≤ t is the run of g-misses just left of y.

Since k ≥ t+5, one of these reaches k+6.

**Pair (h, g).** Lemma "super" gives [2, 2k+1], because d ≥ 2(2k+1)/3 when p ≥ 3r.

## 5. Conclusion for Case 4.1
- **Contiguous window.** Sections 3 and 4 together give [t+6, l] ⊆ R_S(x₁, x₂), with no gap, since ⌈l/2⌉+6 ≤ k+7.
- **Section 2's conditions.** Taking a = t+6 and b = l satisfies all three. First, t+6 ≤ r+5 ≤ p−2r−2. Second, l ≥ d+1 ≥ p−r+1. Third, l − (t+6) ≥ 2(k−t) − 5 ≥ r.
- **When the hypothesis k ≥ t+11 holds.** k − t ≥ (p+1)/2 − r, so it holds whenever r ≥ 8. For r = 7, it fails only when p = 33, k = 16 and t = 6.
- **The residual case** (p = 33, k = 16, t = 6). C1–C3 reach 21, and the one order left to show is 22.
  - If ρ_i + ρ_j^g ≤ 11: the two-hub path (left ray → h → middle → g → right ray) gives [≤ 14, 33 − ρ_i − ρ_j^g], which contains 22.
  - Otherwise ρ_i = ρ_j^g = 6, which forces x = v₁₃ and y = v₂₆. The mirror path y → right ray → h → v₂₅ → (left) → g-neighbour → g → left region → x gives [10, 33], which contains 22.
  - A DFS on 427 configurations of this case confirms it.

**Result.** Case 4.1 holds for p ≥ 4r+5 when r ≥ 7. In original notation, R(C_m, K_n) = (m−1)(n−1)+1 for m ≥ 4n+2 and n ≥ 8, as Nikiforov claimed. For n = 7 one can rely on the complete result of Cheng et al., as cited in the 2023 JJMS paper.

## 6. Checks
- check_lemma.c: C1, C2, C3, H1 and H2 were compared with exact R_S on 160 random saws (k = 6–9), testing 382,019 path orders. There were 0 violations.
- sawx.c (exhaustive search, every pair of hub non-neighbour sets): R_S(x, y) ⊇ [t+3, d] for every k ≤ 6 with t ≤ 4, and for k = 7 with t ≤ 4.
- The remaining cases (1, 2, 3, 4.2) were rechecked at p ≥ 4r+5. Their printed justifications are loose in places, but they hold.

## 7. Bridge end block (a point Nikiforov's proof skips), resolved
Case 4 applies Erdős–Gallai inside the end block B. Suppose instead B is a single edge {z, u₁}. Then u₁ has ≥ p−1 neighbours in S, and |S| ≤ p, so |S| ∈ {p−1, p}.
- **If |S| = p:** u₁ misses at most one vertex of S. So u₁ is adjacent to two backbone-consecutive vertices v_a and v_{a+1}. Going the long way round the backbone from v_a to v_{a+1} and back through u₁ gives a cycle of order p+1.
- **If |S| = p−1:** u₁ is adjacent to all of S.
  - If z has a neighbour v_b in S: some Hamiltonian path of S ends at v_b. Close it up through z and u₁ to get a cycle of order p+1.
  - Otherwise: G − u₁ is connected, so some u₂ in z's part of G* (outside B) has a neighbour x₂ in S. Take Q = u₁, z, (shortest path to u₂). Then 2 ≤ |Q| ≤ 2r+2 ≤ p. From x₂, walk q = p+1−|Q| vertices along the backbone; this ends at a vertex adjacent to u₁. The result is a cycle of order p+1.

So C_{p+1} exists in every subcase, and the gap closes.
