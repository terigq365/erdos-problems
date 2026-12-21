# Erdős 813: lower half (paper proof, unrefereed)

## 2026-12-21 — Erdős 813 (Erdős–Hajnal bounds) feasibility
Target Erdos813.erdos_813.variants.erdos_hajnal: n^{1/3} ≪ h(n) ≪ n^{1/2}, where h(n) = least clique number of an
n-vertex graph in which every 7 vertices contain a triangle. The original proof [Er91] was not found online.

**Lower half: PROVED (own short argument, paper proof):**
- Every independent set has ≤ 6 vertices: 7 independent vertices contain no triangle.
- Let A be a maximum independent set and B any independent set disjoint from A. A ∪ B induces a bipartite graph,
  so it has no triangle, so |A| + |B| ≤ 6. Either |A| ≥ 4 (so |B| ≤ 2) or |B| ≤ |A| ≤ 3. Hence α(G − A) ≤ 3.
- With w = ω(G): |G − A| < R(w+1, 4) ≤ C(w+3, 3) (Erdős–Szekeres). So n ≤ 6 + C(w+3, 3), i.e. w ≥ c·n^{1/3}.

**Upper half: NOT feasible now.** It needs, for every n, a graph with clique number O(√n) and no triangle-free 7-set.
Equivalently, its complement H has α(H) = O(√n) and every 7 vertices contain 3 independent ones.
- Checked and FAILED: disjoint unions or blow-ups of small graphs (clique number linear in n), rook's graph and its
  complement, line graphs (triangle-free 7-sets exist).
- Triangle-free H forces α(H) ≳ √(n log n), which is just too big.
- So it needs a Ramsey-type construction (probabilistic or algebraic), far too heavy for Lean here.
Verdict: the target as stated (both halves together) is out of reach for now.

