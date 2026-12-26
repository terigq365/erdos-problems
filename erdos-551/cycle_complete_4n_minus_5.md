# Erdős 551: R(C_m, K_n) = (m−1)(n−1)+1 for m ≥ 4n−5 (n ≥ 8), so for K₈ every m ≥ 20

Vemir Michael Ambartsoumean (@terigq365), working with Claude (Anthropic). 2026-12-24.
Status: **[paper proof, unrefereed]**. Every path-order construction is also checked against exact computation, and
every case inequality is checked by an exhaustive parameter script (section 7). This does **not** solve Erdős 551.

**Update 2026-12-26 (prior work found).** erdosproblems.com/551 now links an OpenAI preprint, *Cycle–clique Ramsey numbers* (September 25, 2026; github.com/openai/math, `preprints/`), which claims the full conjecture: R(C_m, K_n) = (m−1)(n−1)+1 for all m ≥ n ≥ 3 except (3, 3). It is computer-assisted (3,099 finite instances) and, as far as we know, unrefereed. If it is correct, it contains everything below. Our work stays here as an independent, differently-built partial check (Nikiforov's method with exact constants) for n ≥ 8, m ≥ 4n−5; we have not checked their proof.

## Result
**Theorem.** For n ≥ 8 and m ≥ 4n − 5, R(C_m, K_n) = (m−1)(n−1)+1.

- **What this improves.** Nikiforov (CPC 14, 2005; arXiv:math/0404501) proved m ≥ 4n+2. We found no explicit improvement of that bound: Keevash–Long–Skokan (arXiv:1807.06376) is ineffective, and Madarasi (arXiv:2003.12691) is the multicolour form with the same 4κ+2.
- **For K₈.** R(C_m, K_8) = 7m − 6 for every m ≥ 20 (section 5; m = 20 … 26 also use computer-verified finite lemmas).
- **What was known before for K₈:** m = 8 (Jaradat–Alzaleq 2007), m = 9 (Bataineh–Jaradat–Al-Zaleq 2011), 10 ≤ m ≤ 15 (Baniabedalruhman, JJMS 2023) and m ≥ 34 (Nikiforov, with the repair in `nikiforov_case41_repair.md`).
- **Still open for K₈: 16 ≤ m ≤ 19.**

The proof is Nikiforov's, run with exact constants. It uses two inputs of ours:
- a sharper description of the path orders inside a saw (section 3), which removes the slack in Cases 3 and 4;
- the repair of Case 4.1 and of the bridge end block (`nikiforov_case41_repair.md`).

It also uses a third new input: a short new proof of a slightly stronger Lemma le1.3, giving cycles of all orders from 4r−1 rather than from 4r (section 2a). The only remaining obstruction is that lemma, which needs p+1 ≥ 4r−1, i.e. m ≥ 4n−5.

## 1. Setting (shifted notation, as in Nikiforov)
- r = n−1 and p = m−1, so the claim is r(K_{r+1}, C_{p+1}) = pr+1 for p ≥ 4r−2 and r ≥ 7.
- We argue by induction on r. The base case is r ≤ 6, where the formula is known for all m ≥ n. For n = 7 this is Chen–Cheng–Zhang, Eur. J. Combin. 29 (2008) 1337–1352; n ≤ 6 is classical.
- The induction step uses the statement for r−1 with the same p, and p ≥ 4r−2 ≥ 4(r−1)−2, so the step goes through.

Let G be C_{p+1}-free with |G| = pr+1 and α(G) ≤ r. As in Nikiforov:
- δ(G) ≥ p (induction) and G is 2-connected (Lemma le3, induction).
- **Saw.** G has a saw S = (v_1, …, v_{2k+1}) of degree d ≥ p − r (Lemma le1). Its hubs are g = v_{2k} and h = v_{2k+1}.
- **Size of the saw.** Lemma le1.3′ (section 2a) gives cycles of every order in [4r−1, 2k+1]. So if 2k+1 ≥ p+1 ≥ 4r−1, then C_{p+1} ⊆ G, a contradiction. Hence 2k+1 ≤ p. **This is the only place p ≥ 4r−2 is needed.**
- **The parameter t.** Put t = 2k − d. Each hub misses at most t of the other 2k vertices of S. Moreover t ≤ r−1 and k − t ≥ (p+1)/2 − r ≥ r − 1/2.

For r = 7 and p ≥ 26 this means k ≥ t+7 (k ≥ t+6.5).

R_S(x, y) denotes the set of orders of x–y paths inside S.

## 2. Tools from Nikiforov (unchanged)
- **pr1(i).** A backbone segment of order q that avoids the edge v_1v_{2k+1} has reductions of every order in [⌈q/2⌉+1, q].
- **Lemma super.** If d ≥ 2(2k+1)/3, then [2, 2k+1] ⊆ R_S(g, h). This holds here because d ≥ p−r ≥ 2p/3 ≥ 2(2k+1)/3.
- **Lemma lux.** For consecutive x, y: [t+6, 2k+1] ⊆ R_S(x, y).
- **Chopping.** Reductions of a path of order l in a graph with α ≤ a hit every 2a-interval in [l].
- **Collating.** Suppose [a, b] ⊆ R₁ with b − a ≥ K − 1, and R₂ hits every K-interval in [L₁, L₂] with L₂ ∈ R₂. Then there are cycles of every order in [a + L₁ + K, b + L₂].
- **Erdős–Gallai path bounds** (Theorem thErGa, Lemma ErGa1).
- **Sharpened flat** (`nikiforov_case41_repair.md` §3). For x ≠ y there is l' ∈ [d+1, 2k+1] with [⌈l'/2⌉+6, l'] ⊆ R_S(x, y). Only the general-n statement uses this; for r = 7 it is not needed.

## 2a. Lemma le1.3′ (new, replaces Nikiforov's le1.3)
**Lemma.** Let S be a saw of order L with α(S) ≤ r. Then S contains a cycle of every order s with max(3, 4r−1) ≤ s ≤ L. No condition on k is needed.

*Proof.* Write v_1, …, v_L for the backbone. For each x:
- let D_x be the least order of a v_1–v_x path inside G[v_1, …, v_x];
- let T_x = L − x + 1.

A shortest path is induced, and every other vertex on it forms an independent set. So D_x ≤ 2r, and D_x ≥ 2 for x ≥ 2.

Take a shortest v_1–v_x path and continue with a reduction of the backbone segment v_x … v_L, of order q ∈ [⌈T_x/2⌉+1, T_x] by pr1(i). Then close with the edge v_Lv_1. This gives cycles of every order in [ℓ_x, u_x] = [D_x + ⌈T_x/2⌉, D_x + T_x − 1].

Fix s ≥ 4r−1 with s ≤ L, and let x be the largest index with u_x ≥ s.
- **x exists and x < L.** We have u_1 = L ≥ s, and u_L = D_L ≤ 2r < s.
- **Upper bound on T.** By maximality, u_{x+1} ≤ s−1, i.e. D_{x+1} + T_x − 2 ≤ s−1, so T_x ≤ s+1−D_{x+1} ≤ s−1.
- **Contradiction if ℓ_x > s.** That would give s+1−2r ≤ s+1−D_x ≤ ⌈T_x/2⌉ ≤ ⌈(s−1)/2⌉. This is false for s ≥ 4r−1.

So ℓ_x ≤ s ≤ u_x, and C_s ⊆ S. ∎

This is one better than Nikiforov's [4r, 2k+1], and the proof is shorter.

## 2b. Lemma le1.3″: the order 4r−2 (new)
**Lemma.** Let r ≥ 3 and let S be a saw of order L ≥ 4r−2 with α(S) ≤ r. Then S contains a cycle of order s = 4r−2.

*Proof.* Use the notation of 2a, with x the largest index such that u_x ≥ s. Suppose s ∉ [ℓ_x, u_x], so ℓ_x ≥ s+1. As in 2a:
- ⌈T_x/2⌉ ≥ s+1−D_x ≥ 2r−1;
- T_x ≤ s+1−D_{x+1} ≤ 4r−3.

Hence ⌈T_x/2⌉ = 2r−1, and so:
- T_x = 4r−3 (T = 4r−4 would give ⌈T/2⌉ = 2r−2);
- D_x = 2r;
- D_{x+1} = 2, i.e. v_1 ~ v_{x+1}.

Let P = (p_1 = v_1, …, p_{2r} = v_x) be a shortest v_1–v_x path in G[v_1..v_x]. It is induced, so {p_2, p_4, …, p_{2r}} is independent of size r. Every vertex outside P therefore has a neighbour on P.

Take the tail vertex w = v_m with m = x+1+j and j = 3r−4. This is a tail vertex, since j ≤ T_x−2 = 4r−5. Let w ~ p_i, and write q for the order of a reduction (pr1(i)) of the backbone segment v_{x+1} … v_m. That segment has order j+1 = 3r−3, so q takes every value in [⌈(3r−3)/2⌉+1, 3r−3] ⊇ [2r−2, 3r−3]; the inclusion needs r ≥ 3.
- **If 1 ≤ i ≤ r:** take the cycle P[p_i … p_{2r}] → v_{x+1} → (reduced segment) → v_m → p_i. Its order is 2r−i+1+q, so take q = 2r−3+i ∈ [2r−2, 3r−3].
- **If r+1 ≤ i ≤ 2r:** take the cycle P[p_1 … p_i] → v_m → (reduced segment, downwards) → v_{x+1} → v_1. Its order is i+q, so take q = 4r−2−i ∈ [2r−2, 3r−3].

Both cycles have order 4r−2. In each, P lies in the prefix and the segment in the tail, so the cycle is simple. ∎

So for r ≥ 3, le1.3 holds from 4r−2.

**Lemma le1.3‴ (order 4r−3, r ≥ 7).** If r ≥ 7 and S is a saw of order L ≥ 4r−3 with α(S) ≤ r, then C_{4r−3} ⊆ S.

*Proof.* Let s = 4r−3. If the construction of 2a fails at s, then:
- ⌈T_x/2⌉ ≥ s+1−D_x ≥ 2r−2;
- T_x ≤ s+1−D_{x+1} ≤ 4r−4.

So ⌈T_x/2⌉ = 2r−2 and D_x = 2r. This leaves two cases:
- **T_x = 4r−4.** Then v_1 ~ v_{x+1}.
- **T_x = 4r−5.** Then D_{x+1} ≤ 3, and there is a route v_{x+1} → v_1 of order 2 or 3 inside G[v_1..v_{x+1}]. A route of order 3 is v_{x+1}, w, v_1 with w ∉ P, or w = p_2 (P is induced, so p_2 is the only vertex of P adjacent to v_1).

Take P, the tail vertex w' = v_m with m = x+1+j and j = 3r−4 (j ≤ T_x−2), and its P-neighbour p_i. The segment v_{x+1}..v_m has order 3r−3, so its reductions have every order q ∈ [⌈(3r−3)/2⌉+1, 3r−3] ⊇ [2r−4, 3r−3]; this needs r ≥ 7.
- **C (i ≤ r+1):** the cycle P[p_i..p_{2r}] + segment has order 2r−i+1+q, so take q = 2r−4+i.
- **i ≥ r+2, with the edge v_{x+1}v_1:** P[p_1..p_i] + reversed segment + v_1 has order i+q, so take q = 4r−3−i.
- **i ≥ r+2, with the route through w ∉ P:** P[p_1..p_i] + reversed segment + w + v_1 has order i+q+1, so take q = 4r−4−i.
- **i ≥ r+2, with w = p_2:** P[p_2..p_i] + reversed segment + p_2 has order i−1+q, so take q = 4r−2−i.

In every case q lies in [2r−4, 3r−3]. So C_{4r−3} exists. ∎

For r = 7 this needs p+1 ≥ 25.

**Lemma le1.3⁗ (order 4r−4, r ≥ 6).** If r ≥ 6 and S is a saw of order L ≥ 4r−4 with α(S) ≤ r, then C_{4r−4} ⊆ S.

*Proof.* Let s = 4r−4. Suppose the construction of 2a fails at s. Then:
- D_x + ⌈T_x/2⌉ ≥ 4r−3;
- T_x ≤ 4r−3−D_{x+1} ≤ 4r−5.

Since D_x ≤ 2r, this leaves two cases.

- **(a)** T_x = 4r−5, D_x ∈ {2r−1, 2r} and v_1 ~ v_{x+1}.
- **(b)** T_x ∈ {4r−7, 4r−6}, D_x = 2r, and there is a route v_{x+1} → v_1 inside G[v_1..v_{x+1}]. Its order is at most 4 (T = 4r−7) or at most 3 (T = 4r−6).

Let P = (p_1 = v_1, …, p_D = v_x) be a shortest path, D = D_x. Every vertex outside P has a neighbour among the odd positions of P, because {p_1, p_3, …} is independent of size r.
- If D = 2r, the shifted sets {p_1, p_3, …, p_{2a−1}} ∪ {p_{2a+2}, …, p_{2r}} are independent of size r.
- Hence every outside vertex has neighbours p_o and p_e with o odd, e even and e > o.

For a tail vertex v_m (m = x+1+j) with a P-neighbour p_i, the cycles available are:
- **A:** P[p_1..p_i] + v_m … v_L + v_1;
- **C:** P[p_i..p_D] + v_{x+1} … v_m;
- **B_c:** P[p_i ↔ p_c] + v_m … v_{x+1} + p_c, for every P-neighbour p_c of v_{x+1};
- **B-route variants** that close through the short route. A route vertex w off P adjacent to v_1 and to p_c forces c ≤ 3, since otherwise v_1 w p_c … p_D would be shorter than P.

Each segment is reduced by pr1(i). The finite check (`code/le13_4r4.py`) runs over:
- every case;
- every choice of P-neighbours of v_{x+1} consistent with the shifted-set rule;
- every route type.

In each case it exhibits a tail vertex j for which the positions avoiding C_{4r−4} contain no pair (odd o, even e > o) (in case (a): no position at all). That tail vertex cannot exist, a contradiction. ∎

For r = 7 the main proof therefore needs only p+1 ≥ 24.

**Lemma le1.3⁽⁵⁾ (order 4r−5 = 23, r = 7).** If S is a saw of order L ≥ 23 with α(S) ≤ 7, then C₂₃ ⊆ S.

*Proof (finite case check, `code/le13_gen.py`).* This is the method of le1.3⁗, made general so that no case is
chosen by hand. Let s = 23 and suppose the construction of 2a fails at s, with x, P, D = D_x, T = T_x and
D' = D_{x+1} as there. Then D + ⌈T/2⌉ ≥ s+1 and T ≤ s+1−D'. Let R be a shortest v_{x+1}–v_1 route in
G[v_1..v_{x+1}] (order D'), and write it as v_{x+1}, w_1, …, w_a, p_c, …, v_1, where w_1..w_a are off P and p_c is
its first vertex on P. Then:
- **Minimality of P** gives c ≤ D'−a−1, and every P-neighbour p_e of a route vertex w_b has e ≤ D'−b+1.
  (A shortest v_1–w_b path has order ≤ D'−b; follow it to its first vertex in P[p_e..p_D] or to w_b, then go along P to p_D.
  The result is a v_1–v_x path in G[v_1..v_x], so its order is at least D.)
- **Independence.** Every vertex outside P (tail vertices, v_{x+1}, route vertices) has a neighbour in every independent
  r-subset of P. For D = 2r these are the shifted sets of le1.3⁗ (neighbours p_o, p_e with o odd < e even); for
  D = 2r−1, the odd positions. D ≤ 2r−2 is impossible here, since it would need T ≥ 4r−5 > s+1−D'.
- **Cycles.** For a tail vertex v_m (m = x+1+j) adjacent to p_i, besides A and C we use B-cycles through every
  *link* (c, b): P[p_i ↔ p_c] + reduced v_m..v_{x+1} + w_1..w_b + p_c, of order |i−c|+1+b+q. The links are (c, 0) for
  each P-neighbour of v_{x+1}, (c, a) for the route, and (e, b) for each P-neighbour p_e of each w_b.

The script lets the adversary choose D, T, D', the route shape (a, c), the neighbours of v_{x+1} and the
neighbours of every route vertex, subject only to the rules above. In every configuration it finds a tail vertex
whose admissible P-neighbourhoods all create C₂₃, a contradiction. The same script also re-derives
s = 24, 25, 26, 27 for r = 7. It fails first at s = 22, in the configuration D = 2r−2, T = 4r−7, v_1 ~ v_{x+1}, where
P no longer forces any neighbours. ∎

**Parity-exact reductions.** The saw has odd order L = 2k+1 and its chords are v_{2s−1}v_{2s+1}. So in a backbone
segment v_a … v_b (a < b, order l = b−a+1) any set of interior *even* vertices can be skipped, each by the chord
around it, and interior even vertices are never consecutive. Hence the segment has reductions of every order in
[l − E, l], where E is the number of even indices strictly between a and b. This contains pr1(i)'s range
[⌈l/2⌉+1, l] and is one larger when a and b are both odd. In the 2a construction x = L−T+1 has the parity of T,
so for odd T the cycle P + reduced v_x … v_L reaches order D + (T+1)/2 − 1, one less than in 2a.

**Lemma le1.3⁽⁶⁾ (order 4r−6 = 22, r = 7).** If S is a saw of order L ≥ 22 with α(S) ≤ 7, then C₂₂ ⊆ S.

*Proof (finite case check, `code/le13_par.py`).* This is the check of le1.3⁽⁵⁾ with every segment reduced exactly as
above (the parities of x, m and L are fixed by T and j), and with the failure condition of 2a recomputed from the
exact reductions. Every configuration is ruled out for s = 22, …, 27 when r = 7. In particular the configuration left
open above (D = 12, T = 21) is not a failure at all: T is odd, so P + reduced v_x … v_L already has order
12 + 11 − 1 = 22. ∎

The script first fails at s = 21 (8 configurations). As a consistency check, for r = 3, 4, 5 it never claims the
order 2r, which the complete search below shows can really be missing.

**Lemma le1.3⁽⁷⁾ (order 4r−7 = 21, r = 7).** If S is a saw of order L ≥ 21 with α(S) ≤ 7, then C₂₁ ⊆ S.

*Proof (finite case check, `code/le13_csp.py`).* Run le13_par.py at s = 21; it leaves 8 configurations. For each,
let U_m be the set of P-positions a tail vertex v_m may be adjacent to without closing C₂₁ on its own.
- **D ∈ {2r−1, 2r} (7 configurations).** Each tail vertex must pick a neighbour pattern inside U_m (an odd o < even e
  for D = 2r, an odd o for D = 2r−1). Two tail vertices v_m, v_{m'} (m < m′) adjacent to p_i, p_{i′} (i ≠ i′) close
  P[p_i ↔ p_{i′}] + reduced v_m … v_{m′}, of order |i−i′|+1+q. A complete backtracking search shows that no choice of
  patterns for all tail vertices avoids such a cycle of order 21 (at most 44 search nodes each).
- **D = 2r−2 (1 configuration: T = 20, v_1 ~ v_{x+1}).** Tail vertices j = 13 … 16 have U = ∅ and j = 12 has U = {6, 7}.
  If two of them were non-adjacent, they and an independent 6-subset of P avoiding U (e.g. p_1, p_3, p_5, p_8, p_10, p_12)
  would form an independent set of size 8 > α. So they span a K₅. With those edges the tail has a v_x–v_L path of order
  10, and P plus that path plus v_Lv_1 is a C₂₁. The script derives the forced edges and the path orders by itself.

The script also confirms s = 22 … 27 and first fails at s = 20 (118 configurations). For r = 3, 4, 5, 6 it never claims
the order 2r.

**Lemma le1.3⁽⁸⁾ (order 4r−8 = 20, r = 7).** If S is a saw of order L ≥ 20 with α(S) ≤ 7, then C₂₀ ⊆ S.

*Proof (finite case check, `code/le13_csp2.py`, three stages).*
- **Stage 1: more two-tail-vertex cycles.** Besides P[p_i ↔ p_{i′}] + reduced v_m … v_{m′}, the search for D ∈ {2r−1, 2r}
  also uses, for each link (c, b) of v_{x+1} (v_{x+1} reaches p_c through b vertices off P, or the backbone edge v_{x+1}v_x):
  - p_c ~ v_{x+1} … v_m, p_i –P– p_1, v_L … v_{m′}, p_{i′} –P– p_c, of order i + |i′−c|+1 + b + q(x+1, m) + q(m′, L), when i < min(i′, c);
  - p_c ~ v_{x+1} … v_m, p_i –P– p_{i′}, v_{m′} … v_L, p_1 –P– p_c, of order |i−i′|+1 + c + b + q(x+1, m) + q(m′, L), when c < min(i, i′).

  The P-pieces are disjoint by the index conditions, the tail pieces by m < m′, and every tail piece is reduced exactly
  (parity-exact reductions). Together with stage 2 of le1.3⁽⁷⁾ (D = 2r−2), this leaves 4 configurations, all with D = 12.
- **Stage 2: complete search on the sub-structure (`code/subsearch.c`).** For each of the 4, take the vertex set P ∪ tail
  ∪ (route vertex). It must contain the known edges: P, the tail backbone, the saw chords, v_xv_{x+1}, v_Lv_1 and the
  links. The only forbidden pairs are the extra P–P edges (P is a shortest path, hence induced); route vertices may see
  any P-vertex. A complete backtracking search (as in `sawsearch.c`) asks whether some graph containing these edges,
  avoiding those pairs, has α ≤ 7 and no C₂₀. In 3 configurations there is none (≤ 66 search nodes each). In the
  fourth (T = 19, x odd, v_{x+1} ~ p_1) the known edges already contain C₂₀:
  p_1 v_{x+1} v_x v_{x+2} v_{x+3} … v_L p_1, using the chord v_xv_{x+2}. The induced subgraph of G on these vertices
  is such a graph, so every configuration is impossible. ∎

The script confirms s = 21 … 27 again. Two sensitivity checks: with α ≤ 9 instead of 7, `subsearch` finds an adversary
graph for the first configuration; and for r = 3, 4, 5 the full script never claims the order 2r.

**Lemma le1.3⁽⁹⁾ (orders 19 and 18, r = 7).** If S is a saw of order L ≥ s with α(S) ≤ 7 and s ∈ {18, 19}, then C_s ⊆ S.

*Proof.* Same three stages. Stage 2 now models a route of b ≥ 1 vertices as a chain v_{x+1} – w₁ – … – w_b – p_c. It
imposes no restriction on the route vertices' other P-neighbours, which only gives the adversary more room. At s = 19
the configuration (D, T) = (12, 16) with a 2-vertex route is impossible (93 nodes; also with α ≤ 8 or 9, so this one
is not tight in α). Every other configuration is handled by stages 1 and 2, or already contains C_s. `python3
le13_csp2.py 7` prints forced for s = 27 … 18. For r = 3, 4, 5 it still never claims 2r (r = 5: forced for s ≥ 12,
open at 11). ∎

**Exhaustive search (`code/sawsearch.c`).** This is a complete backtracking search over all saws with α ≤ r and order L ≤ 31. For r = 3, 4, 5, the only cycle order that can be missing among s ≥ 2r (whenever L ≥ 2s−1) is s = 2r. This supports the guess that the true threshold is 2r+1.

## 2c. Sharpened Collating Lemma (new)
**Lemma.** Suppose:
- [a, b] ⊆ R₁ with b − a ≥ K − 1;
- R₂ meets every K-window inside [L₁, L₂];
- L₂ ∈ R₂.

Then G has cycles of every order in [a + L₁ + K − 1, b + L₂]. Nikiforov states the lower end as a + L₁ + K; his proof tacitly takes L₁ ∈ R₂.

*Proof.* Let s₁ < … < s_t = L₂ be the elements of R₂ ∩ [L₁, L₂].
- The window [L₁, L₁+K−1] gives s₁ ≤ L₁+K−1.
- Consecutive gaps are at most K ≤ b−a+1.
- So the intervals [s_i + a, s_i + b] chain together. ∎

In every application in the proof, L₂ is the order of the long path itself, so L₂ ∈ R₂ holds.

The r = 7 checks use this lower end everywhere: Cases 1, 2, 3, 4.1 and 4.2. The general-r check keeps Nikiforov's a + L₁ + K.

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

**Residual lemma.** This is needed only for r = 7, and only for (k, t) = (13, 6) and (12, 5), where 2k+1 = p and d = p − r.

**Setup.** Write P_0 = t + 12, so P_0 = 18 for (13, 6) and P_0 = 17 for (12, 5). Suppose a P-pair has U < P_0. The bounds on C1–C3 then force:
- Δ = k − 2 and ρ_i + ρ_j = t, so every h-miss lies in the two runs;
- x = v_{5+ρ}, y = v_{k+3+ρ}, where ρ = ρ_i.

Let λ be the g-miss run just below y and μ the g-miss run just above x, and let e be the lowest g-neighbour index.

**D:** left ray, then h, then v_{i+ρ+1}, then up to the highest g-neighbour v_{j−1−λ} below y, then g, then the ray from v_{2k−1} down to y.
- Its interval is [≤ t+8, 2k+1−λ−ρ], since there are no h-misses on the left.
- It reaches P_0 unless λ + ρ ≥ 10 for (13, 6), or λ + ρ ≥ 9 for (12, 5). So in the failing case λ ≥ 4.

**D':** the mirror path y → (right ray) → h → v_{j−ρ_j−1} → down to the lowest g-neighbour v_{i+1+μ} → g → v_e → up to x.
- Its interval is [≤ t+8, 2k+2−ρ_j−(i+1+μ)+i−e]. This bound is conservative.
- g has at most t misses, and the λ, μ and bottom runs are disjoint. So μ + e − 1 ≤ t − λ ≤ 2 (or 1), and D' reaches P_0.

**Conclusion.** R_S(x, y) ⊇ [t+5, t+12]. For larger k this is automatic.

`code/resexact.c` confirms these bounds exhaustively, over all h- and g-miss sets (section 5).

## 4. The cases (r = 7, p ≥ 23; general r in section 6)
Notation:
- r₁ = α(B) ≤ ⌊(r+1)/2⌋ for the chosen end block B, and r₁ + r₂ ≤ r+1.
- l₁ is the order of the shortest z–u₂ path P₂. It satisfies l₁ ≤ 2r₂+1 (Nikiforov) and also **l₁ ≤ 2(r−r₁)+2** (new). For the new bound, write P₂ = (z, w₂, …, w_{l₁}):
  - w₃, …, w_{l₁} is an induced path in G*−B;
  - none of those vertices is adjacent to z (P₂ is shortest) or to B−z (B is an end block with cut vertex z);
  - so a maximum independent set of B, together with ⌈(l₁−2)/2⌉ alternate vertices of that path, is independent in G*;
  - since α(G*) ≤ r, this gives r₁ + ⌈(l₁−2)/2⌉ ≤ r.
- l ≥ ⌊p/2⌋+1 is the long path in B.

| Case | Ingredients | Conditions to check |
|---|---|---|
| 1 | super [2, 2k+1]; chopping in G*, K = 2r | 2k−1 ≥ 2r−1; 2r+3 ≤ p+1 ≤ 2k+1+l |
| 2 | lux [t+6, 2k+1]; chopping in B, K = 2r₁ | d−5 ≥ 2r₁−1; t+7+2r₁ ≤ p+1 |
| 3 | Lemma Z; chopping, K = 2r₁ with r₁ ≤ ⌊r/2⌋, l > p/2 | b−a ≥ 2r₁−1; a+1+2r₁ ≤ p+1 ≤ b+l |
| 4.1 | Lemma Z; chopped Q on [l₁, l+l₁−1] | b−a ≥ 2r₁−1; a+l₁+2r₁ ≤ p+1 ≤ b+l+l₁−1 |
| 4.2 | Lemma Z; chopping in B, path l ≥ p | b−a ≥ 2r₁−1; a+1+2r₁ ≤ p+1 ≤ b+p |
| 4, bridge end block | `nikiforov_case41_repair.md` §7 | 2r+2 ≤ p |

**Lemma E (the tight cases l₁ ∈ {2(r−r₁)+1, 2(r−r₁)+2} of Case 4.1).** Among all admissible triples (u₂, x₁, x₂) of
Case 4.1, choose one with l₁ minimal; l₁ depends only on u₂. Only the cases where this minimum is 2(r−r₁)+1 or 2(r−r₁)+2
need an argument. Then:
- J = I_B ∪ {w₃, w₅, …} (I_B a maximum independent set of B; the alternate vertices of w₃ … w_{l₁}, ending at w_{l₁−1}
  for even l₁ and at w_{l₁} = u₂ for odd l₁) is independent of size r₁ + ⌈(l₁−2)/2⌉ = r, by the argument for the l₁
  bound. So every vertex outside J has a neighbour in J.
- A saw vertex v ≠ x₁ adjacent to an interior vertex w_i (i < l₁) would give the admissible triple (w_i, x₁′, v) with a
  shorter path (x₁′ = x₁, or another S-neighbour of u₁ if v = x₁ and u₁ has one). So every saw vertex except possibly x₁
  has a neighbour in I_B ⊆ B, or (odd l₁ only) is adjacent to u₂.
- **(α) |N_S(u₁)| ≤ p/2.** u₁ ∈ B−z has no neighbours in G*−B, so d_B(u₁) ≥ p − p/2. With (mind), every vertex of B
  except z has degree ≥ p/2 in B, and Lemma ErGa1 (one exceptional vertex) joins any two vertices of B by a path of
  order ≥ ⌊p/2⌋+1. Two saw vertices x ≠ y with distinct B-neighbours b_x ≠ b_y exist; otherwise every saw vertex would
  be adjacent to u₁ only, and |N_S(u₁)| = 2k+1 > p/2. The cycle x –S– y – b_y –B– b_x – x, with the B-path chopped
  (α(B) = r₁), gives the Case 3 condition b−a ≥ 2r₁−1, a+2r₁ ≤ p+1 ≤ b+⌊p/2⌋+1, now with r₁ ≤ ⌊(r+1)/2⌋.
  If no such pair x, y exists, then every saw vertex with a B-neighbour has the same single B-neighbour b, and
  |N_S(b)| ≤ |N_S(u₁)| ≤ ⌊p/2⌋ (u₁ has maximum S-degree in B−z). For even l₁ this is impossible as before. For odd l₁
  the remaining saw vertices are adjacent to u₂, so S − x₁ ⊆ N_S(b) ∪ N_S(u₂) and |N_S(u₂)| ≥ 2k − ⌊p/2⌋: branch (β2).
- **(β1) |N_S(u₁)| ≥ ⌊p/2⌋+1.** Keep u₂ and x₂, and choose x₁ ∈ N_S(u₁) outside {x₂} ∪ Bad(x₂), where Bad(x) is the
  set of saw vertices y for which (x, y) lacks some order in [a⁻, a−1]. If every Bad set has at most B vertices and
  ⌊p/2⌋+1 ≥ B+2, such x₁ exists and the pair interval extends down to a⁻.
- **(β2) |N_S(u₂)| ≥ 2k − ⌊p/2⌋.** Keep u₂ and x₁, and choose x₂ ∈ N_S(u₂) outside {x₁} ∪ Bad(x₁); this needs
  2k − ⌊p/2⌋ ≥ B+2.

In every branch u₂ is kept, so l₁ stays minimal. `cases.py` (function `lemmaE`) checks all branches' inequalities, with
B (BADMAX) taken from `code/ordfail.c` over both pair types:

| p | (k, t) | a⁻ | B |
|---|---|---|---|
| 20 | (9, 5) | 6 | 3 |
| 19 | (8, 3), (9, 3) | 5 | 2 |
| 19 | (8, 4), (9, 4) | 5 | 3 |
| 19 | (9, 5) | 5 | 4 |
| 19 | (9, 6) | 5 | 5 |

For (9, 5) at p = 20, with a⁻ = 6: `code/ordfail.c` lists all 56 (h-miss set, g-miss set, pair) configurations lacking order 6, and no vertex has
more than 3 such bad partners. (`code/alphasearch.c` shows the order-6 path cannot instead be forced from α(S) ≤ 7
alone: in every one of the 56 configurations two extra edges inside S already destroy all independent 8-sets.)

**Collating, set form.** `cases.py` now checks Cases 3, 4.1 and 4.2 in an exact set form of the sharpened Collating
Lemma. Let R be the set of S-path orders of the pair, and let the G-side order set R₂ meet every K-window in [L₁, L₂] and
contain L₂. Then C_{p+1} exists unless the adversary can choose R₂ disjoint from T = {p+1−s : s ∈ R}. It cannot if
L₂ ∈ T, or if some K-window inside [L₁, L₂] lies in T. The check runs over every L₂ ≥ its minimum. When R ⊇ [a, b]
with the interval inequalities, this condition holds, so the set form is never weaker. It allows exceptional pairs
whose order sets are not intervals.

**Lemma F2 (saws with both hubs of S-degree p − r and 2k+1 ≥ p−2).** Take S as in le1's proof. Suppose
d_S(g) = d_S(h) = p − r, R_S(g, h) ∋ p−2, p−3, and every pair (v, h) with v ∈ S − {g, h} has R_S(v, h) ⊇ [a_H, b_H].
Suppose also (r−1)(p − b_H − 1) < pr − 2k − 2r. Then C_{p+1} ⊆ G. For r = 7 this is (k, t) = (8, 5) at p = 18 when both
hubs miss exactly 5 (b_H = 13: 6·4 = 24 < 96).

*Proof.* As in Lemma F, I_g and I_h are maximum independent sets of size r. Let G₀ = G − S − I_g − I_h; it has
α(G₀) ≤ r−1 and |G₀| ≥ pr − 2k − 2r. Each u ∈ G₀ has neighbours in both I_g and I_h.
- If some x ∈ N_{I_g}(u) and y ∈ N_{I_h}(u) differ, then g x u y h plus an S-path h → g of order p−2 is a C_{p+1}.
  For adjacent u, u′ ∈ G₀, g x u u′ y h with an S-path of order p−3 works the same way.
- Otherwise every u has a single neighbour c_u in I_g ∪ I_h, and c is constant on each component Q of G₀. Two
  non-adjacent vertices of Q with I_h − c would be r+1 independent vertices, so each Q is a clique.
- If |Q| ≥ p, then Q ∪ {c} ⊇ K_{p+1}. Otherwise each u ∈ Q has a neighbour v in S, since d(u) ≥ p and its other
  neighbours lie in Q ∪ {c}. Also v ∉ {g, h}.
- The cycle h c (j vertices of Q, ending at u) v (S-path v → h of order s) has order 1 + j + s. With s ∈ [a_H, b_H] and
  j = p − s ≤ |Q|, it is a C_{p+1} as soon as |Q| ≥ p − b_H.
- So every component has at most p − b_H − 1 vertices. There are at most r−1 components (α(G₀) ≤ r−1), which
  contradicts the size of G₀. ∎

Lemma F also extends verbatim to saws in which both hubs miss exactly t with 2k − t = p − r: then |I_g| = |I_h| = r.
At p = 18 this covers (6, 1) when both hubs miss one vertex (M ≥ 17 = p−1, offsets [3, 14], union–find connected).

**Lemma F (saws with t = 0 and p − 2k = r).** Take S as built in the proof of Lemma le1 (the end of a longest chorded
path P). If t = 0 and p − 2k = r, then C_{p+1} ⊆ G. For r = 7 this is the saw (k, t) = (6, 0) at p = 19.

*Proof.* In the proof of le1, no vertex of P before S is adjacent to g or h, and N(h) − P is independent: an edge ab
inside it would extend P by h, a, b with the chord hb. The same holds for g, since swapping v_{2k} and v_{2k+1} gives
another longest chorded path ending at g. So I_h = N(h) − S and I_g = N(g) − S are independent. Since t = 0, the hubs see
all 2k other saw vertices, so |I_h|, |I_g| ≥ p − 2k = r; hence both have size exactly r and are maximum independent sets.
Every vertex outside I_h ∪ {h} has a neighbour in I_h, and the same holds for g.
- G₀ = G − S − I_g − I_h has at least pr+1 − (2k+1) − 2r = p(r−1) − r vertices and α(G₀) ≤ r−1 (add h). By
  Gallai–Milgram it has a path u₁ … u_M with M ≥ ⌈(p(r−1) − r)/(r−1)⌉ = p−1 (18 for p = 19).
- If i < j, j − i ∈ [p−2k−3, p−4] = [4, 15], x ∈ N(u_i) ∩ I_g, y ∈ N(u_j) ∩ I_h and x ≠ y, then x u_i … u_j y has order
  q = j−i+3 ∈ [p−2k, p−1]. With an S-path h → g of order p+1−q ∈ [2, 2k+1] (Lemma super; 3d = 36 ≥ 26) it closes
  C_{p+1}. The same holds with the roles of u_i and u_j swapped.
- Otherwise, for every such pair, N_{I_g}(u_i) = N_{I_h}(u_j) and N_{I_h}(u_i) = N_{I_g}(u_j), all equal to a single
  vertex. On u₁ … u₁₈ these equalities link all 36 sets (checked by union–find), so every u_i has the same unique
  neighbour c in I_g ∪ I_h. Two non-adjacent u's with I_h − c would be r+1 independent vertices, so u₁ … u_{p−1} and c
  span a clique K of order p.
- No vertex outside K has two neighbours in K, since a Hamiltonian path of K between them closes C_{p+1}. So every
  independent set J of G − K (|J| ≤ r < p) misses a whole vertex of K, and α(G − K) ≤ r−1. Then |G − K| = p(r−1)+1 and
  the induction hypothesis (for r = 7: R(C₂₀, K₇) = 115, Chen–Cheng–Zhang) gives C_{p+1} ⊆ G − K. ∎

`cases.py` (function `lemmaF`) skips such saws after checking the numeric conditions (M ≥ p−1 and the offset window).
This needs S to be chosen as in le1's proof; nothing else in the argument re-chooses S.

The (mind) steps and the choice of u₁ are as in Nikiforov; they use |S| ≤ p. The tightest points are in Case 4.1, with r₁ + r₂ = 8 and l₁ = 2r₂+1:
- **p = 27** (t = 6, k = 13): P-pairs use [11, 18] and H-pairs use [9, 19]. The lower end is ≤ 11 + 17 = 28 = p+1.
- **p = 26** (t = 5, k = 12): P-pairs use [10, 17]. The lower end is ≤ 27 = p+1.
- **p = 19** (k = 6 … 9): this needs le1.3⁽⁸⁾, Lemma F for (6, 0), the exact path orders of section 5, item 10, and
  Lemma E at (8, 3), (8, 4), (9, 3), (9, 4), (9, 5) and (9, 6), including the odd case l₁ = 2(r−r₁)+1.
- **p = 20** (k = 7, t = 1; k = 8, t = 3; k = 9, t = 4, 5): this needs le1.3⁽⁷⁾, the exact path orders of section 5,
  item 9, and Lemma E at (9, 5) (r₁ + r₂ = 8, l₁ = 2r₂).
- **p = 21** (k = 8, t = 2; k = 9, t = 4; k = 10, t = 4, 5, 6): this needs le1.3⁽⁶⁾ and the exact path orders of
  section 5, item 8. The pair (10, 6) has k < t+5, so Lemma Z does not apply, but the exact search does not need it.
- **p = 22** (k = 9, t = 3 and k = 10, t = 5): this needs le1.3⁽⁵⁾ and the exact path orders of section 5,
  item 7: [6, 16] for P-pairs of (9, 3) and [7, 16] for P-pairs of (10, 5).
- **p = 23** (t = 6, k = 11; t = 4, k = 10): this needs:
  - the sharpened Collating Lemma (2c);
  - P-pair lower end t+3 = 9 at (11, 6);
  - [10, 17] at (11, 6) and [8, 15] at (10, 4) (section 5).
- **p = 24** (t = 5, k = 11): this needs [9, 16] for (k, t) = (11, 5) (section 5).
- **p = 25** (t = 6, k = 12): this needs the P-pair lower end t+4 = 10, the l₁ bound above, and [10, 17] for (k, t) = (12, 6), all from section 5.

## 5. Conclusion for K₈
All conditions hold for every p ≥ 19 (`code/cases.py`). So **R(C_m, K_8) = 7m−6 for m ≥ 20**.

The steps from m = 27 down to m = 20 use le1.3″, le1.3‴, le1.3⁗, le1.3⁽⁵⁾ … le1.3⁽⁸⁾, Lemmas E and F, the l₁ bound and the sharpened Collating Lemma, both proved above. It also uses three finite statements, each verified by exhaustive computer enumeration over **all** hub-miss sets:

1. **P-pair lower end t+4** (`code/lowend.c`). For every k ≤ 13, every t ≤ min(6, k−2), every h-miss set of size t (h is adjacent to v_1, v_{2k−1}, v_{2k}) and every P-pair: the C1–C3 constructions give [t+4, t+5]. Fewer misses only add paths, so sets of size exactly t suffice.
2. **Residual (12, 6): [10, 17]** (`code/resexact.c`). Of all 54,264 h-miss sets × pairs, 105 are residual for C1–C3. For each of these, all g-miss sets were enumerated (7,834,365 configurations), and two-hub paths through h and g in three disjoint-region layouts close the gap. There were 0 failures.
3. **Residual (12, 5): [9, 17] and (13, 6): [10, 18]**, by the same program, with 0 failures. This re-proves the section-3 residual lemma by computer.
4. **Order 9 at (11, 6)** (`code/ord9.c`, `code/ord9g.c`), needed for p = 23. An exact depth-first search ran over all 54,264 h-miss sets and all 6,267,492 P-pairs, using only backbone, chords and h-edges. A path of order 9 exists in every case except one: x = v_1, y = v_2 with h missing v_8 … v_13. For that case, all 38,760 g-miss sets were enumerated and each gives order 9.
5. **Residual (11, 6): [10, 17] and (10, 4): [8, 15]** (needed for p = 23). For (11, 6) there are 34,884 residual (h-miss set, pair) cases and 1,352,103,840 g-configurations, with 0 failures; this was run as 10 parallel slices with `resexact.c 11 6 10 17 10 w`. For (10, 4) there are 63 residual cases and 192,780 g-configurations, with 0 failures.
6. **Residual (11, 5): [9, 16]** (needed for p = 24). There are 83 residual (h-miss set, pair) cases and 1,286,832 g-configurations, with 0 failures.
7. **Exact path orders for p = 22** (`code/ordx.c`). This drops explicit constructions altogether: an exact
   depth-first search over the guaranteed graph (backbone, chords, h-edges, g-edges). For every h-miss set and every
   P-pair it searches with h-edges only; for each order not found it enumerates every g-miss set and searches again.
   - (9, 3): every P-pair has every order in [6, 16] (orders 6..15: 69,615 pairs, 737 residual, 412,720 g-configurations;
     order 16: 2,745 residual, 1,537,200 g-configurations; 0 failures).
   - (10, 5): every P-pair has every order in [7, 16] (order 7: 15 residual, 128,520 g-configurations; orders 8..16:
     2,206 residual, 18,901,008 g-configurations; 0 failures).
   - Sensitivity: the same program reports failures at order 5 for (9, 3) and order 6 for (10, 5), and an independent
     Python enumerator (all simple paths) confirms the order-5 failure it prints and finds no counterexample in random
     configurations inside the claimed ranges.

**Soundness checks.** Every order these programs report comes from an explicit path: rays and segments reduced by pr1(i), in disjoint backbone regions.
- `resexact.c v k t` compares the full construction set with brute-force path enumeration on random minimal saws, for k = 5, 6, 7. It found 0 unsound orders in 6,760 pairs.
- `check_lemma.c` checks the t+4 bound the same way (k = 6–9, 0 violations).

8. **Exact path orders for p = 21** (`code/ordx.c`, same method; every run has 0 failures):

   | (k, t) | P-pairs | H-pairs (h, v_j) |
   |---|---|---|
   | (8, 2) | [6, 14] | [5, 15] |
   | (9, 4) | [7, 15] | [6, 15] (order 16 fails) |
   | (10, 4) | [7, 16] | [6, 17] |
   | (10, 5) | [7, 16] | [7, 16] |
   | (10, 6) | [7, 16] | [7, 14] |

   The largest run is the H-pairs of (10, 6) on [8, 14]: 235,144 pairs and 689,244,192 g-configurations, split into
   10 slices by h-miss set (`HPAIR=1 ordx 10 6 8 14 10 w`); the slice pair counts add up to the unsplit count.
   (9, 3) H-pairs on [6, 15] were also rechecked this way.

9. **Exact path orders for p = 20** (`code/ordx.c`, 0 failures): orders [6, 13] for P- and H-pairs of (7, 1), (8, 3)
   and (9, 4); H-pairs of (9, 5) on [6, 13] (51,051 pairs, 39,351,312 g-configurations); P-pairs of (9, 5) on [7, 14].
   P-pairs of (9, 5) lack order 6 in 56 configurations and order 15 in 6; Lemma E handles the order-6 gap.

10. **Exact path orders for p = 19** (`code/ordx.c`, 0 failures in every range below):

    | (k, t) | P-pairs | H-pairs |
    |---|---|---|
    | (6, 0) | [3, 13] | [3, 13] |
    | (7, 0), (7, 1), (7, 2) | [3, 15], [4, 14], [5, 14] | [3, 15], [4, 14], [5, 13] |
    | (8, 0) … (8, 4) | [3, 17], [4, 16], [5, 16], [6, 14], [6, 14] | [3, 17], [4, 16], [5, 15], [6, 14], [6, 13] |
    | (9, 0) … (9, 4) | [3, 19], [4, 18], [5, 18], [6, 16], [6, 15] | [3, 19], [4, 18], [5, 17], [6, 15], [6, 15] |
    | (9, 6) | [7, 14] | [6, 13] |

    (9, 6) has d = 12 and 3d < 2(2k+1), so Lemma super does not apply. Instead `HGPAIR=1 ordx 9 6 o o` checks the pair
    (h, g) directly: every order 2 … 19, 0 failures. The (9, 6) H-pairs on [6, 13] ran as 5 slices
    (5 × 17,017 pairs, about 1.2·10⁸ g-configurations). The P-pairs on [7, 14] (765,765 pairs, 3,259,256 g-configurations)
    were also audited by `audit_ord.py` (150 random configurations, 0 counterexamples). Order 6 fails for P-pairs and
    order 5 for H-pairs; Lemma E covers those gaps.

11. **Exact path orders for p = 18** (`code/ordx.c`, 0 failures in every range; `TH`/`TG` set the two hubs' miss
    counts separately, `CONSEC=1` restricts to consecutive pairs along the backbone):
    - (6, 1): P [4, 12], H [4, 13]; (7, 3): P [4, 12], H [4, 13]; (8, 5), all configurations: P [7, 12], H [6, 13], and the
      pair (h, g) has every order 2 … 17 (so the super check is replaced, 3d = 33 < 34).
    - (8, 5) when not both hubs miss 5 (the rest is Lemma F2): (TH, TG) = (4, 5) and (5, 4) give P [6, 14] except for one
      pair, (v₁, v₂) with h missing {4, 5, 6, 7} and g missing {1, …, 5}, whose exact order set is {2, 3, 4} ∪ [7, 17]. It
      enters the set-form check as an exceptional pair. H is [6, 13].
    - Consecutive pairs (Case 2): (6, 0) and (6, 1) [3, 13]; (7, 3) [6, 15]; (8, 5) [7, 17].
    - Lemma E at p = 18 (a⁻ = 4 for even l₁, 5 for odd l₁; B, then the largest bad biclique |A|+|C|, which must be < 2k
      for branch β2): (7, 2) and (8, 2): 2, 4. (8, 3): even 8, 10; odd 2, 4. (8, 4): even 8, 10; odd 3, 5. (8, 5): even 8, 10;
      odd 3, 6. In branch β2 the pair can be re-chosen anywhere in N_S(u₁) × N_S(u₂), and |N_S(u₂)| ≥ 2k − |N_S(u₁)|. So β2
      fails only if some bad biclique has |A| + |C| ≥ 2k. For even l₁, β2 never arises: every saw vertex except x₁ then
      has a neighbour in I_B.

**p = 18 (m = 19): open, two pieces left.** With le1.3⁽⁹⁾, Lemma F2, the data above and Lemma E, `cases.py` leaves:
- (A) **closed (2026-12-26, Lemma G).** Case 4.1 for (8, 5) at l₁ = 2(r − r₁) arises only when the exceptional pair is
  forced, N_S(u₁) ∪ N_S(u₂) ⊆ {v₁, v₂}; then d_B(u₁) ≥ p − 2. A shortest u₁–z path in B is induced, so its order d is at
  most 2r₁. If d = 2r₁, both parity classes of the path are maximum independent sets of B, so every off-path vertex sees
  two consecutive path vertices; two disjoint detours, or one detour through an edge among the ≥ r₁+1 off-path vertices,
  give order d+2. The orders d (and d+2) pair with {2, 3, 4} ∪ [7, 17] to give C₁₉ for r₁ = 2, 3, 4 (`lemmaG` in `cases.py`).
  Status: [paper proof, unrefereed];
- (B) Case 1 for k = 6 (saws (6, 0) and (6, 1)) when some hub sees every other saw vertex. The chopping window 2r = 14
  no longer fits inside R_S(g, h) = [2, 13]. Lemma F covers (6, 1) when both hubs miss one vertex.

**How loose le1.3 is.** The exhaustive search in 2b suggests the true threshold is about 2r.

## 6. General n
**r ≥ 12 (n ≥ 13): analytic.** Assume p ≥ 4r−2. Then k − t ≥ (p+1)/2 − r ≥ r − ½, so k − t ≥ r ≥ 12. Hence (3k−t)/2 ≥ k+6: no residual pairs occur, and U ≥ k+6.
- Lemma Z joins the sharpened flat interval with no gap, so R_S ⊇ [t+5, l'] for P-pairs and ⊇ [t+3, l'] for H-pairs, with l' ≥ d+1.

The conditions then hold:
- **Case 4.1 lower end:** ≤ (t+5) + (2r+3) ≤ 3r+7 ≤ p+1.
- **Interval length:** b − a ≥ 2(k−t) − 4 ≥ r ≥ 2r₁−1.
- **Upper ends:** ≥ (d+1) + ⌊p/2⌋ + 1 > p+1.
- **Cases 1, 2 and the bridge end block:** these need only p ≥ 3r.

**7 ≤ r ≤ 16: by computation.** `code/cases.py` enumerates every condition, adversarially over (k, t, r₁, r₂, l₁, l') and both pair types.
- **8 ≤ r ≤ 16:** every p in [4r−2, 4r+5] passes, without using the residual lemma.
- **r = 7:** every p ≥ 19 passes, using the section 5 lemmas, le1.3⁽⁵⁾ … le1.3⁽⁸⁾ and Lemmas E and F.
- **p ≥ 4r+5:** Nikiforov's argument as repaired applies.

Hence the theorem holds for all n ≥ 8 and m ≥ 4n−5.

## 7. Checks
- **`code/check_lemma.c`** compares C1–C3, H0–H2, D, D', the combined Lemma Z bounds and Lemma super against exact R_S(x, y). It ran on 240 random saws with k = 6–9, testing more than 1,000,000 path orders in total, with 0 violations.
- **`code/sawx.c`** is the earlier exhaustive search over hub miss sets for k ≤ 7, with 0 counterexamples.
- **`code/cases.py`** enumerates every case, every (k, t, r₁, r₂, l₁), every pair type, and (for general r) every flat length l'.
- **`code/sawgap.c`** is the search for saws missing a long cycle length (the le1.3 tightness probe).
- **`code/sawsearch.c`** is the complete backtracking search over saws with α ≤ r and no C_s (section 2b).
- **`code/lowend.c`**, **`code/resexact.c`**, **`code/ord9.c`** and **`code/ord9g.c`** are the finite lemmas of section 5.
- **`code/le13_4r4.py`** is the finite case check inside Lemma le1.3⁗.
- **`code/le13_gen.py`** is the general finite case check (le1.3⁽⁵⁾); `python3 le13_gen.py 7` prints forced for s = 27 … 23.
- **`code/le13_par.py`** adds parity-exact reductions (le1.3⁽⁶⁾); `python3 le13_par.py 7` prints forced for s = 27 … 22.
- **`code/le13_csp.py`** adds the two-tail-vertex search and the forced-clique step (le1.3⁽⁷⁾); `python3 le13_csp.py 7` prints forced for s = 27 … 21.
- **`code/ordfail.c`** lists every failing configuration of an exact path-order search; **`code/alphasearch.c`** tests whether α ≤ r alone forces a missing path (Lemma E remark).
- **`code/ordx.c`** is the exact path-order search of section 5, item 7 (`ordx k t lo hi`; `HPAIR=1` for pairs (h, v_j), `HGPAIR=1` for the pair (h, g)).
- **`code/le13_csp2.py`** and **`code/subsearch.c`** are le1.3⁽⁸⁾ and le1.3⁽⁹⁾: `cc -O2 -o subsearch subsearch.c; python3 le13_csp2.py 7` prints forced for s = 27 … 18.
- **`code/bic.py`** computes the Lemma E statistics (B and the largest bad biclique) from `ordfail` output.
