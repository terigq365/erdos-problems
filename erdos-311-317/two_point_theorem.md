# Two-point theorem: when δ(N) can equal the trivial value 1/lcm(1..N)

Vemir Michael Ambartsoumean (@terigq365), worked with Claude. 2026-12-20.

Notation: L(N) = lcm(1..N); F = {N : δ(N) = 1/L(N)}. A *run* is a maximal interval of N on which
L(N) is constant, i.e. [q, q') for consecutive prime powers q < q'.

## Lemma 1 (Sawin's residue condition)
If N ≥ 5 and N ∈ F, there is e ∈ {+1, −1} with L(N)/p ≡ e (mod p) for every odd prime p ∈ (N/2, N].

Proof. δ(N) = 1/L means Σ_{n∈A} L/n = L + e for some A ⊆ [1, N], e = ±1. For a prime p ∈ (N/2, N],
p² > N, so p ∥ L; the only multiple of p in [1, N] is p, so p | L/n for every n ≠ p. Mod p:
[p ∈ A]·L/p ≡ e ≢ 0, so p ∈ A and L/p ≡ e. ∎

## Lemma 2 (two points)
Let 5 ≤ N₁ < N₂ be in F and in different runs. Let Q = L(N₂)/L(N₁) (so Q ≥ 2) and let Π be the product
of the odd primes in (N₂/2, N₁]. Then Π ≤ Q + 1.

Proof. Take an odd prime p ∈ (N₂/2, N₁]. It lies in both windows. Q is a product of primes r with some
r^a ∈ (N₁, N₂]; r = p would need p^a ∈ (N₁, N₂], impossible (a = 1 gives p > N₁, a ≥ 2 gives p² > N₂).
So p ∤ Q and L(N₂)/p = (L(N₁)/p)·Q. Lemma 1 at both points gives e₁Q ≡ e₂ (mod p), i.e.
Q ≡ s := e₁e₂ (mod p), with the same s for every such p. Hence Π | Q − s, and Q − s ≥ Q − 1 ≥ 1 ≠ 0,
so Π ≤ Q + 1. ∎

## Theorem
If N₁ ≥ 100, N₁ < N₂ ≤ 1.25·N₁ and both are in F, then N₁ and N₂ lie in the same run.

Proof. log Π = θ(N₁) − θ(N₂/2) and log Q = ψ(N₂) − ψ(N₁). Lemma 2 needs log Π ≤ log(Q + 1) ≤ log Q + log 2.
The left side falls and the right side rises in N₂, so the worst case is N₂ = ⌊1.25 N₁⌋.
- 100 ≤ N₁ ≤ 6·10⁶: checked by direct computation of θ and ψ (pair_lemma_check.py, 10 s).
  log Π − log(2Q) ≥ 2.57 in every case.
- N₁ > 6·10⁶: then N₂/2 ≥ 3.75·10⁶ ≥ 3594641, so Dusart (2010, arXiv:1002.0442, Theorem 5.2,
  row k = 2, η = 0.2, x ≥ 3 594 641; checked against the paper's text) gives |θ(x) − x| < 0.2·x/ln²x at
  x = N₁, N₂/2 and N₂. For ψ − θ we use only the classical ∏_{p≤y} p < 4^y, i.e. θ(y) < y·ln 4, so
  ψ(x) − θ(x) = Σ_{k≥2} θ(x^{1/k}) ≤ ln 4·(√x + log₂x·x^{1/3}). Together:
  log Π − log(2Q) ≥ 0.120·N₁ > 0 for all N₁ ≥ 6·10⁶ (every error term is a decreasing fraction of N₁;
  checked numerically on a 1% grid up to 10³⁰, minimum 0.1201·N₁). ∎

Note: the rough Rosser–Schoenfeld bound θ(x) = x(1 ± 1/(2 log x)) is NOT sharp enough here (I checked:
the margin goes negative), which is why the computation goes up to 6·10⁶.

## Corollaries
1. Within a run L is constant and δ is non-increasing with δ ≥ 1/L, so F ∩ (run) is a final segment of
   that run.
2. For every X ≥ 100, F ∩ [X, 1.25X] lies inside a single run, so it has at most g(1.25X) elements, where
   g(x) is the largest prime gap below x. By Baker–Harman–Pintz, g(x) ≤ x^0.525 for large x, so
   #(F ∩ [1, X]) = O(X^0.525). In particular **F has density zero: δ(N) > 1/lcm(1..N) for almost all N.**
3. With the exact certificate (beats_trivial.py): F ∩ [1, 10⁶] = {1, 2, 3, 4}.

## Theorem 2 (near-trivial values have small upper density)
Let 0 < η ≤ 0.03 and F_η = {N : δ(N) ≤ e^{ηN}/L(N)}. Then F_η has upper density at most 6.25η.

Proof. Write δ(N_i) = m_i/L(N_i), with m_i ≤ e^{ηN_i}, for N₁ < N₂ ≤ 1.25N₁, N₁ ≥ 6·10⁶, both in F_η.
For an odd prime p ∈ (N₂/2, N₁] with p ∤ m₁m₂, the Lemma 1 argument gives p ∈ A₁, A₂ and
e₂m₂ ≡ Q·e₁m₁ (mod p). So Π' := ∏ of those p divides Q·m₁ − s·m₂, with s = e₁e₂.
(a) If Q·m₁ = s·m₂ then s = 1 and δ(N₂) = δ(N₁) (a plateau), and log Q ≤ log m₂ ≤ ηN₂.
(b) Otherwise Π' ≤ Q·m₁ + m₂ ≤ 2Q·e^{ηN₂}. The common primes dividing m₁m₂ have product ≤ e^{2ηN₂}, so
    log Π ≤ log(2Q) + 3ηN₂ = log(2Q) + 3.75ηN₁. But log Π − log(2Q) ≥ 0.12·N₁ (proof of the first
    theorem), and 3.75η ≤ 0.1125 < 0.12. Contradiction.
So for any two points of F_η ∩ [X, 1.25X] (X ≥ 6·10⁶), ψ(N₂) − ψ(N₁) = log Q ≤ 1.25ηX; this covers the
same-run case, where Q = 1. Since ψ(x) = x + o(x), F_η ∩ [X, 1.25X] lies in an interval of length
(1.25η + o(1))X, which is a fraction 5η + o(1) of the block. Summing over blocks [1.25^k X₀, 1.25^{k+1} X₀]
gives at most 5ηY + o(Y) such N up to Y from the complete blocks, plus at most 1.25ηY from the block
containing Y: upper density ≤ 6.25η. ∎

In words: for each small η, at least a (1 − 6.25η) share of all N have
−log δ(N)/N < ψ(N)/N − η = 1 − η + o(1), and the exceptional N in each block [X, 1.25X] sit
together on one stretch. Plateaus (equal δ over a range of N) are the only way such N can spread out.

## Theorem 3 (Erdős 317, second question, for almost all n)
Erdős 317 asks whether, for large n, every nonzero sum Σ_{k≤n} d_k/k with d_k ∈ {−1, 0, 1} is strictly
bigger than 1/L(n) in absolute value. Let G = {n : some such sum equals ±1/L(n)}.

Lemma 1'. If n ≥ 5 and n ∈ G then L(n)/p ≡ ±1 (mod p) for every odd prime p ∈ (n/2, n] (the sign may
depend on p). Proof: Σ d_k L/k = ±1; mod p only k = p survives, so d_p·L/p ≡ ±1, hence d_p ≠ 0 and
L/p ≡ ±1. ∎

Lemma 2'. If 5 ≤ n₁ < n₂ are in G and in different runs, then Π ≤ Q² − 1, with Π and Q as before.
Proof: for an odd prime p ∈ (n₂/2, n₁], p ∤ Q and L(n₂)/p = Q·L(n₁)/p, so Q ≡ ±1, i.e. p | Q² − 1.
So Π | Q² − 1, and Q ≥ 2 gives Q² − 1 ≥ 3 > 0. ∎

Theorem 3. If n₁ ≥ 149, n₁ < n₂ ≤ 1.15·n₁ and both are in G, they lie in the same run.
Proof: need log Π > 2 log Q at n₂ = ⌊1.15 n₁⌋ (worst case). Checked exactly for 149 ≤ n₁ ≤ 7·10⁶
(pair_lemma_check_317.py; it fails only at n₁ = 100, 147, 148). For n₁ > 7·10⁶, n₂/2 ≥ 4.02·10⁶ ≥ 3594641
and the same Dusart + ∏p < 4^y bounds give log Π − 2 log Q ≥ 0.117·n₁ > 0. ∎

Corollary. G ∩ [X, 1.15X] lies in one run, so #(G ∩ [1, X]) = O(X^0.525): **the second question of
Erdős 317 holds for all n outside a set of density zero.** Certificate (beats_trivial_317.py): G contains
no n with 5 ≤ n ≤ 10⁶ (8.3 min run); 2, 3, 4 ∈ G (e.g. 1/2 − 1/3 − 1/4 = −1/12).

## Status
Rigorous. Inputs: the exact computation to 6·10⁶, Dusart's Theorem 5.2 (constant verified in the
paper), and the classical bound ∏_{p≤y} p < 4^y. Corollary 2 also uses Baker–Harman–Pintz for the
exponent 0.525; "density zero" alone needs only that prime gaps are o(x). This does not prove Erdős 311 (it concerns
1/lcm-sized δ, not the exponential rate) and does not settle Erdős 317 (which asks for all large n).
Literature check so far: the erdosproblems.com thread for 317 (8 comments, closed) has no partial result
on its second question. That is not a full literature search.
