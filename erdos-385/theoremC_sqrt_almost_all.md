# Erdős 385, Theorem C: F(n) = n + (1 − o(1))·√n for almost all n

> **Prior work:** Theorem C (§1–5) was already known: Tong, preprint hexagon:2611.01517 (Nov 2026), and Aafimalek (Lean, density form). We claim no priority for it. Theorems C⁺, G, H and I (§6–8) have no prior source we could find.


**Status: paper proof, unrefereed, not Lean-checked.** The analytic inputs are standard results, cited below.
The new part is putting them together, and the sharp constant.
Authors: Vemir Michael Ambartsoumean (@terigq365), with Claude.

Recall F(n) = max{m + minFac(m) : m < n composite}. Trivially F(n) < n + √n for all n,
since m + minFac(m) ≤ m + √m (this is `trivial_ub` in google-deepmind/formal-conjectures).

**Theorem C.** For every η ∈ (0, 1/10) and every A > 0,

  #{n ≤ x : F(n) < n + (1 − 5η)·√n} ≪_{η,A} x/(log x)^A.

So (F(n) − n)/√n → 1 along a set of density one, and the trivial upper bound is sharp for almost all n.

**Relation to prior work** (checked 2026-12-21 against erdosproblems.com/385, its forum thread, and the
comments on Tao's Aug 2024 post):
- Tao (comment, 19 Aug 2024) called the density-zero version "well within reach" and suggested that
  Huxley/Guth–Maynard-type methods give F(n) = n + n^{1/2−o(1)} for almost all n. He gave no written proof.
  Theorem C proves a sharper form, with constant 1 − o(1) and exceptions ≪ x/(log x)^A, and needs only the classical
  mean value theorem plus the Vinogradov–Korobov region. No zero-density estimates are used.
- **Erdős–Eggleton–Selfridge** wrote that possibly F(n) ≥ n + (1 − o(1))√n for *all* n. This is
  `erdos_385.variants.lb` in google-deepmind/formal-conjectures, and it is open. Theorem C proves this inequality for
  almost all n. The all-n version would imply 385(i) and (ii), so it is at least as hard.
- It implies our Theorem B (density form). Theorem B stays useful because its proof is elementary and Lean-checked.
- It says nothing about 385(i) or 385(ii), which concern every large n. Those remain open.

Numerics (a full sieve to 10^8): the median of (F(n) − n)/√n over [10^k, 10^{k+1}) is
0.603, 0.723, 0.813, 0.879 for k = 4…7. The share below 0.5 is 0.31, 0.084, 0.0046, 0.0000.
This is consistent with slow convergence to 1. Script: `scripts/sqrtcheck.py`.
Worst case per dyadic range (script `scripts/sqrtmin.py`): min (F(n) − n)/√n over [2^j·1000, 2^{j+1}·1000) is
0.213, 0.247, 0.352, 0.329, 0.422, 0.501, 0.514, 0.545 from 5·10^5 to 10^8. The last zero is at n = 267,672,
next to the last exception 267,680. This is consistent with the all-n EES version, slowly.

---

## 1. Setup and reduction

Fix η and A. Let X be large, L = log X, and look at n ∈ [X, (1+η)X].

- 𝒫 = primes in (P₁, P₂], with P₁ = (1−3η)√X and P₂ = (1−2η)√X.
- 𝒬 = primes in (√X, 2√X].
- a_m = #{(p, q) ∈ 𝒫 × 𝒬 : pq = m}. Since every p ∈ 𝒫 is less than every q ∈ 𝒬, this is in {0, 1}, and if
  a_m = 1 then m is composite with minFac(m) = p > P₁.
- H = η√X and h₁ = H/2.

**Reduction.** Call n *good* if some m ∈ (n − H, n) has a_m = 1. For good n,
F(n) ≥ m + p > n − H + P₁ = n + (1 − 4η)√X ≥ n + (1 − 5η)√n, because n ≤ (1+η)X.
So it suffices to show that, for X ≥ X₀(η, A), at most ≪ X/L^A integers n ∈ [X + H, (1+η)X] are not good.
Summing over the blocks X_k = X₀(1+η)^k then gives the theorem.

**From integers to real x.** Let S_j(x) = Σ_{x ≤ m ≤ x+h_j} a_m. If n is not good, then S₁(x) = 0 for every real
x ∈ (n − H, n − h₁ − 1), an interval of length h₁ − 1, because [x, x + h₁] ⊂ (n − H, n). Each real x lies in at most
h₁ + 1 of these intervals. So

  #{not-good n} ≤ ((h₁+1)/(h₁−1)) · meas{x ∈ [X, (1+η)X] : S₁(x) = 0} ≤ 2·meas{…}.

## 2. The Parseval lemma (MR Lemma 14, with its parameters left free)

Let A(s) = Σ a_m m^{-s} with real |a_m| ≤ 1, finitely supported, and let σ = Σ |a_m|/m.

**Lemma 1.** Let 1 ≤ h₁ ≤ h₂ ≤ X and T₀ ≥ 1 with T₀h₂/X ≤ 1. Then

  (1/X)∫_X^{2X} |S₁(x)/h₁ − S₂(x)/h₂|² dx
   ≪ T₀⁴(h₂/X)²σ² + ∫_{T₀}^{X/h₁} |A(1+it)|² dt + (X/h₁)² ∫_{X/h₁}^{∞} |A(1+it)|² t^{-2} dt.

*Proof.* This is the proof of Lemma 14 in Matomäki–Radziwiłł, *Multiplicative functions in short intervals*
(Annals of Math. 183 (2016); arXiv:1501.04585), §7, followed line by line. That proof fixes T₀ = (log X)^{1/15} and
h₂ = X/(log X)^{1/5}, and assumes Σ|a_m|/m ≪ 1. It nowhere uses these values except to evaluate the first term.

By Perron's formula, S_j(x) = (1/2πi)∫_{(1)} A(s)((x+h_j)^s − x^s)/s ds, as a symmetric limit. This counts the
endpoints m = x and m = x + h_j with weight 1/2. That is harmless: S₁ = 0 whenever [x, x+h₁] has no m, and the
lower bound for S₂ in §4 counts only interior m. Split the integral at |t| = T₀.
(*Interchange of integrals.* Below, carry out each step with the s-integral truncated at |t| ≤ T'. The resulting
bound is uniform in T', and the truncated V_j → V_j for almost every x, so Fatou's lemma gives the claim.)

- *Low part U_j.* For |s| ≤ T₀ + 1 and u = h_j/x ≤ 1/T₀,
  ((1+u)^s − 1)/s = u + O(|s|u²). So U_j(x)/h_j = (1/x)(1/2πi)∫_{|t|≤T₀} A(s)x^s ds + O(σT₀²h_j/X).
  The main term is the same for j = 1 and j = 2, so U₁/h₁ − U₂/h₂ ≪ σT₀²h₂/X. Squaring gives the first term.
  This is the only place MR use their parameter choice.
- *High part V_j.* Write (x+h)^s − x^s = h⁻¹∫_{2h}^{3h}[((x+w)^s − x^s) − ((x+w)^s − (x+h)^s)] dw. Apply
  Cauchy–Schwarz in w, insert a smooth weight g(x/X) supported on [1/2, 4], and expand the square. The x-integral is
  X^{3}ĝ(3 + i(t₁−t₂)) ≪ X³/(1 + |t₁−t₂|²), and |((1+u)^s − 1)/s| ≪ min(h/X, 1/|t|). Use
  |A(s₁)A(s₂)| ≤ |A(s₁)|² + |A(s₂)|², and ∫dt₂/(1+|t₁−t₂|²) ≪ 1. This gives
  (1/X)∫|V_j/h_j|² ≪ ∫_{|t|≥T₀} |A(1+it)|² min(1, (X/(h_j t))²) dt.
  For j = 2 this is at most the j = 1 bound, since h₂ ≥ h₁. Finally |A(1−it)| = |A(1+it)| because the a_m are real. ∎

## 3. Analytic inputs

**(I1) Prime number theorem in short intervals** (de la Vallée Poussin error). For y → ∞ and y/(log y)^B ≤ k ≤ y,
π(y + k) − π(y) = (1 + o(1))k/log y, uniformly for fixed B.

**(I2) Mean value theorem** (Montgomery–Vaughan; MR Lemma 6).
∫_{−T}^{T} |Σ_{n≤N} b_n n^{−it}|² dt = (2T + O(N)) Σ|b_n|².

**(I3) Pointwise bound for the prime polynomial.** Let 𝐏(s) = Σ_{p∈𝒫} p^{−s}. For 1 ≤ |t| ≤ X²,
  |𝐏(1+it)| ≪_η 1/(|t|L) + exp(−c L^{1/3}(log L)^{−1/3}).

*Proof.* Write 𝐏(1+it) = ∫_{P₁}^{P₂} w(u) dψ(u) + O(P₁^{−1/2}), with w(u) = u^{−1−it}/log u. The O-term covers prime
powers. Integrate by parts, and use the truncated explicit formula ψ(u) = u − Σ_{|γ|≤T'} u^ρ/ρ + O(u log²(uT')/T')
(Davenport, *Multiplicative Number Theory*, ch. 17) with T' = X³.
- The main term ∫ u^{−1−it}/log u du becomes ∫ e^{−itv}/v dv after substituting v = log u, which is ≪ 1/(|t|L).
- The smooth terms of the explicit formula (u itself, and −log 2π − ½log(1 − u^{−2})) are integrated back as
  ∫w(u)c'(u)du; for these, c' ≪ u^{−3}. Do *not* bound them through w', which is of size |t|/u², with |t| up to X².
  Only the genuine remainder R(u) = O(u log²(uT')/T' + log u·min(1, u/(T'⟨u⟩))) goes through ∫R w'. With T' = X³
  and |t| ≤ X², that gives ≪ (1+|t|)L/T' ≪ L/X. The boundary terms [wR] are ≪ 1/P₁.
- Each zero contributes ∫_{P₁}^{P₂} u^{ρ−2−it}/log u du ≪_η P₁^{β−1}L^{−1}/(1 + |γ−t|).
  The sum over |γ| ≤ T' of 1/(1+|γ−t|) is ≪ L², and by the Vinogradov–Korobov zero-free region
  (β ≤ 1 − c(log|γ|+3)^{−2/3}(log log(|γ|+3))^{−1/3}) with log T' ≍ log P₁ ≍ L, P₁^{β−1} ≤ exp(−c' L^{1/3}(log L)^{−1/3}). ∎

## 4. Proof of Theorem C

Let T₀ = L^{A+2} and h₂ = X/L^{3A+8}. Note that A(s) = 𝐏(s)𝐐(s) exactly, with 𝐐(s) = Σ_{q∈𝒬} q^{−s}.

**Main term.** Let x ∈ [X, (1+η)X] and p ∈ 𝒫. Then [x/p, (x+h₂)/p] ⊂ (√X, 2√X), since (1+η)/(1−3η) < 2, so
S₂(x) = Σ_{p∈𝒫} (π((x+h₂)/p) − π(x/p)). By (I1), each term is ≥ (1/2)(h₂/p)/log(2√X). By the prime number theorem,
Σ_{p∈𝒫} 1/p = (1+o(1))·log((1−2η)/(1−3η))·2/L ≫_η 1/L. Hence S₂(x)/h₂ ≥ c₁(η)/L² on [X, (1+η)X].

**Chebyshev.** If S₁(x) = 0 there, then |S₁/h₁ − S₂/h₂| ≥ c₁/L². So meas{x : S₁(x) = 0} ≪_η X L⁴ · (R₁ + R₂ + R₃),
where R₁, R₂, R₃ are the three terms of Lemma 1. Here σ ≤ (Σ_{𝒫} 1/p)(Σ_{𝒬} 1/q) ≪ L^{−2}, and X/h₁ = 2√X/η.

- **R₁** ≪ T₀⁴(h₂/X)²σ² ≪ L^{4A+8−6A−16−4} = L^{−2A−12}.
- **R₂** ≤ sup_{T₀≤|t|≤X/h₁} |𝐏(1+it)|² · ∫_{−X/h₁}^{X/h₁} |𝐐(1+it)|² dt.
  By (I3), the sup is ≪ (T₀L)^{−2}. By (I2) with N = 2√X, the integral is ≪_η √X · Σ_{q>√X} q^{−2} ≪ 1/L.
  So R₂ ≪ L^{−2A−7}.
- **R₃**, for t ∈ [X/h₁, X²]: split dyadically and apply (I3) and (I2). This gives
  ≪ L^{−2A−6} · (X/h₁)² Σ_T T^{−2}(T + √X)/(√X L) ≪_η L^{−2A−7}.
  For t ≥ X², apply (I2) to A itself: ∫_{−2T}^{2T}|A|² ≪ (T + 4X)·Σ a_m/m² ≪ (T + X)/(X L²).
  So this part is ≪ (X/h₁)² Σ_{T≥X²} T^{−1}/(X L²) ≪ (4X/η²)·X^{−3} ≪_η X^{−2}.

So meas{x ∈ [X, (1+η)X] : S₁(x) = 0} ≪_{η,A} X/L^{2A+3}, and by §1 the same bound holds for the number of not-good n.
Summing over the blocks [X_k, (1+η)X_k] proves Theorem C. ∎

## 5. Audit (2026-12-21) and open points

Self-audit completed: the reduction, the integer → real counting, every exponent (R₁ = L^{−2A−12}, R₂, R₃ = L^{−2A−7}),
Lemma 1 against MR's text, and (I3). Fixed in this version: the Perron endpoint convention, the Fatou justification,
the smooth terms in (I3), and the t ≥ X² arithmetic. No mathematical error was found. An independent expert check
is still needed.


- (I3) is standard, but the exact constants in the VK region are irrelevant here: only log T' ≍ log P₁ is used.
- Lemma 1 is stated as a direct re-run of MR's proof. An independent line-by-line check by a referee would be welcome.
- Formalizing this in Lean is far off: Mathlib lacks the explicit formula and the VK zero-free region.

## 6. Theorem C⁺ (quantitative) [paper proof, unrefereed]

**Theorem C⁺.** There is c > 0 such that, for all n ≤ x outside a set of size ≪ x/log x,

  F(n) ≥ n + √n − √n · exp(−c (log n)^{1/3}(log log n)^{−1/3}).

So the deficit d(n) = √n − (F(n) − n) satisfies n^{1/4−o(1)} ≤ d(n) ≤ √n·exp(−c(log n)^{1/3−o(1)}) for almost all n.
The lower bound is Theorem D.

*Proof.* Same framework as §§1–4, with two changes.
- **Short p-range.** η = η(X) = exp(−c₁ L^{1/3}(log L)^{−1/3}), where c₁ is small relative to the VK constant c in (I3).
  Let 𝒫 = primes in (P₁, (1+η)P₁], with P₁ = (1−3η)√X. Keep 𝒬 = primes in (√X, 2√X], a long range.
  Work in windows n ∈ [X, (1+η)X], with H = η√X and h₁ = H/2. Good n then satisfy F(n) − n ≥ (1 − 4η)√X ≥ √n − 5η√n.
- **Swapped roles.** Bound R₂ by sup|𝐐|² times ∫|𝐏|², instead of sup|𝐏|² times ∫|𝐐|².

Parameters: T₀ = L³η^{−3/2}, and h₂ = X·η^{7/2}L^{−7}, so T₀⁴(h₂/X)² ≤ η/L².

- **Main term.** Use the VK form of the PNT, π(y+z) − π(y) = z/log y·(1 + o(1)) for z ≥ y·exp(−(log y)^{1/2}),
  for both the p-range and the q-intervals. The relative lengths here are exp(−O(L^{1/3})).
  This gives S₂(x)/h₂ ≥ c₂η/L² on the window, and σ ≍ η/L².
- **R₁** ≪ T₀⁴(h₂/X)²σ² ≪ η³/L⁶.
- **R₂.** By (I2) with N = 2√X ≤ T = X/h₁ = 2√X/η: ∫_{|t|≤X/h₁}|𝐏(1+it)|² ≪ (√X/η)·(η√X/L)/X ≪ 1/L.
  By (I3) applied to 𝐐: sup_{T₀≤|t|≤X²}|𝐐(1+it)| ≪ 1/(T₀L) + L·exp(−cL^{1/3}(log L)^{−1/3}) ≪ η^{3/2}L^{−4}.
  The last step uses c₁ < 2c/3. Hence R₂ ≪ η³L^{−9}.
- **R₃.** The dyadic argument of §4, with 𝐏 and 𝐐 swapped, gives the same bound. The range t ≥ X² is as before.

By Chebyshev, the measure of bad x in the window is ≪ X·(L⁴/η²)·η³L^{−6} = ηX/L².
The windows tile [X, 2X] with about 1/η pieces, so the exceptions total ≪ X/L². ∎

**Why this method stops at exp(−c(log n)^{1/3}).** Getting d(n) ≤ n^{1/2−δ} would need η = n^{−δ}.
- R₂ then needs sup|𝐐(1+it)| ≪ η^{3/2} over T₀ ≤ |t| ≤ √X/η. That is a power saving for a long prime polynomial,
  equivalent to a zero-free strip for ζ.
- Zero-density estimates (Huxley, Guth–Maynard) do not rescue this split. On the large-value set of 𝐐, the short
  polynomial 𝐏 still costs its diagonal N·Σ|b_p|² ≍ η/L in any mean value theorem, and that is too big by a factor η².
- A power saving would need a different decomposition of the pq's, e.g. a Heath-Brown identity for 𝐐 with Type I/II
  information in short ranges. That is an open direction.

## 7. Theorem G (conditional power saving) [paper proof, unrefereed; conditional]

**Status update (2026-12-22).** RH has been announced as proved: Levent Alpöge, with Claude, 20 Nov 2026.
The proof is a Lean formalization accepted by two independent kernels, and its statements match the canonical Mathlib
challenge statement (Lean FRO / Mathlib Initiative, 21 Nov 2026). A condensed edition exists (lsernau/grh-lean, 25 Nov 2026).
It has **not** yet been refereed by human mathematicians. Taking that proof as input, Theorem G with θ = 1/2 is
**unconditional**: d(n) ≤ n^{1/3+ε} for almost all n. Our own argument (below) is a paper proof, unrefereed.
Sources: https://github.com/nasqret/riemann-rev (status dashboard), https://en.wikipedia.org/wiki/Alpöge%27s_proof_of_the_Riemann_hypothesis.

**Where δ < 1/3 comes from.** The bound needs ∫_{T₀}^{X/h₁}|𝐏|²|e_Q|² ≪ η³L⁻⁴, with X/h₁ = y^{1+δ}. In zero language,
this is a pair-correlation statement for primes near √n at frequencies up to y^{1+δ}, i.e. Montgomery's
F(α) for α = 1 + δ. RH controls F only for α ≤ 1. Going past δ = 1/3 toward the conjectured δ = 1/2 (deficit n^{1/4+ε})
seems to need pair-correlation information beyond RH, or a bilinear argument that exploits the averaging over p.

**Theorem G.** Suppose ζ(s) has no zeros with real part > 1 − θ, for some θ ∈ (0, 1/2]. Then for every
δ < 2θ/3, the deficit satisfies d(n) ≤ n^{1/2−δ/2} for all n ≤ x outside o(x) exceptions.
Under RH (θ = 1/2): **d(n) ≤ n^{1/3+ε} for almost all n.** With Theorem D, under RH,
n^{1/4−ε} ≤ d(n) ≤ n^{1/3+ε} for almost all n.

*Proof.* Use the framework of §§1–4, with y = √X, η = y^{−δ}, 𝒫 = primes in (P₁, (1+η)P₁], P₁ = (1−3η)y,
𝒬 = primes in (y, 2y], H = ηy and window n ∈ [X, (1+η)X]. Good n have d(n) ≤ 5η√n.
Two changes from §4:

1. **No h₂.** Compare S₁(x)/h₁ directly with the low-frequency part
   Low(x) = (1/2π)∫_{|t|≤T₀} A(1+it)x^{it}dt. MR's computation gives U₁/h₁ = Low + O(σT₀²h₁/X).
   The high part satisfies (1/X)∫|V₁/h₁|² ≪ ∫_{|t|≥T₀}|A(1+it)|²min(1, (X/(h₁t))²)dt.
   Take T₀ = y^{θ−ε}.
2. **Explicit formula with a zero-free strip.** For |t| ≤ y^{10}, write 𝐏 = m_P + e_P and 𝐐 = m_Q + e_Q.
   Here m_P(t) = ∫_{I_P}u^{−1−it}du/log u ≪ min(η, 1/|t|)/L, and similarly m_Q ≪ min(1, 1/|t|)/L.
   With the truncated explicit formula (T′ = y^{12}) and β ≤ 1 − θ, both errors satisfy |e_P|, |e_Q| ≪ y^{−θ}L².

*Main term.* Low(x) = ∫∫ D_{T₀}(log(x/uv)) du dv/(uv log u log v) + (error terms with e_P or e_Q).
Here D_{T₀} is the Dirichlet kernel. For u ∈ I_P, the point x/u lies inside I_Q at log-distance ≫ 1 from its ends,
so the main part is σ′(1 + O(1/T₀)), with σ′ ≍ η/L². The error terms are
≪ y^{−θ}L² + T₀(η/L)y^{−θ}L² + T₀y^{−2θ}L⁴. All are o(η/L²), since δ < θ and T₀ = y^{θ−ε}.

*High part.* By (I2), ∫_{|t|≤T}|𝐏|² ≪ (T + y)·η/(yL).
- ∫_{T₀}^{∞}|𝐏|²|m_Q|²·min(1,(X/h₁t)²) ≪ Σ_T (T+y)η/(yL)/(T²L²) ≪ η/(T₀²L³) = o(η³/L⁴), since T₀ ≥ y^{δ}L.
- ∫_{T₀}^{y^{10}}|𝐏|²|e_Q|²·min(1,(X/h₁t)²) ≪ y^{−2θ}L⁴·∫_{|t|≤2X/h₁}|𝐏|² ≪ y^{−2θ}L⁴·(y^{1+δ}η/(yL)) = y^{−2θ}L³.
  The dyadic tail beyond X/h₁ is no larger. This is o(η³/L⁴) iff 3δ < 2θ.
- For t ≥ y^{10}, use (I2) for A, as in §4.

*Chebyshev.* The bad x in the window have measure ≪ X·(L⁴/η²)·o(η³/L⁴) = o(ηX). Summing over the ≍ 1/η windows
in [X, 2X] gives o(X) exceptions. ∎

**What blocks an unconditional power saving (diagnosis).** Without a zero-free strip, a zero ρ = β + iγ with β close
to 1 makes both |𝐏(1+it)| ≈ ηy^{β−1}/L and |𝐐(1+it)| ≈ y^{β−1}/L for |t − γ| ≲ 1. That costs η²y^{4(β−1)}L^{−4}
in the L² bound, while the window budget is η³L^{−4}. Pointwise, such a zero only perturbs the count by a relative
amount y^{2(β−1)} = o(1). So the loss is an artifact of L² averaging. It could be removed if zeros near the
1-line do not cluster in t-windows of length n^{δ}, i.e. if there were a zero-density estimate N(σ; T, T + T^{κ})
in very short windows. Such estimates are not known.

## 8. Theorem H (exceptions to 385(i) number ≪ x^{1/2+o(1)}, using RH) [paper proof, unrefereed; uses RH]

**Theorem H.** Assume RH (announced proved, Nov 2026, Lean-verified, not yet human-refereed; see §7). Then

  #{n ≤ x : F(n) < n + √n/2} ≪ x^{1/2}(log x)^{7}.

In particular the exceptions to Erdős 385(i), the n with F(n) ≤ n, number ≪ x^{1/2+o(1)}.
Previously known: they number ≤ π(x), since each is a prime + 1. Theorem A gives o(π(x)).

*Proof.* Use §7 with **η = 1/10 fixed** and windows n ∈ [X, (1+η)X]: y = √X, 𝒫 = primes in ((1−3η)y, (1−2η)y],
𝒬 = primes in (y, 2y], H = ηy, h₁ = H/2. A good n has a witness m = pq ∈ (n − H, n) with p > H, so
F(n) ≥ m + p > n + (1 − 4η)y ≥ n + √n/2. Under RH, for |t| ≤ y^{10}:
  𝐏 = m_P + e_P and 𝐐 = m_Q + e_Q, with m_P, m_Q ≪ min(1, 1/|t|)/L and e_P, e_Q ≪ y^{−1/2}L².

*Low frequencies, T₀ = y^{1−ε}.* Pointwise, U₁/h₁ = Low(x) + O((h₁/X)∫_{|t|≤T₀}(1+|t|)|A(1+it)|dt).
Here |A| ≤ |m_Pm_Q| + |m_Pe_Q| + |e_Pm_Q| + |e_Pe_Q|, so the error is
≪ y^{−1}(L^{−2}log T₀ + T₀y^{−1/2}L³ + T₀²y^{−1}L⁴) = o(L^{−2}).
As in §7, Low(x) = σ′(1 + O(1/T₀)) + O(y^{−1/2}L³ + T₀y^{−1}L⁴), with σ′ ≍ L^{−2}.
The error terms use ∫_{|t|≤T₀}|m_P| ≪ log T₀/L.

*High frequencies.* By (I2), ∫_{|t|≤T}|𝐏|² ≪ (T + y)/(yL).
- The m_Q part: Σ_{T≥T₀}(T + y)/(yL)·(TL)^{−2} ≪ y^{−2+2ε}.
- The e_Q part: y^{−1}L⁴·∫_{|t|≤40y}|𝐏|² ≪ y^{−1}L³. The dyadic tail beyond X/h₁ = 20y is no larger,
  and t ≥ y^{10} is handled by (I2) for A.
So (1/X)∫_X^{2X}|V₁/h₁|² ≪ y^{−1}L³.

*Chebyshev.* If no m in (n − H, n) has a_m = 1, then S₁ = 0 on an interval of x of length ≍ y, and there
|V₁/h₁| ≥ σ′/2. So the bad n in a window number ≪ X·L⁴·y^{−1}L³ = X^{1/2}L⁷.
There are O(1) windows per dyadic block. ∎

**Remarks.**
- This does not settle 385(i), which needs the exceptional set to be finite. As Tao (2024) explains, that needs
  every interval (n − n^{1/2−θ}, n] to contain a semiprime with both factors > n^{1/2−θ}: a parity-sensitive
  statement that RH, GRH and the absence of Siegel zeros do not by themselves give.
- The exponent 1/2 comes from the bound |e_Q| ≪ y^{−1/2}. Going below it needs the joint smallness of 𝐏 and 𝐐
  (pair correlation of zeros or primes), as in §7.
- Data: the exceptions found up to about 10^12 are the 100 values of OEIS A322293, all ≤ 267,680.

### 8.1 Why x^{1/2} is the limit of the method (barrier analysis, 2026-12-22)

We tried four ways to push the exponent in Theorem H below 1/2. All of them stop at 1/2, for one shared reason.

**The shared reason.** A candidate n has on average about μ(n) ≍ √n/log²n witnesses: pairs p ≤ √n with ⌊n/p⌋ prime.
Every method below bounds P(no witness) by a *second moment*, Var/μ², and at best that gives ≍ 1/μ ≈ n^{−1/2}.
Beating 1/2 needs P(no witness) ≪ μ^{−1−δ}. That requires third or higher correlations of the witness events, i.e.
k-point correlations of primes ⌊n/p₁⌋, …, ⌊n/p_k⌋, which RH does not control.

1. **Better windows or scales.** With p ~ P, the window must be ≤ P, because the witness's least prime factor has to
   exceed the distance to n. That gives #bad ≪ X·L^{O(1)}/P, and P ≤ √X. Combining all dyadic scales only changes
   μ by a constant.
2. **Swapping the roles of 𝐏 and 𝐐, or other splits.** Under RH, sup|e_𝐏|²·∫|𝐐|² and sup|e_𝐐|²·∫|𝐏|² both equal
   1/(P·L): the same X/P.
3. **Halász–Montgomery large values over zeros.** A bad n is a large value of Σ_ρ a_ρ x^{iγ}. The off-diagonal kernel
   Σ_γ e^{iγv} ≪ L/|v| (Landau–Gonek) helps only when there are more than T = X/H bad points. Below that it
   reproduces Chebyshev.
4. **Sieving the bad set directly** (all ⌊n/p⌋ non-prime). "Non-prime" is not a residue condition. Sieving for
   "has a small factor" leaves out composite rough values: the parity problem again. A dimension-s Selberg sieve with
   s ≍ log X/log log X loses s^s, so at best it saves (log X)^{−k}.
- Restricting to n with n − 1 prime gains only a factor of log X.

**Conclusion.** Under RH alone, #{n ≤ x : F(n) ≤ n} ≪ x^{1/2+o(1)} appears to be the natural limit. Exponent < 1/2 is
plausible from a pair-correlation input: Montgomery's F(α) for α > 1, or a uniform Hardy–Littlewood k-tuples bound
for the triples (n − 1, ⌊n/p⌋, ⌊n/p′⌋). With all k-point correlations, Janson-type bounds would give
exp(−c√n/log²n), so only finitely many exceptions. That is the "plausible conjectures on primes" route that
Erdős–Eggleton–Selfridge mention.

### 8.2 Theorem I (exceptions cluster) and a 4th-moment reduction [paper proof, unrefereed; uses RH]

Let P = √X/4 and S(n) = #{p ∈ (P, 2P] prime, p ∤ n : ⌊n/p⌋ prime}, for n ∈ (X, 2X]. Its mean is μ ≍ √X/L².
Every such p gives a witness. The proof of Theorem H gives the second-moment bound Σ_{n∈(X,2X]}(S(n) − μ(n))² ≪ X^{3/2}L^{A}.

**Lipschitz property.** |S(n+1) − S(n)| ≤ 4. Indeed ⌊n/p⌋ changes only when p | n + 1, the condition p ∤ n changes
only when p | n or p | n + 1, and at most two primes > √X/4 divide a number ≤ 2X + 1.

**Theorem I.** Assume RH. Every exceptional n ∈ (X, 2X], i.e. F(n) ≤ n, lies in a union of O(L^{A+6}) intervals,
each of length μ/16 ≍ √X/L².
*Proof.* An exceptional n has S(n) = 0. By the Lipschitz property, S < μ/2 on the μ/16 integers nearest n.
That stretch contributes ≫ μ³ to the second moment. Hence the number of disjoint such stretches is
≪ X^{3/2}L^{A}/μ³ ≪ L^{A+6}. ∎
This fits the data: the two largest exceptions, 267,672 and 267,680, form one tight cluster
(`witness_numerics.md`).

**Reduction (all-or-nothing).** If there is even one exceptional n in (X, 2X], then
M₄ := Σ(S − μ)⁴ ≫ μ⁵ ≍ X^{5/2}L^{−10}. The trivial bound is M₄ ≪ (sup|S − μ|)²·Σ(S − μ)² ≪ X^{5/2}L^{A+O(1)}.
So **any bound M₄ ≪ X^{5/2}L^{−B}, with B large enough, would prove that F(n) > n for all large n.**
Such a bound needs averaged 4-point correlations of semiprimes (pq ≈ p′q′ ≈ p″q″ ≈ p‴q‴ near n),
with a polylog saving. RH and GRH do not supply this. Higher moments behave the same way: they give
finiteness or nothing, with no intermediate exponent. An intermediate exponent X^{1/2−θ} would follow from a local
variance bound for S at scale X^θ inside windows of length √X. That is also unknown.
(Found by a parallel proof attempt, then re-checked here. The Lipschitz constant is corrected to 4.)

### 8.3 Theorem I′: exceptions force a deficit over a whole √X-stretch [paper proof, unrefereed; uses RH for the second moment]

Notation as in §8.2: P = √X/4, S(n) = #{p ∈ (P,2P] : ∃ q prime, pq ∈ (n − p, n)}, μ ≍ √X/L², L = log X.

**Monotone-increment lemma (unconditional).** For n < n′ ≤ n + P,
  S(n′) ≤ S(n) + E₂(n, n′),  where E₂(n, n′) := #{pq ∈ [n, n′) : p ∈ (P,2P], q prime}.
*Proof.* Suppose p is counted at n′ but not at n, with witness pq ∈ (n′ − p, n′). If pq < n, then
pq ∈ (n − p, n) and p is counted at n, which is a contradiction. So pq ∈ [n, n′). The factor p is determined by the
semiprime pq, since q ≥ X/(2P) = 2√X > 2P. ∎

**Short-interval semiprime bound (unconditional).** For every interval J ⊂ (X, 3X) of length ℓ ≥ X^{1/2−1/100},
  #{pq ∈ J : p ∈ (P,2P], q prime} ≤ C·ℓ/L².
*Proof sketch.* Apply a 2-dimensional Selberg upper-bound sieve to the pairs (m, k) with m ∈ (P,2P], mk ∈ J,
sifting both m and k by the primes below z = D^{1/2}, where D = X^{1/4−1/50}. The local counts satisfy
  #{(m′,k′) : d₁d₂m′k′ ∈ J, m′ ∈ (P/d₁, 2P/d₁]} = (log 2)·ℓ/(d₁d₂) + O((X/d₁d₂)^{1/3}L),
by the van der Corput bound for Σ_{m∼M} ψ(N/m) (the divisor-problem exponent 1/3).
The remainders sum to ≪ X^{1/3}D^{2/3}L² = X^{1/2−1/75}L², which is ≪ ℓ/L³. The sieve then gives
≪ ℓ/(log D)² ≍ ℓ/L². ∎ (This uses the same machinery as Theorem F′, but in a much easier case.)

**Theorem I′.** Assume RH. There are absolute constants c, C′ such that:
(a) If F(n) ≤ n for some n ∈ (X, 2X], then S(n′) ≤ μ/2 for every n′ ∈ [n, n + c√X].
(b) The exceptions to 385(i) in (X, 2X] lie in O(L^{A+4}) intervals of length c√X.
(c) If Σ_{X<n≤2X}(S(n) − μ(n))⁴ ≤ X^{5/2}L^{−8−δ} for some δ > 0 and all large X, then F(n) > n for all large n.
*Proof.* (a) An exceptional n has S(n) = 0. Combine the two lemmas with ℓ = c√X and c ≤ μL²/(2C√X).
(b) Each such stretch contributes ≥ c√X·(μ/2)² ≍ X^{3/2}L^{−4} to the second moment, which is ≪ X^{3/2}L^{A}.
(c) One stretch contributes ≥ c√X(μ/2)⁴ ≍ X^{5/2}L^{−8} to the fourth moment. ∎

This improves §8.2. The stretch is now the full coherence length √X, instead of the Lipschitz length √X/L², and the
fourth-moment target drops from L^{−10} to L^{−8}. The data are consistent with it: around the last exceptions,
267,672 and 267,680, candidates with very few witnesses (W ≤ 4) are spread over 267,602–267,792, a span of about
190, where √267680 ≈ 517. (Those values come from `witness_numerics.md`; the data say nothing about S at a single scale.)

### 8.4 Why every absolute-value method fails, and where the parity barrier sits [analysis; the ideal case is heuristic]

Write S(n) − μ(n) = ∫_{|t|≤K} h(t) n^{it} dt with K ≍ √X, where h(t) is essentially (P·Q − main)(it)/K and P, Q are
the prime Dirichlet polynomials in p and q. Then sup_n |S − μ| ≤ ‖h‖₁, and any bound obtained from |h| alone
(Young, Hölder, large values) is controlled by ‖h‖₁ and ‖h‖₂.
- **Ideal case (heuristic).** Even if every |P(it)| and |Q(it)| took its typical size √(length/L) (a square-root
  bound, stronger than RH gives), ‖h‖₁ ≍ √X/L ≍ μ·L. The triangle inequality therefore allows |S − μ| as large as
  μL > μ, so it cannot exclude S(n) = 0. Young's inequality gives at best M₄ ≲ X‖h‖₂²‖h‖₁² ≍ X^{5/2}L^{−4},
  and the target in I′(c) is L^{−8}. **So a method that uses only |h| should not be expected to prove 385(i).** It
  needs cancellation in t at each individual n. That is the Mellin form of the parity problem in Tao's analysis.
- **Under RH** the gap is worse: sup|Q − main| ≪ √(X/P)·L² gives ‖h‖₁ ≪ √X·L^{3/2}, which is L^{3.5} short.
- **Parity-free witnesses: what they would need (corrected 2026-12-22).** An earlier version of this bullet said
  this route needs only square-root cancellation in Σ_p e(hn/p). **That was wrong**; the obstruction is structural.
  Exact form: m = n − r is a witness iff m is composite and p(m) > r. When r ≤ m^{1/3}, such an m need not be a
  semiprime: Ω(m) can take both parities, so parity does not block it. Two facts show this route is not easier.
  (i) **CRT kills small r.** If every prime ≤ R divides n, then for 2 ≤ r ≤ R some prime ℓ | r with ℓ ≤ r also
      divides n − r, so no witness has r ≤ R. This is compatible with n − 1 prime. Checked numerically for
      R ≤ 13 (`scripts/crt_check.py`). Such n ≤ 2X exist for R ≍ log X, and Rankin-type coverings push this to
      R ≍ log X·log log X·(…). So witnesses with small r cannot settle (i) for all n.
  (ii) **Sieve dimension.** To show that for every n some m ∈ [n − R, n) has p(m) > n − m, one must sieve a set of
      R consecutive integers up to level ≈ R. A lower-bound sieve needs the interval length ≥ level^{2+ε}. Even
      showing that such an interval contains one R-rough number is the Jacobsthal problem, where the best bound
      (Iwaniec, ≪ z² log² z) needs length z² for level z. With R ≤ √n and level r ≍ R, this is short by a power,
      for any amount of exponential-sum cancellation. The counting form, more rough composites than primes, is
      harder still.
  So the parity-free route reduces to a strong, counting form of the Jacobsthal conjecture (length z^{1+o(1)} for
  level z), which is a famous open problem. It is a reformulation, not an easier target.

**Status.** 385(i) is unproved. The remaining inputs, each sufficient on its own:
(1) M₄ ≤ X^{5/2}L^{−8−δ}, which needs t-cancellation, i.e. averaged 4-point correlations of semiprimes;
(2) a counting Jacobsthal-type bound, for every n, at scale R ≈ X^{1/4} (parity-free, but beyond current sieve
    methods by a power; see the corrected bullet above).

### 8.5 The hyperbola route: 385(i) as a binary prime problem, and exactly where it stops [analysis, 2026-12-22]

**Exact sufficient condition (elementary).** If for some primes p, q with p ≤ q we have pq ∈ (n − p, n), then
m = pq is a witness (p(m) = p > n − m). So 385(i) follows if, for every large x = n − 1,
  N(x) := Σ_{P<p≤2P} Λ(p) Λ(⌊x/p⌋) > 0   for some P ≤ √x/2,
apart from the O(1) primes p | n (where n − m = p). Equivalently, ⌊x/p⌋ is prime for some prime p ≍ √x.
For p ≥ n^{1/3} this is also necessary for a witness that uses p, because the cofactor must then be prime.
No additive weakening is available: F(n) ≥ n holds trivially, since n − 1 or n − 2 is even and composite.

**Literature frontier (credited; read from abstracts and the HTML of the papers, not checked line by line).**
- *Unary version, solved.* R. Li (arXiv:2308.16301, Thm 1.1) gives an asymptotic for #{n ≤ x^θ : ⌊x/n⌋ prime}
  for 435/923 < θ < 1, valid for **every** large x. Part of that range rests on a cited preprint. Here n runs
  over all integers. Our problem needs n to be prime as well. A composite n = a is no substitute: the witness
  condition becomes p(a) > x − a⌊x/a⌋, which forces the residue to be small, and that brings back the Jacobsthal
  wall of §8.4.
- *Binary analogue for Piatetski-Shapiro.* Put c := (1−θ)/θ. On p ≍ x^θ the map p ↦ x/p has the shape of
  p ↦ p^c, so the case θ < 1/2 corresponds to c > 1 and the values are spaced more than 1 apart.
  - The hybrid problem "p and ⌊p^c⌋ both prime" is known for c < 5/6 (Balog; as cited by Long–Li–Zhang,
    arXiv:2610.15140). There c < 1, each value comes from many p, and the problem splits into two unary ones.
  - For c slightly above 1, only "⌊p^c⌋ has at most 5 prime factors" is known (R. Li, arXiv:2505.09634, for
    1 < c < 1/0.9985).
  - Our problem lies in this open regime. It is not formally implied by it.

**The barrier is exactly one logarithm.**
- *Setup.* Write N(x) as a short-interval count of Λ_P ⋆ Λ_Q over (x − H, x], with H = P and Q ≍ x/P. Apply
  Perron's formula with the mean-value theorem, ∫_{|t|≤T}|A|² ≪ (T+P)Σ|a_p|². Here T ≍ x/H ≍ Q, and A, B are
  the prime polynomials of lengths P and Q.
- *Error.* At most (H/√x)·T·L ≍ √x·L.
- *Main term.* ≍ H ≍ √x/4.
- *Gap.* A factor ≍ L, as in the circle-method treatment of twin primes or Goldbach. The other choices are worse:
  - RH sup-bounds (|B(½+it)| ≪ L³) lose L⁶;
  - three-factor witnesses lose a power;
  - restricting the residue r loses a power.
- *What closing it needs.* Cauchy–Schwarz is sharp up to a constant when the two polynomials are independent
  (E|A||B| = (π/4)·(E|A|²E|B|²)^{1/2} in the Gaussian model). So closing the gap needs oscillation in t, a
  parity-breaking input. This is the same wall as the t-cancellation needed for M₄ in §8.2–8.4.

**Why the standard Type II tool, dispersion, collapses here.**
- *The Type II sum.* Split q = ab with a, b ≍ x^{1/4}. The Type II sum is Σ α_a β_b θ(ab), where
  θ(k) = Σ_p Λ(p)·1[⌊x/p⌋ = k] is a prime indicator on an interval of length x/k² ≍ 1/16.
- *After Cauchy–Schwarz.* The resulting sum Σ_a θ(ab₁)θ(ab₂) is again a binary floor-prime correlation. Both
  primes are pinned to unit-length intervals, so no long smooth variable remains.
- *Contrast.* In Bombieri–Friedlander–Iwaniec, a long smooth variable survives the differencing. Here it does not.
- *Conclusion.* The pinning, intervals of length below 1 in both directions, is the c > 1 phenomenon. It is the
  structural reason this route is open.

**Updated status.** Every route found so far needs one of:
(1) t-cancellation (M₄, or the one-log gap above), or
(2) a counting Jacobsthal bound.
The most concrete single target is now:
  **for every large x there is a prime p ≍ √x with ⌊x/p⌋ prime,**
a hyperbolic analogue of the open c > 1 hybrid Piatetski-Shapiro problem. A Type II estimate for θ(ab) at
a, b ≍ x^{1/4}, saving a single log, would suffice.

### 8.6 Type II for θ(ab): a matrix-norm form, numerics, and what remains [analysis + numerics, 2026-12-22]

**Setup.**
- Notation from §8.5: P = √x/4, θ(k) = Σ_{p∈(P,2P], ⌊x/p⌋=k} log p, and m(k) = #{n ∈ (P,2P] : ⌊x/n⌋ = k}.
  m is the model in which Λ is replaced by its mean 1.
- Define the matrix M_{A,B}[a,b] := θ(ab) − m(ab) for a ∈ [A,2A), b ∈ [B,2B), with AB ≍ √x.
- The Type II estimate needed for N(x) > 0 is
  |Σ_{a,b} α_a β_b (θ − m)(ab)| ≪ AB·mean(m)·L^{−C}   for all |α_a|, |β_b| ≤ 1.
- Since |Σ α β M| ≤ ‖α‖₂‖β‖₂‖M‖_op, it suffices that ‖M_{A,B}‖_op ≪ √(AB)·mean(m)·L^{−C}.
- With Vaughan's identity at U = V = x^δ this is needed only for A ∈ [x^δ, x^{1/4}] (by symmetry). The Type I
  input is then the distribution of ⌊x/p⌋ in progressions mod d ≤ x^{2δ}. That reduces to exponential sums
  Σ_p Λ(p) e(hx/(dp)) of the kind in Li's Lemma 2.1, and is plausible for small δ, but **not checked**.

**Numerics** (`scripts/typeII_opnorm.py`, exact SVD). In the table:
- "control" is ‖M‖ with M's nonzero entries randomly permuted.
- "needed" is √(#a·#b)·mean(m); the target is ‖M‖/needed ≪ L^{−C}.

| x | A × B | ‖M‖ | control | ‖M‖/control | ‖M‖/needed |
|---|---|---|---|---|---|
| 10¹⁰ | 316 × 317 | 38.8 | 41.6 | 0.93 | 1.21 |
| 10¹² | 1000 × 1000 | 74.6 | 78.3 | 0.95 | 0.77 |
| 10¹³ | 1778 × 1779 | 102.5 | 107.0 | 0.96 | 0.59 |
| 10¹⁴ | 3162 × 3163 | 141.8 | 148.5 | 0.95 | 0.46 |
| 10¹² | 30 × 33334 | 227.8 | 258.2 | 0.88 | 2.39 |
| 10¹⁴ | 300 × 33334 | 263.8 | 287.3 | 0.92 | 0.86 |

What the table shows:
- ‖M‖ sits at, or slightly below, the random-matrix value σ(√#a + √#b), and the top singular values are flat.
  There is no structured direction.
- In the balanced case ‖M‖/needed falls roughly like x^{−1/8}·√L, which is the random prediction.
- So the Type II estimate appears **true with a power saving**. The obstruction is in proving it, not in the
  statement.

**Proof routes, stress-tested.**
1. *Cauchy–Schwarz in t (frame bound).* Loses √L.
2. *Moment method, ‖M‖⁴ ≤ tr((MM*)²) = Σ_{a₁,a₂} |C(a₁,a₂)|², where C(a₁,a₂) := Σ_b θ'(a₁b)θ'(a₂b).*
   The random model gives tr ≍ N³L², against a target of N⁴L^{−C} (N = √(AB)), so there is a slack of
   N/L^{O(1)}. Split the pairs:
   - (a) *Diagonal* a₁ = a₂. Contributes ≍ N³L². Fine.
   - (b) *Pairs with small reduced ratio* a₁/a₂ = u/v, u, v ≤ L^{C'}. For such a pair, C is a twin-prime-type
     correlation, parity-hard on its own. But these pairs make up only an O(L^{2C'}/A) fraction of all pairs.
     Bounded trivially, they contribute ≪ A·B²·L^{O(1)}, which is ≪ A²B²L^{−C} once A ≥ x^δ.
     **So parity does not obstruct the moment route directly** (heuristic count, to be made rigorous).
   - (c) *Generic pairs.* Each needs C(a₁,a₂) small on mean square. That is an asymptotic, with log-power
     saving, for 4-fold correlations of primes on "floor-rectangles" ⌊x/p₁⌋⌊x/p₄⌋ = ⌊x/p₂⌋⌊x/p₃⌋, with four
     free smooth integer variables. This is a *quaternary* problem with ≍ x-fold averaging, a much more
     averaged target than the original binary sum over ≍ √x primes.
     - With absolute values it still fails by logs, even if each twisted prime sum
       G_h(t) = Σ_{n∼P} (Λ(n) − 1) n^{−it} e(hx/n) has square-root cancellation.
     - A Vinogradov-style minor-arc bound, sup |G_h(t)| ≪ P/L^C away from the major arcs, would suffice. It
       holds for h = 0 and |t| ≤ P^{5/12−ε} unconditionally (Huxley density plus the Vinogradov–Korobov region),
       and for |t| ≲ P under RH.
     - It fails where the stationary-phase window of G_h(t) shrinks to length O(1), at |t| + 32|h|P ≍ P². There
       the primes are pinned again.
3. *Decomposing p via Vaughan.* Given k = ab, p lies in an interval of length about 1/16, so no factor of p can
   be a long smooth variable. This would need saving beyond square root. Dead.

**Status.** 385(i) is unproved. The sharpest target is now the generic-pair case (c): a log-power saving in the
4-point correlations of primes on floor-rectangles. Concretely, this is minor-arc control of G_h(t) in the
pinned range |t| + 32|h|P ≍ P², or a way around that range. The numerics say the statement is true by a wide
margin; no proof is known.

### 8.7 Audit of §8.6 and the sharpened target [numerics + analysis, 2026-12-22]

**Numerical audit of the moment route** (`scripts/fourcycle_split.py`). We split
tr((MM*)²) = Σ_{a₁,a₂} C(a₁,a₂)² three ways:
- diagonal, a₁ = a₂;
- small-ratio pairs, a₁/a₂ = u/v with max(u,v) ≤ 10;
- generic pairs, everything else.

| x | A = B | diagonal | small-ratio: share of pairs → share of trace | generic | trace / shuffled |
|---|---|---|---|---|---|
| 10¹² | 1000 | 0.524 (shuffled 0.525) | 0.0029 → 0.0010 | 0.475 (0.474) | 0.93 |
| 10¹⁴ | 3162 | 0.509 (0.511) | 0.0009 → 0.0002 | 0.490 (0.489) | 0.92 |

This supports §8.6(a) and (b):
- the diagonal is about half of the trace;
- the parity-type small-ratio pairs carry even less than their share of the pairs, so they are negligible;
- the generic pairs behave exactly like the shuffled control.

**The obstruction, located more precisely** (heuristic analysis; nothing here is proved).
1. *Exact identity.* tr((MM*)²) = Σ_{k₁k₄=k₂k₃} w(k)·θ'(k₁)θ'(k₂)θ'(k₃)θ'(k₄), where w counts the
   factorizations k₁ = a₁b, k₂ = a₂b, k₃ = a₁b', k₄ = a₂b' in the ranges. So the target is a **weighted
   multiplicative energy of θ' = θ − m**. In words: the multiplicative energy of the floor-image of the primes,
   {⌊x/p⌋ : p ≍ √x}, should equal that of the floor-image of all integers, up to a relative error L^{−C}.
   Without the floors, unique factorization would leave only the diagonal. All off-diagonal energy comes from
   prime quadruples with p₁p₄ − p₂p₃ = h, |h| ≲ P/16, whose floors happen to coincide.
2. *Smooth part: looks fine under RH.* Average the coincidence condition over the fractional parts {x/p_i}.
   What remains is a sum of Π(Λ − 1) over near-rectangles |n₁n₄ − n₂n₃| ≲ P/16, weighted by about 1/K. In
   Mellin form this is ∫_{|t|≲P} |E(t)|⁴ dt/(2T·K), with E(t) = Σ_{n∼P} (Λ(n) − 1) n^{−1/2−it}. RH gives
   sup |E| ≪ L², and with ∫|E|² ≪ T·L this is ≪ P·L⁵, against a target ≍ P²L^{−C}. So the smooth part
   carries no obstruction.
3. *Coincidence part: this is the whole obstruction.* The fluctuation of the floor-coincidence condition in the
   fractional parts {x/p_i} has frequencies up to about K. Expanded, it needs log-power cancellation in sums
   Σ_p e(h·x/p)·(…) with h up to about K, which is the pinned range of §8.6.
   - The large sieve over h shows these sums are square-root small *on average over h*.
   - The coupling inside the energy (the frequency attached to one prime involves another prime's floor)
     prevents using that average directly.
4. *Audit note: additive twists are not controlled by RH.* Γ(ξ) := Σ_{n∼P} (Λ(n) − 1)e(ξx/n) has, under RH,
   about 8ξPL zero-terms of size ≍ ξ^{−1/2}. Absolute values give only ≪ √ξ·P·L, which is trivial for
   ξ ≫ L^{−2}. So any route through additive Fourier analysis of the floor sequence hits the same wall. RH helps
   only with multiplicative twists n^{it}.

**Sharpened target.**
- *Statement.* Show that the multiplicative energy of θ' (weighted as in point 1) is ≪ (AB)²·mean(m)⁴·L^{−C}
  for A ∈ [x^δ, x^{1/4}].
- *What suffices.* Point 2 handles the smooth part under RH. What remains is decoupling the floor-coincidence
  condition well enough to use the large-sieve average over h.
- *How much is needed.* The numerics show the truth is smaller than the target by a factor of about
  N/L^{O(1)}, so only a log-power saving over the trivial bound is required.
- *Status.* This is the most concentrated form of the 385(i) obstruction found so far. 385(i) is unproved.

### 8.8 Attacking the decoupling: every route closes onto one statement (★) [analysis, 2026-12-22]

We tried three ways to decouple the floor-coincidence part of §8.7. Each one reduces to the same t-integral.

**Route 1: Bessel / large sieve over dilates.**
- *Reduction.* By Cauchy–Schwarz over b, Type II reduces to Σ_{b∼B} |⟨Θ', D_b α̃⟩|², where Θ' is the additive
  Fourier transform of θ' and D_b α̃(ξ) = α̃(bξ).
- *Gram matrix.* The dilates are almost orthogonal: the Gram entries vanish unless b/b' has a small reduced
  form, and ‖Gram‖ ≪ A·τ(b)·L.
- *Result.* Bessel gives Type II ≪ L·(main term). It recovers the trivial bound, up to √τ, and misses the
  needed L^{−C} by L^{C+1}. That is sharp for Bessel. The truth would follow from Θ' having small projection
  onto the span of the dilates. But that span is exactly the set of bilinear sequences α ⋆ c, so the
  statement is Type II again.

**Route 2: un-pinning by regrouping.**
- *Idea.* In Σ α_a c_b Λ'(n)·1[abn ∈ (x − n, x]], every single variable is pinned. The pair m = an is not:
  its interval has length P/b ≫ 1. That turns the problem into a genuine Type II sum in (b, m) over short
  intervals.
- *Result.* By Mellin it becomes
    (P/√x)·∫_{|t|≤16P} α̃(t) c̃(t) E(t) x^{it} dt,   with E(t) = Σ_{n∼P} (Λ(n) − 1) n^{−1/2−it}.
  - The RH sup bound on E loses L^{C+2}.
  - Plain or |E|-weighted Cauchy–Schwarz loses L^{C+1/2}.
  - Choosing α, c concentrated near a single height t₀ is harmless (≪ L√P).
  The danger is spread-out α, c, and against those only phase cancellation helps.

**Route 3: zeros.**
- *Idea.* Under RH, E(t) ≈ Σ_γ P^{iγ}c(γ − t), so the integral becomes Σ_k (α⋆c)(k)k^{−1/2} Σ_{|γ|≤16P} (x/k)^{iγ}.
- *Landau–Gonek.* At y = x/k ≍ P and T = 16P, its main term (T/2π)Λ(y)/√y and its error term O(√y·L·log log y)
  are of the same size, so this route is **borderline**. It would close with a uniform Landau–Gonek error
  ≪ √y·L^{−C−1} along the family y = x/k.
- *Why Montgomery's theorem is not enough.* His pair-correlation theorem (under RH, α = log P/log T ≈ 1 − o(1),
  inside his proven range) controls only the mean square ∫|Σ_γ y^{iγ}K(t − γ)|² dt. Under Cauchy–Schwarz that
  recovers ∫|E|², and the phase x^{it} is lost.

**Conclusion.**
- *The common statement.* All routes in §8.2–8.8 (fourth moment, hyperbola Type II, operator norm, multiplicative
  energy, decoupling) reduce to:
  (★) |∫_{|t|≤16P} α̃(t) β̃(t) E(t) x^{it} dt| ≪ P·L^{−C} for all |α_a|, |β_b| ≤ 1 with a ∼ A, b ∼ B,
      AB ≍ 16P, A ∈ [x^δ, x^{1/4}].
- *What is known about (★).*
  - Numerically it holds with a power saving (§8.6).
  - Every argument that does not use the phase x^{it} jointly with α̃β̃ falls short by √L·L^C.
  - It is beyond RH, and beyond Montgomery's pair-correlation theorem in its proven range.
- *Why this is the right place for the problem.* (★) is a log-saving Type II estimate for Dirichlet polynomials
  at T ≍ length, and it is where the parity phenomenon of 385(i) lives. A proof of (★), even under a named
  hypothesis on zeros, would give 385(i). The most natural candidate hypothesis is a uniform Landau–Gonek
  error term along the family y = x/k, as in Route 3.

**Status.** 385(i) is unproved. (★) is the single remaining input.

### 8.9 New structures tried, and the literature on the reformulation [analysis, 2026-12-22]

**The clean equivalent.** Write N = n − 1. Up to the small-p witnesses (which the CRT construction of §8.4
neutralises), n is good iff the set {⌊N/p⌋ : p prime, p ≤ √N} contains a prime that is ≥ p. A sufficient
condition is that every window (N − √N/2, N] contains a *balanced* semiprime pq with p, q ∈ (√N/2, 2√N).

**Literature on that sufficient condition** (from search abstracts only; not checked line by line):
- M. M. Ross (2026, Zenodo 23021154) treats "every interval of length about √x contains an exact semiprime" as
  an open worst-case gap problem and attributes the difficulty to the parity barrier. That agrees with our
  §8.4–8.8.
- A. Henriksson, "Balanced semiprimes in short intervals and Erdős problem 462" (Palomar Registry entry
  PALOMAR-2026-12-04-000094, 4 Dec 2026; paper "…under the Riemann hypothesis", Zenodo 24422158; reported on
  MathWorld's Semiprime page). **Abstract checked; proof not checked.**
  - *Statement.* For x ≥ 9.6·10³⁷, the interval (x, x + 384√x(log x)²) contains ≥ (14/3)√x semiprimes pq with
    √x/2 < q < √x < p < 3√x.
  - *Hypotheses.* The proof uses a local mean-square estimate together with RH, imported from Alpöge's
    Lean-formalized proof.
  - *Relevance.* This is the best known result in the direction of 385(i), and it falls short by a factor of
    about 768·L² in window length: 385(i) needs (N − √N/2, N].
  - *Why the gap matches our analysis.* A mean-square method (Cauchy–Schwarz in t, losing the phase x^{it})
    loses exactly the logarithms that §8.8 identifies. Closing the gap is exactly (★).
  - *Credit.* Our §8.8 analysis is independent of this paper and does not use it.

**New structures tested.**
1. *Witnesses with three prime factors.* These survive a Liouville-parity conspiracy: if λ ≡ −1 on rough numbers
   near n, semiprimes vanish but the three-factor numbers do not. But they need windows below n^{1/3}. The
   Dirichlet-polynomial error there is ≍ √x·L^{O(1)} against a main term ≍ x^{1/3}/L³, a power short. Mixing
   two- and three-factor witnesses does not help: at the scale √x where the semiprimes live, the three-factor
   ones are absent.
2. *Witnesses m = p·k with p ≈ x^{1/3} and k p-rough with Ω(k) ≤ 2.* This condition is not parity-sensitive. But
   it requires a level of distribution of about x^{2/3} for a family of only x^{1/3} elements. That is the
   family-size wall again (sift level ≈ family size, s ≈ 1).
3. *Structure of the survivors* (n even, n − 1 prime, few semiprimes nearby). In the parity-conspiracy model,
   every one of these properties holds with positive frequency. So they cannot by themselves exclude a bad n.
   (Heuristic.)
4. *Longer stretches.* Theorem I′ forces a deficit only over stretches of length ≍ √X, because the semiprime
   count over [n, n + h) grows linearly in h. Averaged results over x^{1/2+δ}-stretches, which are provable,
   therefore never come into play.

**Conclusion.**
- *Same wall in every variant.* Every variant we tested is either a power short (three factors, small p, long
  stretches) or meets the same wall as (★) (balanced semiprimes in √x-windows, with known results L² short).
- *What a breakthrough needs.* A genuinely parity-breaking input for balanced semiprimes in √x-windows, i.e.
  (★). We found no further reduction that avoids it.
- *Status.* 385(i) is unproved.

### 8.10 Henriksson's proof, read in full: a "box" method, with no phase information [analysis, 2026-12-22]

We read the Zenodo PDF (v3, 21 Nov 2026, extracted locally). Below, N = √x, L = log N, and θ(y) = Σ_{p≤y} log p.

**The method.**
- *Analytic input.* The only analytic input is the RH mean-square estimate of Chirre–Hagen (Thm 3):
    ∫₁^Y |θ((1+δ)v) − θ(v) − δv|² dv ≤ 2.5571·δY²·log²(2.0001/δ).
  This is a Selberg-type estimate, explicit.
- *Choosing the intervals.* Take δ = 512L²/N, so each factor interval (v, (1+δ)v] has length h = δv ≍ L².
- *Exceptional starts.* By Chebyshev's inequality, the starts v where θ((1+δ)v) − θ(v) < δv/2 have measure
  ≤ N/24 in both I = [3N/2, 2N] and J = [N/2, 2N/3].
- *Good starts.* So a set of t ∈ I of measure ≥ 7N/24 is good for both t and x/t, i.e. both intervals are
  prime-rich.
- *Counting.* Integrate A(t)A(x/t) over the good t, where A counts primes in (t, (1+δ)t]. Each product pq is
  counted on a set of t of length ≤ 2δN. This gives ≥ (14/3)N distinct pq in (x, x + 3δx], and 3δx = 384√x(log x)².
  We checked this arithmetic.

**What the method does not use.** Phase information. Each factor is controlled separately, in mean square, and the
two "good" sets are intersected by measure alone. No cancellation is used in any correlation between the two
factors.

**Where the L² comes from, and the floor of this approach.**
- *Floor under RH.* Under RH, the mean square gives prime-count error ≈ √h·L for a typical interval of length h.
  The intervals are typically prime-rich iff h ≫ L². This is Selberg's classical barrier; it costs L² for every
  box method under RH.
- *Floor under pair correlation.* Under the pair-correlation conjecture, via the Goldston–Montgomery equivalence
  (variance ≈ h·log(Y/h)), the threshold drops to h ≫ L^{1+ε}. That gives a window √x·L^{1+ε}. This is heuristic
  and not checked in detail.
- *Hard floor below h ≍ L.* Below h ≍ L, a typical box interval contains no prime. The good sets then have
  measure o(N), and intersecting them by measure fails.
- *What is left below that floor.* Below h ≍ L one must show that A(t) and A(x/t) are positive simultaneously,
  more often than independence-by-measure allows. That is the correlation ∫A(t)A(x/t)dt as a genuine correlation.
  At h ≍ 1 (the 385(i) window √x/2) it is exactly the hyperbola sum N(x) of §8.5 and the inequality (★).

**Conclusion.**
- *Same barrier.* Henriksson's argument confirms the picture of §8.5–8.9.
- *Within box methods.* Box methods can reach √x·L^{1+ε} at best (conditionally), never √x.
- *What closing 385(i) needs.* Phase or correlation input between the two factors, i.e. (★).
- *What the paper does not offer.* No step of the paper supplies or suggests such input.
- *Status.* 385(i) is unproved.

### 8.11 Literature search on (★) [2026-12-22; abstracts and theorem statements read, proofs not checked]

**Floor-function sets** (the closest object to N(x) = Σ_p Λ(p)Λ(⌊x/p⌋)).
- *Heyman (arXiv:2111.00408).* #{n ≤ x : ⌊x/n⌋ prime} = Cx + O(√x), with C = Σ_p 1/(p(p+1)).
- *Ma–Wu (arXiv:2112.12426).*
  - The same count with error O(x^{9/19+ε}).
  - The number of primes in {⌊x/n⌋} equals Li_S(x) + O(√x·exp(−c(log x)^{3/5}…)).
  - The prime-value results for ⌊x/n⌋ go down to x^{9/19+ε} (Liu–Wu–Yang) and x^{435/923+ε} (R. Li, arXiv:2308.16301).
- *Heyman–Miraj (arXiv:2309.16072).* Only the order of magnitude of |{⌊X/p⌋ : p prime}|, namely ≍ (X/log X)^{1/2}.
- *What is missing.* None of these restricts n to primes, or counts pairs (p, ⌊x/p⌋) with both prime. **No result of the form (★) was found.**

**Primes and products of two primes in short intervals.**
- *Under RH.*
  - Prime gaps ≤ (22/25)√p·log p (Carneiro–Milinovich–Soundararajan).
  - Visser (arXiv:2610.27830): effective x^{1/2+1/40} intervals.
  - Henriksson (§8.10): balanced semiprimes in √x·(log x)² windows.
  - Nothing found beats the Selberg/mean-square barrier for products of two primes in all intervals of length ≍ √x.
- *Almost all intervals (unconditional).*
  - Matomäki: P₂ in almost all (x − h·log X, x] with h → ∞.
  - Teräväinen: (log X)^{3.51}.
  - Matomäki–Radziwiłł–Shao–Tao–Teräväinen: higher uniformity for H ≥ X^{1/3+ε}.
  - These are all "almost all" results, so they cannot give "every n".
- *Every interval.* Wu (via Chen's switching method): (x − x^{101/232}, x] contains a P₂ for large x (101/232 ≈ 0.4353). **Does this give 385(i)?**
  - *Requirement.* The witness m must satisfy p(m) > n − m. A P₂ in a window of length h = x^{0.435} is a witness only if its least prime factor exceeds its distance to n.
  - *What the method gives.* Chen–Wu sieves give P₂ = p₁p₂ with p₁ ≥ x^{c} for a small c. Guaranteeing p₁ > h means sifting an interval of length h by primes up to z ≥ h, i.e. sieve dimension 1 with s = log D/log z ≤ 1 (the family-size wall of §8.4/8.9).
  - *Answer.* **No**, this does not give 385(i). (Heuristic reason; we did not check Wu's paper for the size of p₁.)

**Conclusion.** The literature has no estimate of type (★) and no "every interval" result for balanced semiprimes in windows ≲ √x·L². Our reduction of 385(i) to (★) appears to be new, and so does the identification of (★) as the single missing input, as far as this search reached. 385(i) is unproved.

### 8.12 Calibrating (★): how hard is it? [heuristic analysis, 2026-12-22]

**1. The analogue with one zero is Legendre-type.**
- *Reformulation.* By the explicit formula with smooth dyadic weights at height T ≍ √x, the integral in (★) becomes a
  sum over pairs of zeros:
    Σ_{|γ−γ'|≲1} x^{i(γ+γ')/2}·(P/Q)^{i(γ−γ')/2}·W(γ − γ').
  This is a 2-level correlation, with relative-difference frequency ≈ log(P/Q)/log T and an *oscillating centre*
  x^{iγ̄} of frequency log x/log T ≈ 2.
- *The single-zero analogue.* Σ_γ x^{iγ}h(γ/T) at T ≍ √x is, by Landau's formula with smooth weights, exactly
  √x × (normalised prime count in a √x-window at x). A saving of L there is "a prime in every interval of
  length ≍ √x", which is open even under RH: the best known window is √x·log x (Carneiro–Milinovich–Soundararajan).
- *Known theory does not reach this range.* Rudnick–Sarnak n-level results need Fourier support Σ|ξᵢ| < 2.
  Montgomery's pair-correlation theorem reaches |α| ≤ 1 and gives no information on oscillating centres.
- *So.* (★) is the balanced-semiprime analogue of Legendre-type short-interval problems. Its extra bilinear
  structure is the only extra lever, and §8.6–8.8 found no way to exploit it.

**2. No standard one-dimensional prime hypothesis evidently implies 385(i).**
- *Box arguments.* Any box argument (p ∈ (t, t+h], q ∈ (x/t − h', x/t]) produces windows ≳ (h + h')·√x. A window of
  √x/2 forces h, h' < 1, i.e. primes in intervals of length < 1.
- *Hyperbola arguments.* As p runs over the primes in (t, t+h], the values ⌊x/p⌋ form a sparse, deterministic
  set of about h/L integers spread over an interval of length ≈ 16h. Short-interval hypotheses (Cramér gaps,
  uniform PNT in intervals of length L^A) say nothing about primes in such a set.
- *So.* 385(i) appears to need genuinely two-dimensional uniformity of the primes along hyperbolas: GUE- or
  random-model-level information, not one-dimensional information. (We did not find a reference that addresses
  this either way.)

**3. Search on zero statistics (Dec 2026).**
- Montgomery's pair-correlation conjecture remains unproved for α > 1 (Goldston–Lee–Schettler–Suriajaya 2026 work
  *assumes* it).
- So no known zero-statistics theorem reaches the range (★) needs.

**Status.** 385(i) is unproved. Our assessment, with honest uncertainty, is that (★) is at least as deep as
Legendre-type short-interval problems under RH. This explains why every method in §8 stops one or two logs short.
