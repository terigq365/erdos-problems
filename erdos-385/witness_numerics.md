# Erdős 385 — numerics on the witness count W(n)

Scripts: `scripts/witness_dist.py` (computes W; checked against a brute-force implementation of the definition for the first 300 candidates), `scripts/witness_analyze.py`, `scripts/witness_predict.py`. Data: `w_*.npz`. Candidates are n even with n−1 prime. Witness: p ≤ √n, p ∤ n, k=⌊n/p⌋ ≥ p, and every prime factor of k is > r = n mod p.
A window means the first `cnt` candidates ≥ N. Note: the 1e6 window with 2·10^5 candidates runs up to 3.9·10^6, so μ drifts across it and its variance is inflated.

## 1. Distribution of W in windows

| N | cnt | μ | Var | Var/μ | Var/μ² | min | q(1e-4) | z_min=(min−μ)/σ |
|---|---|---|---|---|---|---|---|---|
| 3e5 | 5e4 | 19.2 | 20.2 | 1.05 | .055 | 5 | 5 | −3.2 |
| 1e6 | 2e5 | 31.3 | 42.4 | (1.35 drift) | .043 | 8 | 11 | −3.6 |
| 3e6 | 5e4 | 35.7 | 29.7 | 0.83 | .023 | 16 | 19 | −3.6 |
| 1e7 | 2e5 | 56.3 | 47.4 | 0.84 | .015 | 29 | 33 | −4.0 |
| 3e7 | 5e4 | 80.5 | 65.9 | 0.82 | .010 | 48 | 52 | −4.0 |
| 1e8 | 2e5 | 127.7 | 104.3 | 0.82 | .0064 | 86 | 92 | −4.1 |
| 3e8 | 5e4 | 193.2 | 159.1 | 0.82 | .0043 | 148 | 150 | −3.6 |
| 1e9 | 2e5 | 311.8 | 248.1 | 0.80 | .0026 | 249 | 254 | −4.0 |
| 3e9 | 5e4 | 483.2 | 348.2 | 0.72 | .0015 | 415 | 420 | −3.7 |
| 1e10 | 2e4 | 788.7 | 484.4 | 0.61 | .0008 | 719 | 723 | −3.2 |

The mean fits μ(n) ≈ 4.3·√n / log²n very well (the constant stays between 4.18 and 4.39 from 10^5 to 10^10). W is **underdispersed**: within a window, Var/μ ≈ 0.8, and in local bins of 2000 candidates it is 0.78. It is not overdispersed.

Lower tail, empirical P(W ≤ t) against the models (window 1e8, μ=127.7):

| t | empirical | Poisson(μ) | Normal(μ, Var) | Chebyshev Var/(μ−t)² |
|---|---|---|---|---|
| 76 | 0 | 5.2e-7 | 2.7e-7 | 0.039 |
| 89 | 4.0e-5 | 1.9e-4 | 9.2e-5 | 0.070 |
| 102 | 6.0e-3 | 1.1e-2 | 6.8e-3 | 0.16 |

At 10^9 the figures for t=249 are 5e-6 (empirical), 1.3e-4 (Poisson) and 3.8e-5 (Normal). The empirical tail is at or below the Gaussian with the observed variance, and it is lighter than Poisson. The minimum of each window sits at the Gaussian extreme expected for its sample size (z ≈ −3.2 to −4.1). The second-moment bound Var/μ² is weaker by many orders of magnitude.

## 2. Growth of the minimum and the quantile
- min W over windows from 3e6 to 1e10: ≈ 0.013·n^0.476. Using only n ≥ 1e8: n^0.460.
- 0.01% quantile: ≈ 0.020·n^0.456. Using only n ≥ 1e8: n^0.449.
- min/μ grows from 0.52 (1e7) to 0.67 (1e8), 0.80 (1e9) and 0.91 (1e10). The minimum tracks μ ≈ √n/log²n minus O(√μ). The fitted exponents below ½ come from the log² factor; the minimum is not separating from the mean.
(Caveat: the windows have different sizes, and a smaller window gives a shallower minimum.)

## 3. Full enumeration and the predicted number of n with W(n)=0
All 700,000 candidates up to 1.057·10^7 were computed.
- There are 102 candidates with W=0. Apart from two, all are ≤ 8742. The two exceptions are **267672 and 267680**: an isolated cluster, with W ≤ 4 also at 267602, 267678 and 267722–267792. No W=0 occurs in (267680, 1.057·10^7]. Above 10^6 the minimum W is ≥ 8, and in fact W ≤ 2 never occurs above 10^6.
- Calibration against a local Poisson model with μ taken per 2000-candidate bin, summed over all candidates ≤ 1.06e7:

| t | observed #W≤t | Poisson | Normal(0.82μ) | Chebyshev |
|---|---|---|---|---|
| 0 | 102 | 57.6 | 10.5 | 17365 |
| 1 | 343 | 284 | 83 | 19198 |
| 3 | 1327 | 1486 | 1019 | 24453 |
| 8 | 8452 | 8960 | 7397 | 46439 |

The Poisson model reproduces the counts for t ≥ 1 to within about 15%. For n > 10^5 it predicts 0.12 zeros against 2 observed. This excess comes from local clustering: nearby n share the same p, k and r structure, so deep dips arrive in correlated bunches. Even so, the cluster at 267672 is the only one, and there is none after it.
- Extrapolation with μ(n)=4.3√n/log²n and candidate density 1/log n:
  - Expected number of zeros in (10^7, ∞): Poisson gives 6·10^-19; the Gaussian with Var=0.82μ gives effectively 0.
  - The Chebyshev/second-moment bound, Σ 0.82/μ, gives 6.3·10^4 up to 10^8, 8·10^5 up to 10^10 and 10^7 up to 10^12. That is ≍ √x·log x, so it diverges.

**Conclusion.** The empirical lower tail behaves like exp(−c·μ) with c ≳ 1/(2·0.8), which is Gaussian/Poisson-like. It is nowhere near Var/μ². The predicted count of n with F(n) ≤ n (taking that to mean W=0) is therefore **finite**. All observed cases are ≤ 267680, and the expected number beyond 10^7 is below 10^-18. A plain second-moment argument cannot reach this: it would only show that the exceptions up to x number O(√x·log x), i.e. density zero. Proving finiteness needs an exponential tail bound, which requires higher moments or a concentration inequality. The underdispersion (Var/μ ≈ 0.8 < 1) suggests negative correlation between witnesses, which may help with that.
