# Erdős 385: testing Tao's "repulsion" idea [numerical experiment]

**Idea** (Tao, 2024 blog, final paragraph): a bad n (F(n) ≤ n) might be impossible if *failing* to have a semiprime
witness at one scale forces a witness at another scale ("repulsion").

**Exact reformulation used.** Let n be even with n − 1 prime; these are the only candidates for bad n.
For a prime p ≤ √n with p ∤ n, put k = ⌊n/p⌋ and r = n mod p. Then m = pk < n is a witness, meaning
m + minFac(m) > n, iff every prime factor of k exceeds r (and k ≥ p). So n is bad iff there is no witness at any p.

**Test.** For every candidate n in [2·10^7, 2.4·10^7] (236,515 of them), let W_j(n) be the number of witnesses p in the
dyadic range (2^j, 2^{j+1}]. Compare P(W_a = 0 and W_b = 0) with P(W_a = 0)·P(W_b = 0).
Repulsion would make the ratio < 1. Script: `scripts/repulsion.py`.

**Result.** For all well-sampled pairs of scales, the ratio is **between 1.00 and 1.22, typically 1.03–1.10**. It stays
1.00–1.10 within each residue class n mod 210. So failures at different scales are mildly *positively* correlated:
attraction, not repulsion.

**Conclusion (honest).** In this range the data gives no support to a repulsion mechanism. If anything, bad scales
cluster slightly. This matches Tao's skepticism. A proof of 385(i) via repulsion would have to find an effect
that is invisible here. We record this as a negative result, to save others the effort.
