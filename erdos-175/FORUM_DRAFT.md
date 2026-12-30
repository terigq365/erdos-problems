# Draft comment for erdosproblems.com/forum/discuss/175 (for Vemir to post; not posted)

An improvement on the Erdős–Kolesnik exponent, with a proof sketch. The full write-up (Theorem 4) is in
https://github.com/terigq365/erdos-problems/blob/main/erdos-377/small-primes/paper/least_prime_factor.tex
and in `erdos-175/LARGE_VALUATION.md`. It has not been refereed, and I would welcome checking.

**Claim.** For all large $n$, $\max_p v_p\binom{2n}{n} \gg (\log n/\log\log n)^{1/3}$.
This improves $(\log n)^{1/4-o(1)}$ (Erdős–Kolesnik, Discrete Math. 200 (1999)).

**Idea.** By Legendre's formula, $v_p\binom{2n}{n} = \#\{j\ge1 : \{n/p^j\}\ge 1/2\}$. Take $\log Y \asymp (\log n)^{2/3}(\log\log n)^{1/3}$.
For each digit position $j \le L-2$, where $L \approx \log n/\log Y$, show that $\{n/p^j\}$ is equidistributed over the primes $p \in (Y,2Y]$.
Then the average of $v_p$ over these primes is $\ge (1/2-o(1))L$.

The equidistribution needs $\sum_{Y<m\le 2Y}\Lambda(m)e(hn m^{-j}) \ll Y^{1-c/L^2}$. This follows from Vaughan's identity together with
Vinogradov's estimate (in the form of Tao's 254A Notes 5, Thm 2(ii)). All the phases are monomials $Bc^{-j}$, and
the Weyl differencing in the Type II sums keeps the phase a monomial. The exponent $1/3$ is where the saving $1/k^2$
balances the number of digits.

**Corollary (answering the question of 22 Aug 2025 above).** Let $S$ be a multiset of exponents with maximum $e$.
If $\log n \ge C e^3 \log(e+2)$ and $|S| \le \exp((\log n)^{2/3})$, then $\binom{2n}{n}$ has a divisor with prime signature $S$.
Indeed, a proportion $\ge 1/9$ of the primes in $(Y,2Y]$ have $v_p \ge L/4$.
