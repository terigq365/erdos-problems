"""Operator norm of the multiplicative Hankel matrix behind the Type II estimate for theta(ab).

Erdos 385, hyperbola route (erdos-385/theoremC_sqrt_almost_all.md, section 8.5/8.6).
For x and P = sqrt(x)/4, let
    theta(k) = sum of log p over primes p in (P, 2P] with floor(x/p) = k,
    m(k)     = number of integers n in (P, 2P] with floor(x/n) = k   (model: Lambda has mean 1).
M[a, b] = theta(ab) - m(ab) for a in [A, 2A), b in [B, 2B).

Type II for theta needs |sum alpha_a beta_b M[a,b]| << (main term) * L^-C for all |alpha|,|beta| <= 1,
which follows from ||M||_op << sqrt(#a * #b) * mean(m) * L^-C.  A random matrix with the same entry
variance has ||M|| ~ sigma (sqrt(#a) + sqrt(#b)).  This script measures ||M|| and compares.

Usage: python3 typeII_opnorm.py X A
"""
import math
import sys

import numpy as np


def primes_upto(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i :: i] = False
    return np.nonzero(s)[0]


def run(x, A, seed=1):
    P = int(math.isqrt(x) // 4) if hasattr(math, "isqrt") else int(int(x ** 0.5) // 4)
    n = np.arange(P + 1, 2 * P + 1, dtype=np.int64)
    k_all = x // n
    pr = primes_upto(2 * P)
    pr = pr[pr > P].astype(np.int64)
    k_pr = x // pr
    kmin, kmax = int(k_all.min()), int(k_all.max())
    theta = np.zeros(kmax + 2)
    m = np.zeros(kmax + 2)
    np.add.at(theta, k_pr, np.log(pr.astype(float)))
    np.add.at(m, k_all, 1.0)
    B = (int(x ** 0.5) + A - 1) // A  # AB ~ sqrt(x); ab ranges over [sqrt x, 4 sqrt x)
    a = np.arange(A, 2 * A, dtype=np.int64)
    b = np.arange(B, 2 * B, dtype=np.int64)
    ab = a[:, None] * b[None, :]
    inside = (ab >= kmin) & (ab <= kmax)
    abc = np.where(inside, ab, 0)
    T = np.where(inside, theta[abc], 0.0)
    Mm = np.where(inside, m[abc], 0.0)
    M = T - Mm
    na, nb = M.shape
    sv = np.linalg.svd(M, compute_uv=False)
    opn = sv[0]
    sigma = math.sqrt((M ** 2).sum() / inside.sum())
    rand_pred = sigma * math.sqrt(inside.mean()) * (math.sqrt(na) + math.sqrt(nb))
    mean_m = Mm.sum() / (na * nb)
    need_scale = math.sqrt(na * nb) * mean_m  # ||M|| must be << this times L^-C
    # same-variance random control
    rng = np.random.default_rng(seed)
    R = rng.permutation(M[inside])
    Mr = np.zeros_like(M)
    Mr[inside] = R
    opr = np.linalg.svd(Mr, compute_uv=False)[0]
    L = math.log(x)
    return dict(x=x, P=P, A=A, B=B, na=na, nb=nb, op=opn, op_shuffled=opr,
                rand_pred=rand_pred, need=need_scale, ratio_need=opn / need_scale,
                ratio_shuffled=opn / opr, L=L, top5=sv[:5])


if __name__ == "__main__":
    x = int(float(sys.argv[1]))
    A = int(sys.argv[2])
    r = run(x, A)
    print("x=%.3g P=%d A=%d B=%d  matrix %dx%d  L=%.1f" % (r["x"], r["P"], r["A"], r["B"], r["na"], r["nb"], r["L"]))
    print("  ||M||=%.1f   shuffled-control ||M||=%.1f   ratio=%.3f" % (r["op"], r["op_shuffled"], r["ratio_shuffled"]))
    print("  needed scale sqrt(#a#b)*mean(m)=%.1f   ||M||/needed=%.4f" % (r["need"], r["ratio_need"]))
    print("  top singular values:", np.round(r["top5"], 1))
