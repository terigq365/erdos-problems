"""Split tr((MM*)^2) = sum_{a1,a2} C(a1,a2)^2 for the Type II matrix of typeII_opnorm.py
into: diagonal a1=a2; pairs whose reduced ratio u/v has max(u,v) <= R; generic pairs.
Compares with a shuffled control.  Usage: python3 fourcycle_split.py X A R"""
import math, sys
import numpy as np
import typeII_opnorm as t

def build(x, A):
    P = int(int(x ** 0.5) // 4)
    n = np.arange(P + 1, 2 * P + 1, dtype=np.int64)
    pr = t.primes_upto(2 * P); pr = pr[pr > P].astype(np.int64)
    k_all = x // n; k_pr = x // pr
    kmax = int(k_all.max()); kmin = int(k_all.min())
    th = np.zeros(kmax + 2); m = np.zeros(kmax + 2)
    np.add.at(th, k_pr, np.log(pr.astype(float))); np.add.at(m, k_all, 1.0)
    B = (int(x ** 0.5) + A - 1) // A
    a = np.arange(A, 2 * A, dtype=np.int64); b = np.arange(B, 2 * B, dtype=np.int64)
    ab = a[:, None] * b[None, :]
    ins = (ab >= kmin) & (ab <= kmax); abc = np.where(ins, ab, 0)
    M = np.where(ins, th[abc] - m[abc], 0.0)
    return a, M, ins

def split(a, M, R):
    G = M @ M.T
    G2 = G ** 2
    g = np.gcd(a[:, None], a[None, :])
    u = a[:, None] // g; v = a[None, :] // g
    diag = np.eye(len(a), dtype=bool)
    small = (np.maximum(u, v) <= R) & ~diag
    gen = ~diag & ~small
    tot = G2.sum()
    return tot, G2[diag].sum() / tot, G2[small].sum() / tot, small.mean(), G2[gen].sum() / tot

x = int(float(sys.argv[1])); A = int(sys.argv[2]); R = int(sys.argv[3])
a, M, ins = build(x, A)
tot, fd, fs, frac_s, fg = split(a, M, R)
rng = np.random.default_rng(2); Mr = np.zeros_like(M); Mr[ins] = rng.permutation(M[ins])
totr, fdr, fsr, _, fgr = split(a, Mr, R)
N4 = (M.shape[0] * M.shape[1]) ** 2 * (np.abs(M).mean()) ** 4
print("x=%.0e A=%d R=%d: trace=%.3e (shuffled %.3e)  trace/(#a#b)^2*mean|M|^4 scale=%.3e" % (x, A, R, tot, totr, tot / N4))
print("  fraction from diagonal %.3f (shuffled %.3f)" % (fd, fdr))
print("  small-ratio pairs: %.4f of pairs, %.4f of trace (shuffled %.4f)" % (frac_s, fs, fsr))
print("  generic pairs: %.3f of trace (shuffled %.3f)" % (fg, fgr))
