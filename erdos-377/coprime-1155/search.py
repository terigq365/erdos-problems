#!/usr/bin/env python3
"""Exhaustive search for n in [2, 10^E] with C(2n,n) coprime to every prime in F.

By Kummer's theorem, p does not divide C(2n,n) iff every base-p digit of n is <= (p-1)/2
("n is free for p"). nextfree(lo, p) returns the least m >= lo that is free for p.
The loop applies nextfree for each p in F until a fixed point m is reached; m is then
the least integer >= n free for all p in F. Each jump skips only integers that are not
free for some p, so no solution is missed. Every hit is re-checked digit by digit.

Usage: python3 search.py E p1 p2 ...      e.g.  python3 search.py 100000 3 5 7 11
Requires gmpy2. MIT licence.
"""
import sys
import gmpy2
from gmpy2 import mpz

DIG = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
VAL = {c: i for i, c in enumerate(DIG)}


def nextfree(lo, p):
    s = gmpy2.digits(lo, p)          # most significant digit first
    h = (p - 1) // 2
    for i, c in enumerate(s):
        if VAL[c] > h:               # first bad digit from the top
            pre = [VAL[x] for x in s[:i]]   # all <= h
            j = i - 1
            while j >= 0 and pre[j] == h:
                j -= 1
            L = len(s)
            if j < 0:                # prefix is all h: next free number is p^L
                return mpz(p) ** L
            pre[j] += 1              # smallest free prefix > current prefix, then zeros
            v = mpz(0)
            for x in pre[: j + 1]:
                v = v * p + x
            return v * mpz(p) ** (L - 1 - j)
    return lo


def is_free(n, p):
    h = (p - 1) // 2
    return all(VAL[c] <= h for c in gmpy2.digits(n, p))


def main():
    E = int(sys.argv[1])
    F = [int(a) for a in sys.argv[2:]]
    X = mpz(10) ** E
    n, calls, hits = mpz(2), 0, []
    while True:
        m, changed = n, True
        while changed and m <= X:
            changed = False
            for p in F:
                t = nextfree(m, p)
                calls += 1
                assert t >= m
                if t != m:
                    m, changed = t, True
                if m > X:
                    break
        if m > X:
            break
        assert all(is_free(m, p) for p in F)
        hits.append(int(m))
        n = m + 1
    print(f"E={E} F={F} hits={hits} nextfree_calls={calls}")


if __name__ == "__main__":
    main()
