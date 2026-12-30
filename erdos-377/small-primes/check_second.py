# MIT License. Vemir Michael Ambartsoumean (@terigq365), with Claude (Anthropic), 2026.
# For primes p in (P,2P]: fraction with (top digit j <= J and second digit >= (p+1)/2),
# against the prediction sum_{j<=J} log((j+1)/(j+1/2+1/(2p)))/log p, computed per prime.
# Also checks that this event equals phi in the predicted interval.
import random, math, gmpy2, mpmath
from sympy import primerange
mpmath.mp.dps=60
random.seed(11)
n=gmpy2.mpz(random.randrange(10**19999,10**20000))
u=mpmath.log(mpmath.mpf(int(n)))
for P,J in [(1000,10),(1000,100),(5000,30),(5000,300),(20000,1000)]:
    obs=0; pred=0.0; mism=0; tot=0
    for p in primerange(P+1,2*P+1):
        tot+=1
        q=u/mpmath.log(p); L=int(mpmath.floor(q)); phi=q-L
        d=n//gmpy2.mpz(p)**(L-1); j=int(d//p); d2=int(d%p)
        ev = (1<=j<=J) and d2>=(p+1)//2
        # interval form
        lp=mpmath.log(p)
        iv = any(mpmath.log(jj+mpmath.mpf(1)/2+mpmath.mpf(1)/(2*p))/lp <= phi < mpmath.log(jj+1)/lp for jj in [int(mpmath.floor(p**phi))] if 1<=jj<=J)
        if ev!=iv: mism+=1
        obs+=ev
        pred+=sum(math.log((jj+1)/(jj+0.5+0.5/p)) for jj in range(1,min(J,(p-1)//2)+1))/math.log(p)
    print(f"P={P} J={J}: primes={tot} observed={obs} predicted={pred:.1f} fraction={obs/tot:.3f} mismatches={mism}")
