# MIT License. Vemir Michael Ambartsoumean (@terigq365), with Claude (Anthropic), 2026.
# Count primes p in (P,2P] whose top base-p digit of n is >= (p+1)/2, for P up to log n,
# against the prediction sum(1-alpha_p). Also verify the {u/log p} criterion against the exact digit.
import random, math, gmpy2, mpmath
from sympy import primerange
mpmath.mp.dps=60
random.seed(7)
D=20000
n=gmpy2.mpz(random.randrange(10**(D-1),10**D))
u=mpmath.log(mpmath.mpf(int(n)))
print("log n =",float(u))
for P in [50,200,1000,4000,int(float(u)/4),int(float(u)/2),int(float(u))]:
    cnt=0; pred=0.0; mism=0; tot=0
    for p in primerange(P+1,2*P+1):
        tot+=1
        q=u/mpmath.log(p); phi=float(q-mpmath.floor(q))
        a=math.log((p+1)/2)/math.log(p)
        crit= phi>=a
        L=int(mpmath.floor(q))
        if tot<=40:  # exact check on a sample
            d=int(n//gmpy2.mpz(p)**L)
            if (d>=(p+1)//2 and d<p)!=crit: mism+=1
        cnt+=crit; pred+=1-a
    print(f"P={P:6d} primes={tot:5d} topdigit-bad={cnt:5d} predicted={pred:8.1f} log2*P/log^2P={math.log(2)*P/math.log(P)**2:8.1f} mismatches={mism}")
