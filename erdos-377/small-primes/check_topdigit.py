# MIT License. Checks the top-digit criterion used in G_SMALL.md: {log n/log p} >= alpha_p  <=>  top base-p digit of n >= (p+1)/2.
# For n ~ 10^K, primes p in (P,2P], P=(log n)^theta: fraction with frac(log n/log p) >= alpha_p (bad top digit),
# vs prediction avg(1-alpha_p); and verify each such p really divides C(2n,n) (top digit >= (p+1)/2).
import random, gmpy2, math
from gmpy2 import mpz, next_prime, mpfr
gmpy2.get_context().precision=200000
random.seed(7)
def topdigit(n,p):
    L=0; q=mpz(1)
    while q*p<=n: q*=p
    return n//q
for K in [2000, 20000]:
    n=mpz(random.getrandbits(int(K*3.3219)))
    u=gmpy2.log(n)
    for theta in [0.3,0.5,0.7,0.9]:
        P=int(float(u)**theta); p=next_prime(P); bad=0; tot=0; pred=0.0; mism=0
        while p<=2*P:
            a=math.log((p+1)/2)/math.log(p)
            fr=float(gmpy2.frac(u/gmpy2.log(p)))
            isbad = fr>=a
            d=topdigit(n,int(p)); truebad = d>=(p+1)//2
            if isbad!=truebad: mism+=1
            bad+=isbad; tot+=1; pred+=1-a
            p=next_prime(p)
        print(f"10^{K} theta={theta} P={P}: primes={tot} bad={bad} predicted={pred:.1f} mismatches={mism}")
