# gamma(y): fraction of ALL residues n mod P=prod_{q<=2y} q with no d in [1,y] such that gcd(n-d,P)=1.
from math import gcd
def primes(n): return [q for q in range(2,n+1) if all(q%s for s in range(2,int(q**.5)+1))]
for y in (4,5,6,7,8,9,10):
    P=1
    for q in primes(2*y): P*=q
    # n-d coprime to P for some d<=y  <=> window [n-y, n-1] contains a P-coprime number
    cop=[gcd(r,P)==1 for r in range(P)]
    bad=0
    run=0  # sliding: count coprimes in window [n-y,n-1]
    w=sum(cop[(-d)%P] for d in range(1,y+1))
    for n in range(P):
        if w==0: bad+=1
        w+=cop[n%P]-cop[(n-y)%P]
    print("y=%d P=%d gamma=%.5f"%(y,P,bad/P))
