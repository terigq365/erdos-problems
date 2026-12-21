# beta(y): fraction of reduced residues r mod P = prod_{q<=y} q such that every r+1-d (2<=d<=y) shares a factor with P.
from math import gcd
def primes(n): return [q for q in range(2,n+1) if all(q%s for s in range(2,int(q**.5)+1))]
for y in (5,7,11,13,17,19):
    Q=primes(y); P=1
    for q in Q: P*=q
    tot=0; bad=0
    for r in range(P):
        if gcd(r,P)!=1: continue
        tot+=1
        if all(gcd((r+1-d)%P,P)!=1 for d in range(2,y+1)): bad+=1
    print("y=%d P=%d beta=%.4f"%(y,P,bad/tot))
