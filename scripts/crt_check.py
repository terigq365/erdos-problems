# Witness at distance r means: m = n - r is composite and its least prime factor exceeds r.
# Claim: if every prime <= R divides n, there is no witness with 2 <= r <= R.
import math
def lpf(m):
    if m%2==0: return 2
    f=3
    while f*f<=m:
        if m%f==0: return f
        f+=2
    return m
def primes(z): return [p for p in range(2,z+1) if all(p%q for q in range(2,int(math.sqrt(p))+1))]
for R in [5,7,11,13]:
    P=1
    for p in primes(R): P*=p
    bad=0; tested=0
    for n in range(P, P*400, P):
        tested+=1
        for r in range(2,R+1):
            m=n-r
            if lpf(m)!=m and lpf(m)>r: bad+=1; break
    print("R=%d primorial=%d: n tested=%d, n with a witness at some r<=R: %d" % (R,P,tested,bad))
