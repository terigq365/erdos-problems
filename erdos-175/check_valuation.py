# MIT License. Vemir Michael Ambartsoumean (@terigq365), with Claude (Anthropic), 2026.
# For primes p in (Y,2Y]: v_p(C(2n,n)) = number of carries in n+n base p = #{j>=1: {n/p^j} >= 1/2}.
# Check the identity and that each digit position j carries for about half the primes.
import random, math
def primerange(a,b):
    s=bytearray([1])*b; s[0:2]=b'\x00\x00'
    for i in range(2,int(b**0.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(a,b) if s[i]]
random.seed(5)
n=random.randrange(10**4999,10**5000)
Y=3000
ps=list(primerange(Y+1,2*Y+1))
L=int(4999*math.log(10)/math.log(2*Y))
frac=[0]*(L+2); vs=[]
for p in ps:
    # base-p digits
    digs=[]; m=n
    while m: m,d=divmod(m,p); digs.append(int(d))
    # carries of n+n
    c=0; car=0; carry_at=[]
    for d in digs:
        s=2*d+car; car=1 if s>=p else 0; carry_at.append(car)
    v=sum(carry_at)
    # identity check against {n/p^j} >= 1/2 for a few j
    for j in (1,2,len(digs)//2,len(digs)):
        pj=p**j
        assert (2*(n%pj)>=pj)==bool(carry_at[j-1]), (p,j)
    vs.append(v)
    for j in range(1,min(L,len(digs))+1): frac[j]+=carry_at[j-1]
fr=[frac[j]/len(ps) for j in range(1,L+1)]
print(f"n~10^5000, Y={Y}: {len(ps)} primes, about {L} digits each")
print(f"mean v_p = {sum(vs)/len(vs):.1f}, half the digit count = {L/2:.1f}, max v_p = {max(vs)}")
print(f"per-position carry fraction: min {min(fr):.3f} max {max(fr):.3f} mean {sum(fr)/len(fr):.4f}")
print("identity v_p = #{j: {n/p^j}>=1/2}: checked, no failures")
