# le1.3 finite case check with exact (parity-aware) reductions.  Same model as le13_gen.py, plus:
# the saw S = v_1..v_L has L = 2k+1 odd and chords v_{2s-1}v_{2s+1}; so a backbone segment v_a..v_b (a < b) has
# reductions of every order in [l-E, l], l = b-a+1, E = number of even indices strictly between a and b
# (skip any set of interior even vertices via the chords around them).  This contains pr1(i)'s range.
# x = L-T+1 has the parity of T.  Tail vertex v_m, m = x+1+j.
import math, itertools, sys
def redseg(a,b):
    if a>b: a,b=b,a
    l=b-a+1
    if l==1: return {1}
    E=sum(1 for e in range(a+1,b) if e%2==0)
    return set(range(l-E,l+1))
def cov(D,s,T,j,links,L):
    x=L-T+1; m=x+1+j; out=set()
    RA=redseg(m,L); RS=redseg(x+1,m)
    for i in range(1,D+1):
        ok = (s-i) in RA and not(i==1 and m==L)
        if (s-(D-i+1)) in RS: ok=True
        for (c,b) in links:
            if c!=i and (s-(abs(i-c)+1+b)) in RS: ok=True
        if ok: out.add(i)
    return out
def impossible(U,D,r):
    if D==2*r:   return not any(e%2==0 and o%2==1 and e>o for e in U for o in U)
    if D==2*r-1: return not any(o%2==1 for o in U)
    return False
def nbr_choices(D,r,cap=10**9):
    if D==2*r:   return [((o,e)) for o in range(1,D+1,2) for e in range(2,D+1,2) if e>o and e<=cap]
    if D==2*r-1: return [((o,)) for o in range(1,D+1,2) if o<=cap]
    return [()]
def check(r,s):
    fails=[]
    L=101   # any odd L >= s works: only parities matter (x = L-T+1)
    for D in range(2,2*r+1):
        for T in range(2,s+1):
            x=L-T+1
            if D+min(redseg(x,L))-1 <= s: continue      # l_x <= s <= u_x: the 2a cycle P + reduced v_x..v_L has order s
            for Dp in range(2,s+2-T):
                for a in range(0,Dp-1):
                    for c in range(1,min(D,Dp-a-1)+1):
                        per=[nbr_choices(D,r,Dp-b+1) for b in range(1,a+1)]
                        if any(len(x_)==0 for x_ in per): continue
                        for nb in nbr_choices(D,r):
                            for combo in itertools.product(*per):
                                links=[(y,0) for y in nb]+[(c,a)]+[(y,b+1) for b,ch in enumerate(combo) for y in ch]
                                if not any(impossible(set(range(1,D+1))-cov(D,s,T,j,links,L),D,r) for j in range(1,T-1)):
                                    fails.append((D,T,Dp,nb,(c,a),combo))
    return fails
if __name__=="__main__":
    r=int(sys.argv[1]) if len(sys.argv)>1 else 7
    for s in range(4*r-1,2*r,-1):
        f=check(r,s); print(f"r={r} s={s} (4r-{4*r-s}): {'forced' if not f else f'{len(f)} open configurations'}", flush=True)
        if f: print("   e.g.",f[:3]); break
