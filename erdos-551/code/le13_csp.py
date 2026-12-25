# Second stage for the configurations that le13_par.py leaves open (section 2b, Lemma le1.3^(7)).
# (1) D in {2r-1, 2r}: every tail vertex v_m must pick a P-neighbour pattern inside its safe set U_m (positions that do
#     not already close C_s): D = 2r an odd o < even e, D = 2r-1 an odd o.  Two tail vertices v_m, v_m' (m < m')
#     adjacent to p_i, p_i' (i != i') close the cycle P[p_i<->p_i'] + reduced v_m..v_m' of order |i-i'|+1+q.
#     A backtracking search looks for patterns for all tail vertices with no such cycle of order s.
# (2) D = 2r-2: if an independent (r-1)-subset of P avoids U_m u U_m', then v_m ~ v_m' (else alpha >= r+1).
#     These forced tail edges are added and the exact orders of v_x..v_L paths (backbone, chords, forced edges) are
#     computed by DFS; C_s exists if D + q - 1 = s for one of them.
import sys, itertools
import le13_par as P
L=101
def links_of(cfg):
    D,T,Dp,nb,ca,combo=cfg
    return [(y,0) for y in nb]+[ca]+[(y,b+1) for b,ch in enumerate(combo) for y in ch]
def stage1(cfg,r,s):
    D,T=cfg[0],cfg[1]; x=L-T+1; links=links_of(cfg)
    J=list(range(1,T-1))
    U={j:sorted(set(range(1,D+1))-P.cov(D,s,T,j,links,L)) for j in J}
    if D==2*r:   dom={j:[(o,e) for o in U[j] for e in U[j] if o%2==1 and e%2==0 and o<e] for j in J}
    else:        dom={j:[(o,) for o in U[j] if o%2==1] for j in J}
    def pc(j,a,jj,b):
        R=P.redseg(x+1+j,x+1+jj)
        return any(i!=ii and (s-(abs(i-ii)+1)) in R for i in a for ii in b)
    order=sorted(J,key=lambda j:len(dom[j]))
    def bt(idx,asg):
        if idx==len(order): return True
        j=order[idx]
        for pat in dom[j]:
            if all(not (pc(j,pat,jj,asg[jj]) if j<jj else pc(jj,asg[jj],j,pat)) for jj in asg):
                asg[j]=pat
                if bt(idx+1,asg): return True
                del asg[j]
        return False
    return not bt(0,{})          # True = ruled out
def stage2(cfg,r,s):
    D,T=cfg[0],cfg[1]; x=L-T+1; links=links_of(cfg)
    J=list(range(1,T-1))
    U={j:set(range(1,D+1))-P.cov(D,s,T,j,links,L) for j in J}
    indep=[set(c) for c in itertools.combinations(range(1,D+1),r-1) if all(b-a>=2 for a,b in zip(c,c[1:]))]
    n=T; adj={v:set() for v in range(n)}                     # positions 0..T-1 = v_x..v_L
    def E(a,b): adj[a].add(b); adj[b].add(a)
    for v in range(n-1): E(v,v+1)
    for v in range(n-2):
        if (x+v)%2==1: E(v,v+2)
    forced=[]
    for j,jj in itertools.combinations(J,2):
        if any(not (I & (U[j]|U[jj])) for I in indep): E(j+1,jj+1); forced.append((j,jj))
    found=set()
    def go(v,seen,l):
        if l+D-1>s: return
        if v==n-1: found.add(l); return
        for w in adj[v]:
            if w not in seen: seen.add(w); go(w,seen,l+1); seen.discard(w)
    go(0,{0},1)
    return (s-D+1) in found
def check(r,s):
    left=[]
    for cfg in P.check(r,s):
        D=cfg[0]
        ok = stage1(cfg,r,s) if D>=2*r-1 else (stage2(cfg,r,s) if D==2*r-2 else False)
        if not ok: left.append(cfg)
    return left
if __name__=="__main__":
    r=int(sys.argv[1]) if len(sys.argv)>1 else 7
    for s in range(4*r-1,2*r,-1):
        f=check(r,s); print(f"r={r} s={s}: {'forced' if not f else f'{len(f)} open configurations'}",flush=True)
        if f: print("   e.g.",f[:4]); break
