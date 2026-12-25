# Stage 1 of le13_csp.py with more two-tail-vertex cycles (section 2b, le1.3^(8)).
# v_m ~ p_i, v_m' ~ p_i' (m < m').  Links (c, b): v_{x+1} reaches p_c through b vertices off P (b = 0: an edge);
# (D, 0) is the backbone edge v_{x+1} v_x.  Cycles (every segment reduced exactly, P is induced):
#  (a) P[p_i<->p_i'] + v_m..v_m'                                            |i-i'|+1 + q(m,m')
#  (b) p_c ~route~ v_{x+1}..v_m, p_i -P- p_1, v_L..v_m', p_i' -P- p_c        i + |i'-c|+1 + b + q(x+1,m) + q(m',L)
#      needs i < min(i', c)  (P[1..i] and P[i'..c] disjoint)
#  (c) p_c ~route~ v_{x+1}..v_m, p_i -P- p_i', v_m'..v_L, p_1 -P- p_c       |i-i'|+1 + c + b + q(x+1,m) + q(m',L)
#      needs c < min(i, i')
import sys, itertools
import le13_par as P, le13_csp as C
L=101
def stage1(cfg,r,s):
    D,T=cfg[0],cfg[1]; x=L-T+1; links=C.links_of(cfg)
    lk=[(D,0)]+links
    J=list(range(1,T-1))
    U={j:sorted(set(range(1,D+1))-P.cov(D,s,T,j,links,L)) for j in J}
    if D==2*r:   dom={j:[(o,e) for o in U[j] for e in U[j] if o%2==1 and e%2==0 and o<e] for j in J}
    elif D==2*r-1: dom={j:[(o,) for o in U[j] if o%2==1] for j in J}
    else: return False
    cache={}
    def pc(j,a,jj,b):
        key=(j,a,jj,b)
        if key in cache: return cache[key]
        m=x+1+j; mm=x+1+jj
        Rmid=P.redseg(m,mm); R1=P.redseg(x+1,m); R2=P.redseg(mm,L)
        S12={q1+q2 for q1 in R1 for q2 in R2}
        ok=False
        for i in a:
            for ii in b:
                if i!=ii and (s-(abs(i-ii)+1)) in Rmid: ok=True; break
                for (c,bb) in lk:
                    if i<min(ii,c) and (s-(i+abs(ii-c)+1+bb)) in S12: ok=True; break
                    if c<min(i,ii) and (s-(abs(i-ii)+1+c+bb)) in S12: ok=True; break
                if ok: break
            if ok: break
        cache[key]=ok; return ok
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
    return not bt(0,{})
def check(r,s):
    left=[]
    for cfg in P.check(r,s):
        D=cfg[0]
        ok = stage1(cfg,r,s) if D>=2*r-1 else (C.stage2(cfg,r,s) if D==2*r-2 else False)
        if not ok: left.append(cfg)
    return left
# Stage 3: complete graph search on the sub-structure P u tail (u route vertex) for what is still open (code/subsearch.c).
import subprocess, os
SUB=os.environ.get("SUBSEARCH",os.path.join(os.path.dirname(os.path.abspath(__file__)),"subsearch"))
def stage3(cfg,r,s):
    D,T,Dp,nb,ca,combo=cfg
    # extra P-neighbours of route vertices (combo) are not imposed: the adversary may add them anyway
    links=[(y,0) for y in nb]+[ca]
    args=[SUB,str(D),str(T),str((L-T+1)%2),str(r),str(s)]+[str(v) for l in links for v in l]
    env=dict(os.environ); env["CAP"]=str(D)   # no minimality restriction on route vertices: fewer assumptions
    out=subprocess.run(args,capture_output=True,text=True,env=env).stdout
    return ("impossible" in out) or ("base already has" in out)
def check3(r,s):
    return [c for c in check(r,s) if not stage3(c,r,s)]

if __name__=="__main__":
    r=int(sys.argv[1]) if len(sys.argv)>1 else 7
    for s in range(4*r-1,2*r,-1):
        f=check3(r,s); print(f"r={r} s={s}: {'forced' if not f else f'{len(f)} open configurations'}",flush=True)
        if f: print("   e.g.",f[:4]); break
