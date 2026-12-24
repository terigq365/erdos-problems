# Finite case check for Lemma le1.3'''' (cycle of order s = 4r-4 in a saw with alpha <= r, r >= 6).
# See cycle_complete_4n_minus_5.md section 2b. P = shortest v_1-v_x path (order D), tail v_{x+1..L}, |tail| = T-1.
import math
def red(l): return set(range(math.ceil(l/2)+1,l+1)) if l>=2 else {1}
def cov(D,s,T,j,Nc,routes):
    tau=T-1-j; out=set()
    for i in range(1,D+1):
        ok=False
        if (s-i) in red(tau) and not(i==1 and tau==1): ok=True                    # A
        if j>=1 and (s-(D-i+1)) in red(j+1): ok=True                              # C
        for c in Nc:                                                              # B_c
            if j>=1 and c!=i and (s-(abs(i-c)+1)) in red(j+1): ok=True
        for (kind,cc) in routes:
            if j<1: continue
            if kind=='out1' and (s-i-1) in red(j+1): ok=True                      # v_{x+1}-w-v_1, w off P
            if kind=='out2' and (s-i-2) in red(j+1): ok=True                      # v_{x+1}-w1-w2-v_1, both off P
            if kind=='p2w' and i>=2 and (s-i) in red(j+1): ok=True                # v_{x+1}-w1-p_2, w1 off P
            if kind=='pcw' and cc>i and (s-i-2) in red(j+1): ok=True              # v_{x+1}-p_cc-w2-v_1, w2 off P
        if ok: out.add(i)
    return out
def parity_bad(U): return any(e%2==0 and o%2==1 and e>o for e in U for o in U)
def case_a(r,s,D):
    T=4*r-5
    return any(len(cov(D,s,T,j,[1],[]))==D for j in range(1,T-1))
def case_b(r,s,T,maxroute):
    D=2*r; fails=[]
    for Nc in [(o,e) for o in range(1,D+1,2) for e in range(2,D+1,2) if e>o]:
        opts=[]
        if 1 in Nc: opts.append([])
        if 2 in Nc and maxroute>=3: opts.append([])
        if maxroute>=3: opts.append([('out1',0)])
        if maxroute>=4:
            opts += [[('out2',0)],[('p2w',0)]]
            if 3 in Nc: opts.append([])
            for cc in Nc:
                if cc<=3: opts.append([('pcw',cc)])   # cc>=4 contradicts minimality of P
        for ro in opts:
            if not any(not parity_bad(set(range(1,D+1))-cov(D,s,T,j,Nc,ro)) for j in range(1,T-1)): fails.append((Nc,ro))
    return fails
if __name__=="__main__":
    for r in range(6,16):
        s=4*r-4
        ok = case_a(r,s,2*r-1) and case_a(r,s,2*r) and not case_b(r,s,4*r-6,3) and not case_b(r,s,4*r-7,4)
        print(f"r={r}: C_{s} forced: {ok}")
