# Exhaustive check of every inequality in the (repaired) case analysis, for fixed r and a range of p.
# Shifted notation: G is C_{p+1}-free, alpha(G) <= r, |G| = pr+1.  Saw S: order 2k+1 <= p, d >= p-r, t = 2k-d.
# Path-order facts used (proved in repair notes):
#   P-pair (both in v_1..v_2k): [t+5, U] with U >= min(k+6, ceil((3k-t)/2))   (needs k >= t+5)
#   H-pair (h, v_j):            [t+6, k+6]                                     (needs k >= t+5)
#   (h,g): [2, 2k+1] (Lemma super, needs d >= 2(2k+1)/3);  consecutive: [t+6, 2k+1] (Lemma lux)
# Collating (sharpened, section 4): [a,b] in R_S, partner set hits every K-window in [L1, L2], L2 attained  =>  cycles [a+L1+K-1, b+L2], needs b-a >= K-1.
# (check_r7 uses the sharpened lower end; the general-r check keeps Nikiforov's a+L1+K.)
import sys
# exact DFS over all h- and g-miss sets (ordx.c; HPAIR=1 for pairs (h, v_j)), section 5 items 7-8
EXACT={(9,3):[("P",6,16),("H",6,15)], (10,5):[("P",7,16),("H",7,16)],
       (8,2):[("P",6,14),("H",5,15)], (9,4):[("P",6,15),("H",6,15)], (10,4):[("P",7,16),("H",6,17)],
       (10,6):[("P",7,16),("H",7,14)],
       # for p = 20 (section 5, item 9); (9,4) P [6,13] and [7,15] are both verified, the union [6,15] too
       (7,1):[("P",6,13),("H",6,13)], (8,3):[("P",6,13),("H",6,13)], (9,5):[("P",7,14),("H",6,13)]}
# for p = 19 (section 5, item 10): exact scans of every order (code/ordx.c, m20 runs)
EXACT.update({(6,0):[("P",3,13),("H",3,13)],(7,0):[("P",3,15),("H",3,15)],(7,1):[("P",4,14),("H",4,14)],(7,2):[("P",5,14),("H",5,13)],
 (8,0):[("P",3,17),("H",3,17)],(8,1):[("P",4,16),("H",4,16)],(8,2):[("P",5,16),("H",5,15)],(8,3):[("P",6,14),("H",6,14)],(8,4):[("P",6,14),("H",6,13)],
 (9,0):[("P",3,19),("H",3,19)],(9,1):[("P",4,18),("H",4,18)],(9,2):[("P",5,18),("H",5,17)],(9,3):[("P",6,16),("H",6,15)],(9,4):[("P",6,15),("H",6,15)],
 (9,6):[("P",7,14),("H",6,13)]})
# (h,g) pairs checked exactly where Lemma super's hypothesis 3d >= 2(2k+1) fails: [2, 2k+1] (HGPAIR=1 ordx)
SUPER_EXACT={(9,6),(8,5)}
# for p = 18 (section 5, item 11): exact scans of every order
EXACT.update({(6,1):[("P",4,12),("H",4,13)],(7,3):[("P",4,12),("H",4,13)],(8,5):[("P",7,12),("H",6,13)]})
# consecutive pairs along the backbone (Case 2), exact (ordx.c CONSEC=1): worst of P-pairs (v_i,v_i+1), H-pair (h,v_1); (g,h) is [2,2k+1]
# p-dependent data: at p = 18, Lemma F2 rules out (8,5) configurations where both hubs miss 5 (section 4);
# the rest (one hub misses <= 4) were scanned with TH/TG (ordx.c), section 5 item 11
EXACT_P={(8,5):{18:[("P",6,14),("H",6,13)]}}   # P [6,14] for every pair except the exceptional one in EXC
P_CUR=None
CONSEC={(6,0):(3,13),(6,1):(3,13),(7,3):(6,15),(8,5):(7,17)}
def intervals_r7(k,t):
    U=min(k+6,(3*k-t+1)//2)
    # residual lemma: exhaustive over all h- and g-miss sets with explicit two-hub paths (resexact.c)
    U=max(U,{(13,6):18,(12,5):17,(12,6):17,(11,5):16,(11,6):17,(10,4):15}.get((k,t),0))
    lowP = t+4 if k<=13 else t+5
    if (k,t) in EXACT_P and P_CUR in EXACT_P[(k,t)]: return EXACT_P[(k,t)][P_CUR]
    if (k,t) in EXACT: return EXACT[(k,t)]
    if (k,t)==(11,6): lowP=t+3     # order 9 for every P-pair: exact DFS over all miss sets (ord9.c, ord9g.c)   # P-pair lower end t+4: exhaustive over all h-miss sets, k<=13 (lowend.c)
    return [("P",lowP,U),("H",t+3,k+6)]
# Lemma E (section 4): Case 4.1 when the l1 count is tight, l1 in {2(r-r1)+1, 2(r-r1)+2}, with u2 chosen to minimise l1.
# Then J = I_B u {w_3, w_5, ..} has size r, so every saw vertex except possibly x1 has a neighbour in I_B or is adjacent
# to u2 (= w_{l1}, only when l1 is odd).  Branches:
# (alpha) |N_S(u1)| <= p/2 and two saw vertices have distinct B-neighbours: ErGa1 in B, Case 3 inequality, r1 <= (r+1)/2.
# (beta1) |N_S(u1)| >= floor(p/2)+1: re-choose x1 outside {x2} u Bad(x2).
# (beta2) otherwise S - x1 lies in N_S(u1) u N_S(u2), so |N_S(u2)| >= 2k - floor(p/2): re-choose x2 outside {x1} u Bad(x1).
# Bad(v) = saw vertices y such that the pair (v, y) lacks some order in [LOWX, a-1]; BADMAX bounds |Bad(v)| over all
# hub-miss configurations (code/ordfail.c, P- and H-pairs).  The re-chosen pair has interval [LOWX, b].
# Lemma E data: key (p,k,t) -> {parity of l1: (a-, B, MAXBIC)}; B = max number of bad partners, MAXBIC = max |A|+|C|
# over bad bicliques (code/ordfail.c + bic.py); None = not computed (then only the B-bound for beta2 is used).
def _le(lo,B,bic=None): return {0:(lo,B,bic),1:(lo,B,bic)}
LE={(20,9,5):_le(6,3), (19,8,3):_le(5,2),(19,8,4):_le(5,3),(19,9,3):_le(5,2),(19,9,4):_le(5,3),(19,9,5):_le(5,4),(19,9,6):_le(5,5),
    # p = 18 (section 4 table): even l1 needs a- = 4, odd l1 needs a- = 5
    (18,7,2):_le(4,2,4),(18,8,2):_le(4,2,4),
    (18,8,3):{0:(4,8,10),1:(5,2,4)},(18,8,4):{0:(4,8,10),1:(5,3,5)},(18,8,5):{0:(4,8,10),1:(5,3,6)}}
# exceptional pairs: exact order sets of pairs that are not covered by the generic interval (section 5, item 11)
EXC={(18,8,5):[("P",{2,3,4}|set(range(7,18)))]}
def okset(R,N,L1,K,L2min,span=60):
    # sharpened Collating, set form: R_S(x1,y1) = R; R2 meets every K-window inside [L1,L2] and contains L2 (L2 >= L2min, adversarial)
    T={N-s for s in R}
    for L2 in range(L2min,L2min+span):
        if L2 in T: continue
        if not any(all(w+i in T for i in range(K)) for w in range(L1,L2-K+2)): return False
    return True
def family(p,k,t,ivs):
    return [(ty,set(range(a,b+1))) for (ty,a,b) in ivs]+EXC.get((p,k,t),[])
def lemmaE(r,p,k,t,r1,l1,ivs):
    key=(p,k,t)
    if key not in LE: return False
    lo,B,bic=LE[key][l1%2]; l=p//2+1; N=p+1
    alpha=all(okset(R,N,1,2*r1,l) for (ty,R) in family(p,k,t,ivs))
    beta1=(p//2+1)>=B+2
    beta2=True if l1%2==0 else ((2*k-p//2)>=B+2 or (bic is not None and bic<2*k))
    ext=all(okset(set(range(min(a,lo),b+1)),N,l1,2*r1,l+l1-1) for (ty,a,b) in ivs)
    return alpha and beta1 and beta2 and ext
def lemmaG(R,p,l1,r1):
    # Lemma G (section 4): an exceptional pair is used in Case 4.1 only when it is forced, N_S(u1) u N_S(u2) within the
    # pair, so d_B(u1) >= p-2 and B has >= r1+1 vertices off a shortest u1-z path y_1..y_d.  That path is induced, so
    # d <= 2 r1; if d = 2 r1, both parity classes of the path are maximum independent sets of B, every off-path vertex
    # sees two consecutive y's, and two disjoint detours (or one detour through an edge of the off-path set) give
    # order d+2.  So R_B(u1,z) contains d, and d+2 when d = 2 r1.  Cycle order s + q + l1 - 1 = p+1.
    for d in range(2,2*r1+1):
        Q={d}|({d+2} if d==2*r1 else set())
        if not any((p+2-l1-q) in R for q in Q): return False
    return True
def lemmaF(r,p,k,t):
    # Lemma F (section 4, [paper proof, unrefereed]).  S from le1's construction, t = 0, p - 2k = r:
    # I_h = N(h)-S, I_g = N(g)-S are maximum independent sets (size r); G0 = G-S-I_g-I_h has alpha <= r-1 and
    # >= pr+1-(2k+1)-2r vertices, so (Gallai-Milgram) a path of order >= p-1.  Attaching it to I_g, I_h gives an
    # I_g-I_h path of every order needed against R_S(g,h) = [2,2k+1] (Lemma super), unless one vertex c sees the
    # whole path, which then spans a clique K_p, and G - K_p has alpha <= r-1 and p(r-1)+1 vertices: C_{p+1} by induction.
    if not (t==0 and p-2*k==r and 3*(2*k) >= 2*(2*k+1)): return False
    M=-(-(p*r+1-(2*k+1)-2*r)//(r-1))          # Gallai-Milgram lower bound on the path order
    lo,hi=p-2*k-3, p-4                         # offsets j-i giving I_g-I_h paths of order j-i+3 in [p-2k, p-1]
    return M>=p-1 and lo>=1 and 2*lo<=hi and M>=2*lo+1
def check_r7(r,p,verbose=False):
    global P_CUR; P_CUR=p
    bad=[]
    if p+1 < (4*r-10 if r==7 else 4*r-2): bad.append(("le1.3 needs p+1>=4r-10 (r=7)",))   # le1.3 family (section 2b); r=7, s>=18: le13_csp2.py
    for k in range(1,(p-1)//2+1):
        for d in range(p-r, 2*k+1):
            t=2*k-d
            if t<0: continue
            if lemmaF(r,p,k,t): continue   # Lemma F (section 4): t = 0, p - 2k = r rules the saw out outright
            if not (k>=t+5) and (k,t) not in EXACT: bad.append(("k>=t+5",k,t)); continue   # Lemma Z needs k>=t+5; exact data does not
            if 3*d < 2*(2*k+1) and (k,t) not in SUPER_EXACT: bad.append(("super",k,d))
            ivs=intervals_r7(k,t)
            # Case 1: [2,2k+1] with chopping K=2r on [1,l], l>=max(1,p-2k)
            for l in range(max(2,p-2*k),p+2):
                a,b=2,2*k+1
                if not(b-a>=2*r-1 and a+2*r<=p+1<=b+l): bad.append(("C1",k,t,l))
            # Case 2: lux [t+6,2k+1] (or exact consecutive-pair data), r1 <= (r+1)//2, l >= max(2,p-2k)
            for r1 in range(1,(r+1)//2+1):
                for l in range(max(2,p-2*k),p+2):
                    a,b=CONSEC.get((k,t),(t+6,2*k+1))
                    if not(b-a>=2*r1-1 and a+2*r1<=p+1<=b+l): bad.append(("C2",k,t,r1,l))
            # Case 3: r1 <= r//2, path l >= floor(p/2)+1 ; any pair type
            fam=family(p,k,t,ivs)
            for r1 in range(1,r//2+1):
                l=p//2+1
                for (ty,R) in fam:
                    if not okset(R,p+1,1,2*r1,l): bad.append(("C3",ty,k,t,r1))
            # Case 4.1: r1<=(r+1)//2, r1+r2<=r+1, 2<=l1<=min(2r2+1, 2(r-r1)+2), l>=floor(p/2)+1
            for r1 in range(1,(r+1)//2+1):
                for r2 in range(1,r+2-r1):
                    for l1 in range(2,min(2*r2+1,2*r+2-2*r1)+1):   # l1 <= 2(r-r1)+2 (section 4)
                        l=p//2+1
                        for i,(ty,R) in enumerate(fam):
                            if not okset(R,p+1,l1,2*r1,l+l1-1):
                                if l1>=2*(r-r1)+1 and lemmaE(r,p,k,t,r1,l1,ivs): continue
                                if i>=len(ivs) and lemmaG(R,p,l1,r1): continue   # exceptional pair, forced (Lemma G)
                                bad.append(("C4.1",ty,k,t,r1,r2,l1))
            # Case 4.2: r1<=(r+1)//2, path l>=p
            for r1 in range(1,(r+1)//2+1):
                for (ty,R) in fam:
                    if not okset(R,p+1,1,2*r1,p): bad.append(("C4.2",ty,k,t,r1))
    if 2*r+2>p: bad.append(("bridge needs 2r+2<=p",))
    return bad

# ---- general r model (adds sharpened flat; adversary picks l') ----
# Exhaustive check of every inequality in the (repaired) case analysis, for fixed r and a range of p.
# Shifted notation: G is C_{p+1}-free, alpha(G) <= r, |G| = pr+1.  Saw S: order 2k+1 <= p, d >= p-r, t = 2k-d.
# Path-order facts used (proved in repair notes):
#   P-pair (both in v_1..v_2k): [t+5, U] with U >= min(k+6, ceil((3k-t)/2))   (needs k >= t+5)
#   H-pair (h, v_j):            [t+6, k+6]                                     (needs k >= t+5)
#   (h,g): [2, 2k+1] (Lemma super, needs d >= 2(2k+1)/3);  consecutive: [t+6, 2k+1] (Lemma lux)
# Collating (sharpened, section 4): [a,b] in R_S, partner set hits every K-window in [L1, L2], L2 attained  =>  cycles [a+L1+K-1, b+L2], needs b-a >= K-1.
# (check_r7 uses the sharpened lower end; the general-r check keeps Nikiforov's a+L1+K.)
def intervals(k,t,lp=None):
    U=min(k+6,(3*k-t+1)//2)
    fl=((lp+1)//2+6, lp)
    P=[(t+5,U),fl]+([(t+5,lp)] if U>=k+6 else [])
    H=[(t+3,lp)]
    return [("P",P),("H",H)]
def check(r,p,verbose=False):
    bad=[]
    if p+1 < 4*r-1: bad.append(("le1.3' needs p+1>=4r-1",))   # Lemma le1.3' (section 2a)
    for k in range(1,(p-1)//2+1):
        for d in range(p-r, 2*k+1):
            t=2*k-d
            if t<0: continue
            if not (k>=t+5): bad.append(("k>=t+5",k,t)); continue
            if 3*d < 2*(2*k+1): bad.append(("super",k,d))
            IV=[intervals(k,t,lp) for lp in range(d+1,2*k+2)]
            # Case 1: [2,2k+1] with chopping K=2r on [1,l], l>=max(1,p-2k)
            for l in range(max(2,p-2*k),p+2):
                a,b=2,2*k+1
                if not(b-a>=2*r-1 and a+1+2*r<=p+1<=b+l): bad.append(("C1",k,t,l))
            # Case 2: lux [t+6,2k+1], r1 <= (r+1)//2, l >= max(2,p-2k)
            for r1 in range(1,(r+1)//2+1):
                for l in range(max(2,p-2*k),p+2):
                    a,b=t+6,2*k+1
                    if not(b-a>=2*r1-1 and a+1+2*r1<=p+1<=b+l): bad.append(("C2",k,t,r1,l))
            # Case 3: r1 <= r//2, path l >= floor(p/2)+1 ; any pair type
            for r1 in range(1,r//2+1):
                l=p//2+1
                for ivs in IV:
                  for (ty,cands) in ivs:
                    if not any(b-a>=2*r1-1 and a+1+2*r1<=p+1<=b+l for a,b in cands): bad.append(("C3",ty,k,t,r1))
            # Case 4.1: r1<=(r+1)//2, r1+r2<=r+1, 2<=l1<=min(2r2+1, 2(r-r1)+2), l>=floor(p/2)+1
            for r1 in range(1,(r+1)//2+1):
                for r2 in range(1,r+2-r1):
                    for l1 in range(2,min(2*r2+1,2*r+2-2*r1)+1):   # l1 <= 2(r-r1)+2 (section 4)
                        l=p//2+1
                        for ivs in IV:
                          for (ty,cands) in ivs:
                            if not any(b-a>=2*r1-1 and a+l1+2*r1<=p+1<=b+l+l1-1 for a,b in cands): bad.append(("C4.1",ty,k,t,r1,r2,l1))
            # Case 4.2: r1<=(r+1)//2, path l>=p
            for r1 in range(1,(r+1)//2+1):
                for ivs in IV:
                  for (ty,cands) in ivs:
                    if not any(b-a>=2*r1-1 and a+1+2*r1<=p+1<=b+p for a,b in cands): bad.append(("C4.2",ty,k,t,r1))
    if 2*r+2>p: bad.append(("bridge needs 2r+2<=p",))
    return bad


if __name__=="__main__":
    print("r=7 (K_8):")
    for p in range(21,61): b=check_r7(7,p); print(" p",p,"m",p+1,"OK" if not b else f"FAIL ({len(b)})")
    print("general r, first p with all of p..p+15 OK:")
    for r in range(8,17):
        ok=[p for p in range(2*r,5*r+12) if not check(r,p)]
        pm=next((p for p in ok if all(q in ok or q>=5*r+12 for q in range(p,p+16))),None)
        print(f" r={r} n={r+1}: p>={pm}  m>={pm+1}  (4n-5={4*r-1})")
