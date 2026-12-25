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
def intervals_r7(k,t):
    U=min(k+6,(3*k-t+1)//2)
    # residual lemma: exhaustive over all h- and g-miss sets with explicit two-hub paths (resexact.c)
    U=max(U,{(13,6):18,(12,5):17,(12,6):17,(11,5):16,(11,6):17,(10,4):15}.get((k,t),0))
    lowP = t+4 if k<=13 else t+5
    if (k,t) in EXACT: return EXACT[(k,t)]
    if (k,t)==(11,6): lowP=t+3     # order 9 for every P-pair: exact DFS over all miss sets (ord9.c, ord9g.c)   # P-pair lower end t+4: exhaustive over all h-miss sets, k<=13 (lowend.c)
    return [("P",lowP,U),("H",t+3,k+6)]
# Lemma E (section 4): Case 4.1 in the equality case l1 = 2(r-r1)+2, with u2 chosen to minimise l1.
# (alpha) |N_S(u1)| <= p/2: by ErGa1 every two vertices of B are joined by a path of order >= floor(p/2)+1, and two saw
#         vertices with distinct B-neighbours exist; this is the Case 3 inequality with r1 <= (r+1)/2.
# (beta)  |N_S(u1)| > p/2: x1 can avoid x2 and the <= BADMAX[(k,t)] partners of x2 lacking order LOWX[(k,t)]
#         (code/ordfail.c), so the P-pair gets the extra order LOWX.
LOWX={(9,5):6}; BADMAX={(9,5):3}
def lemmaE(r,p,k,t,r1,l1,ivs):
    l=p//2+1
    alpha=all(b-a>=2*r1-1 and a+2*r1<=p+1<=b+l for (ty,a,b) in ivs)
    if (k,t) not in LOWX or (p//2+1)-1-BADMAX[(k,t)]<1: return False
    beta=all(b-min(a,LOWX[(k,t)] if ty=="P" else a)>=2*r1-1 and min(a,LOWX[(k,t)] if ty=="P" else a)+l1+2*r1-1<=p+1<=b+l+l1-1 for (ty,a,b) in ivs)
    return alpha and beta
def check_r7(r,p,verbose=False):
    bad=[]
    if p+1 < (4*r-7 if r==7 else 4*r-2): bad.append(("le1.3 needs p+1>=4r-7 (r=7)",))   # le1.3 family (section 2b); r=7, s>=21: le13_csp.py
    for k in range(1,(p-1)//2+1):
        for d in range(p-r, 2*k+1):
            t=2*k-d
            if t<0: continue
            if not (k>=t+5) and (k,t) not in EXACT: bad.append(("k>=t+5",k,t)); continue   # Lemma Z needs k>=t+5; exact data does not
            if 3*d < 2*(2*k+1): bad.append(("super",k,d))
            ivs=intervals_r7(k,t)
            # Case 1: [2,2k+1] with chopping K=2r on [1,l], l>=max(1,p-2k)
            for l in range(max(2,p-2*k),p+2):
                a,b=2,2*k+1
                if not(b-a>=2*r-1 and a+2*r<=p+1<=b+l): bad.append(("C1",k,t,l))
            # Case 2: lux [t+6,2k+1], r1 <= (r+1)//2, l >= max(2,p-2k)
            for r1 in range(1,(r+1)//2+1):
                for l in range(max(2,p-2*k),p+2):
                    a,b=t+6,2*k+1
                    if not(b-a>=2*r1-1 and a+2*r1<=p+1<=b+l): bad.append(("C2",k,t,r1,l))
            # Case 3: r1 <= r//2, path l >= floor(p/2)+1 ; any pair type
            for r1 in range(1,r//2+1):
                l=p//2+1
                for (ty,a,b) in ivs:
                    if not(b-a>=2*r1-1 and a+2*r1<=p+1<=b+l): bad.append(("C3",ty,k,t,r1))
            # Case 4.1: r1<=(r+1)//2, r1+r2<=r+1, 2<=l1<=min(2r2+1, 2(r-r1)+2), l>=floor(p/2)+1
            for r1 in range(1,(r+1)//2+1):
                for r2 in range(1,r+2-r1):
                    for l1 in range(2,min(2*r2+1,2*r+2-2*r1)+1):   # l1 <= 2(r-r1)+2 (section 4)
                        l=p//2+1
                        for (ty,a,b) in ivs:
                            if not(b-a>=2*r1-1 and a+l1+2*r1-1<=p+1<=b+l+l1-1):
                                if l1==2*(r-r1)+2 and lemmaE(r,p,k,t,r1,l1,ivs): continue
                                bad.append(("C4.1",ty,k,t,r1,r2,l1))
            # Case 4.2: r1<=(r+1)//2, path l>=p
            for r1 in range(1,(r+1)//2+1):
                for (ty,a,b) in ivs:
                    if not(b-a>=2*r1-1 and a+2*r1<=p+1<=b+p): bad.append(("C4.2",ty,k,t,r1))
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
