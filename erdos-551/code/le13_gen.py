# Generalised finite case check for "a saw S with alpha(S) <= r contains C_s" (section 2b, Lemma le1.3^(5)).
# Notation of section 2a: P = shortest v_1-v_x path in G[v_1..v_x], D = |P|, T = T_x = L-x+1, D' = D_{x+1}.
# If the 2a construction fails at s then D + ceil(T/2) >= s+1 and T <= s+1-D'.
# A shortest v_{x+1}-v_1 route R (order D') lies in G[v_1..v_{x+1}]; R = v_{x+1}, w_1..w_a (off P), p_c, ..., v_1.
# Minimality of P:  c <= D'-a-1,  and every P-neighbour p_e of a route vertex w_b has e <= D'-b+1.
# Independence (alpha <= r): every vertex outside P has a neighbour in every independent r-subset of P:
#   D = 2r   : shifted sets {p_1,..,p_{2b-1} odd} u {p_{2b+2},..,p_{2r} even}  <=>  neighbours p_o, p_e, o odd < e even
#   D = 2r-1 : the odd positions                                               <=>  an odd neighbour
#   D <= 2r-2: nothing is assumed (the check then refuses to conclude).
# Cycles for a tail vertex v_m (m = x+1+j, 1 <= j <= T-2) adjacent to p_i (segments reduced by pr1(i)):
#   A : P[p_1..p_i] + v_m..v_L + v_1                                     order i + q,           q in red(T-1-j)
#   C : P[p_i..p_D] + v_{x+1}..v_m                                       order D-i+1 + q,       q in red(j+1)
#   B : P[p_i<->p_c] + v_m..v_{x+1} + w_1..w_b + p_c   (link (c,b), c!=i) order |i-c|+1+b + q,   q in red(j+1)
#       links: (c,0) for P-neighbours of v_{x+1}; (c,a) for the route; (e,b) for P-neighbours of route vertex w_b.
# The adversary chooses everything; the lemma holds if in every configuration some tail vertex has no admissible
# set of P-neighbours avoiding C_s.
import math, itertools, sys
def red(l): return set(range(math.ceil(l/2)+1,l+1)) if l>=2 else {1}
def cov(D,s,T,j,links):
    tau=T-1-j; out=set()
    for i in range(1,D+1):
        ok = (s-i) in red(tau) and not(i==1 and tau==1)
        if (s-(D-i+1)) in red(j+1): ok=True
        for (c,b) in links:
            if c!=i and (s-(abs(i-c)+1+b)) in red(j+1): ok=True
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
    for D in range(2,2*r+1):
        for T in range(2,s+1):
            if D+math.ceil(T/2) < s+1: continue
            for Dp in range(2,s+2-T):
                for a in range(0,Dp-1):
                    for c in range(1,min(D,Dp-a-1)+1):
                        per=[nbr_choices(D,r,Dp-b+1) for b in range(1,a+1)]
                        if any(len(x)==0 for x in per): continue      # no such configuration
                        for nb in nbr_choices(D,r):
                            for combo in itertools.product(*per):
                                links=[(x,0) for x in nb]+[(c,a)]+[(x,b+1) for b,ch in enumerate(combo) for x in ch]
                                if not any(impossible(set(range(1,D+1))-cov(D,s,T,j,links),D,r) for j in range(1,T-1)):
                                    fails.append((D,T,Dp,nb,(c,a),combo))
    return fails
if __name__=="__main__":
    r=int(sys.argv[1]) if len(sys.argv)>1 else 7
    for s in range(4*r-1,2*r,-1):
        f=check(r,s); print(f"r={r} s={s} (4r-{4*r-s}): {'forced' if not f else f'{len(f)} open configurations'}", flush=True)
        if f: print("   e.g.",f[0]); break
