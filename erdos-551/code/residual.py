# Guaranteed contiguous interval [t+5, U*] in R_S(x,y) for P-pairs, using C1-C3, D, D' with an adversary
# choosing the hub-miss structure. All constructions are the ones validated in check_lemma.c.
# Returns U*(k,t) = min over adversarial configurations of the top of the contiguous run starting at t+5.
import sys
from functools import lru_cache
def best_run(ivs, start):
    top=start-1; changed=True
    while changed:
        changed=False
        for a,b in ivs:
            if a<=top+1 and b>top: top=b; changed=True
    return top
@lru_cache(None)
def Ustar(k,t):
    worst=10**9
    for i in range(1,2*k+1):
        for j in range(i+1,2*k+1):
            D=j-i
            base=[(t+5,2*k+2-D)]
            for ri in range(0,min(t,j-i-1)+1):
                for rj in range(0,min(t-ri,j-i-1-ri)+1):
                    if ri+rj==j-i-1:  # no h-neighbour strictly between: C2/C3 may fail; C1 then has Delta<=t+1
                        ivs=list(base);
                        worst=min(worst,best_run(ivs,t+5)); continue
                    ivs=base+[(t+5,j+1-ri),(t+5,2*k-i+2-rj)]
                    UC=best_run(ivs,t+5)
                    if UC>=worst: continue
                    oh=t-ri-rj
                    if j>2*k-1:      # y = g: D, D' not available
                        worst=min(worst,UC); continue
                    for sL in range(0,min(oh,i-1)+1):
                        sR=min(oh-sL,2*k-1-j+1)  # adversary puts the rest on the right side
                        for lam in range(0,t+1):
                            for mu in range(0,t+1-lam):
                                for e in range(1,t-lam-mu+2):
                                    if lam+mu>=j-i-1 and lam+mu>0: continue
                                    iv=list(ivs)
                                    a=i+ri+1; c=j-1-lam
                                    if c>=a: iv.append((sL+t+8, c-ri+2*k+2-j))
                                    m=j-rj-1; c2=i+1+mu
                                    if m>i and c2<=m and e<=i: iv.append((sR+t+8, 2*k+2-rj-c2+i-e))
                                    worst=min(worst,best_run(iv,t+5))
    return worst
if __name__=="__main__":
    for k in range(int(sys.argv[1]),int(sys.argv[2])+1):
        print(k,[ (t,Ustar(k,t)) for t in range(0,7) if k>=t+5], flush=True)
