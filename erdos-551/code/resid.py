# Residual case k=16, t=6: h misses exactly the runs right of x and left of y (rho_i + rho_j = 6),
# x=v_{7+rho}, y=v_{20+rho}. Check orders 17..22 exist for random/adversarial g-miss sets.
import random, sys
sys.setrecursionlimit(10000)
k=16; n=2*k+1
def build(hm, gm):
    adj=[set() for _ in range(n+1)]
    def e(a,b): adj[a].add(b); adj[b].add(a)
    for i in range(1,n): e(i,i+1)
    e(n,1)
    for s in range(1,k+1): e(2*s-1,2*s+1)
    h,g=n,n-1
    for v in range(1,n+1):
        if v!=h and v not in hm: e(h,v)
        if v!=g and v not in gm: e(g,v)
    return adj
def has(adj,x,y,L):
    seen={x}
    def dfs(v,c):
        if c==L: return v==y
        if v==y: return False
        for w in adj[v]:
            if w not in seen:
                seen.add(w)
                if dfs(w,c+1): return True
                seen.discard(w)
        return False
    return dfs(x,1)
random.seed(1); bad=0; tot=0
for rho in range(7):
    i=7+rho; j=20+rho; hm=set(range(i+1,i+1+rho))|set(range(j-(6-rho),j))
    forced={n-2,n}  # v_{2k-1}, h are forced neighbours of g
    cands=[v for v in range(1,n-1) if v not in forced]
    trials=[set(range(j-6,j))] + [set(random.sample(cands,6)) for _ in range(60)]
    for gm in trials:
        adj=build(hm,gm); tot+=1
        for L in range(17,23):
            if not has(adj,i,j,L): bad+=1; print('FAIL',rho,sorted(gm),L)
print('configs',tot,'failures',bad)
