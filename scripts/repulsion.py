import numpy as np, math, sys
N0, N1 = int(sys.argv[1]), int(sys.argv[2])
K = N1//2 + 2
spf = np.zeros(K, dtype=np.int32)
for i in range(2, int(K**0.5)+1):
    if spf[i]==0:
        idx = np.arange(i*i, K, i); sel = spf[idx]==0; spf[idx[sel]] = i
z = np.nonzero(spf==0)[0]; spf[z] = z   # primes (and 0,1)
isp = (spf == np.arange(K)) & (np.arange(K) >= 2)
n = np.arange(N0, N1, 2, dtype=np.int64)
n = n[isp[(n-1)//1][:] if False else np.array([isp[v] for v in []],dtype=bool)] if False else n
# candidates: n even with n-1 prime (n-1 < K? no: n-1 up to N1); use a separate prime test via sieve up to N1
P = np.ones(N1+1, dtype=bool); P[:2]=False
for i in range(2, int(N1**0.5)+1):
    if P[i]: P[i*i::i]=False
n = n[P[n-1]]
primes = np.nonzero(P[:int(int(math.sqrt(N1)))+1])[0]
r0 = int(int(math.sqrt(N0)))
# dyadic scales of p
edges = [2]
while edges[-1] < r0: edges.append(edges[-1]*2)
edges[-1] = r0
W = np.zeros((len(edges)-1, len(n)), dtype=np.int32)
for p in primes:
    if p > r0: break
    k = n // p; r = n % p
    w = (r > 0) & (spf[k] > r) & (k >= p)
    j = np.searchsorted(edges, p, side='right') - 1
    j = min(j, len(edges)-2)
    W[j] += w
tot = W.sum(0)
print("candidates", len(n), "bad", int((tot==0).sum()))
print("scale  P-range       mean W   P(W=0)")
for j in range(len(edges)-1):
    print(j, edges[j], edges[j+1], round(W[j].mean(),2), round((W[j]==0).mean(),4))
# repulsion test: for each pair of scales, P(W_j=0 and W_k=0) vs product
print("pairs (j,k): obs P(both 0) / product of marginals")
J = [j for j in range(len(edges)-1) if 0.001 < (W[j]==0).mean() < 0.999]
for a in J:
    for b in J:
        if b <= a: continue
        pa=(W[a]==0).mean(); pb=(W[b]==0).mean(); pab=((W[a]==0)&(W[b]==0)).mean()
        print(a,b, round(pab/(pa*pb),3))
print("--- same test within each class of n mod 210 (averaged) ---")
cls = n % 210
for a,b in [(3,5),(4,6),(5,6),(3,6),(5,7)]:
    num=0; den=0
    for c in np.unique(cls):
        s = cls==c
        if s.sum() < 500: continue
        pa=(W[a][s]==0).mean(); pb=(W[b][s]==0).mean(); pab=((W[a][s]==0)&(W[b][s]==0)).mean()
        num += pab*s.sum(); den += pa*pb*s.sum()
    print(a,b, round(num/den,3))
