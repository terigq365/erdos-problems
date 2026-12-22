import numpy as np, math
N=10**8
spf=np.zeros(N+1,dtype=np.int32)
for p in range(2,int(N**0.5)+1):
    if spf[p]==0:
        idx=np.arange(p*p,N+1,p); sub=spf[idx]; spf[idx[sub==0]]=p
m=np.arange(N+1,dtype=np.int64)
val=np.where(spf>0, m+spf, 0)          # composite m -> m+minFac
val[:4]=0
F=np.maximum.accumulate(np.concatenate(([0],val[:-1])))  # F(n)=max over m<n
n=np.arange(N+1,dtype=np.float64)
r=(F-n)/np.sqrt(np.maximum(n,1))
for lo,hi in [(10**4,10**5),(10**5,10**6),(10**6,10**7),(10**7,10**8)]:
    s=r[lo:hi]
    print(f"[{lo:.0e},{hi:.0e}) median {np.median(s):.3f}  frac<0.5 {np.mean(s<0.5):.4f}  frac<0.8 {np.mean(s<0.8):.4f}  frac<0.9 {np.mean(s<0.9):.4f} max {s.max():.4f}")
