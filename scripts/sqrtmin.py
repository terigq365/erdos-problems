import numpy as np
N=10**8
spf=np.zeros(N+1,dtype=np.int32)
for p in range(2,int(N**0.5)+1):
    if spf[p]==0:
        idx=np.arange(p*p,N+1,p); sub=spf[idx]; spf[idx[sub==0]]=p
m=np.arange(N+1,dtype=np.int64)
val=np.where(spf>0, m+spf, 0); val[:4]=0
F=np.maximum.accumulate(np.concatenate(([0],val[:-1])))
n=np.arange(N+1,dtype=np.float64)
r=(F-n)/np.sqrt(np.maximum(n,1))
k=10**3
while k<N:
    lo,hi=k,min(2*k,N); s=r[lo:hi]; i=int(np.argmin(s))
    print(f"[{lo},{hi}) min {s[i]:.4f} at n={lo+i}  (#<0.3: {int((s<0.3).sum())})")
    k*=2
