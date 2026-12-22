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
d=np.sqrt(np.maximum(n,1))-(F-n)
for lo in [10**5,10**6,10**7]:
    hi=10*lo if lo<10**7 else N
    s=d[lo:hi]; nn=n[lo:hi]; q=nn**0.25
    a=s/q; b=s/(q*np.log(nn))
    print(f"[{lo:.0e},{hi:.0e}) d/n^1/4: median {np.median(a):.3f} p10 {np.percentile(a,10):.3f} p90 {np.percentile(a,90):.3f} min {a.min():.4f} | d/(n^1/4 log n): median {np.median(b):.4f} p10 {np.percentile(b,10):.4f} p90 {np.percentile(b,90):.4f}")
