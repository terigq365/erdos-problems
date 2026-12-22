import numpy as np, math
N=10**8
spf=np.zeros(N+1,dtype=np.int32)
for p in range(2,int(N**0.5)+1):
    if spf[p]==0:
        idx=np.arange(p*p,N+1,p); sub=spf[idx]; spf[idx[sub==0]]=p
m=np.arange(N+1,dtype=np.int64)
val=np.where(spf>0, m+spf, 0); val[:4]=0
F=np.maximum.accumulate(np.concatenate(([0],val[:-1])))
n=np.arange(N+1,dtype=np.float64)
U=(np.sqrt(np.maximum(n,1))-(F-n))/(np.maximum(n,2)**0.25*np.log(np.maximum(n,2)))
print("u      model P(U>u)   [1e6,1e7)   [1e7,1e8)")
for u in [0.1,0.2,0.3,0.5,0.7,1.0,1.3]:
    a=np.mean(U[10**6:10**7]>u); b=np.mean(U[10**7:]>u)
    print(f"{u:.1f}    {math.exp(-2*u*u):.4f}        {a:.4f}      {b:.4f}")
