# Theorem B check: fraction of n <= N with F(n) - n < c*log n, for a few c.
import math
N=2000000
lpf=list(range(N+1))
for i in range(2,int(N**.5)+1):
    if lpf[i]==i:
        for j in range(i*i,N+1,i):
            if lpf[j]==j: lpf[j]=i
F=0; cnt={0.17:0,0.5:0,1.0:0,2.0:0}; tot=0
for n in range(5,N+1):
    m=n-1
    if m>=4 and lpf[m]!=m: F=max(F,m+lpf[m])
    if n>=1000:
        tot+=1; g=F-n; L=math.log(n)
        for c in cnt:
            if g < c*L: cnt[c]+=1
print("n in [1000, 2e6]:", {c: "%.5f"%(v/tot) for c,v in cnt.items()})
