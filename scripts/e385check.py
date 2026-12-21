# Independent check: compute F(n) = max{m + minFac(m) : m < n composite} directly, and list n with F(n) <= n.
N=2000000
lpf=list(range(N+1))
for i in range(2,int(N**.5)+1):
    if lpf[i]==i:
        for j in range(i*i,N+1,i):
            if lpf[j]==j: lpf[j]=i
F=0; bad=[]
for n in range(5,N+1):
    m=n-1
    if m>=4 and lpf[m]!=m: F=max(F,m+lpf[m])   # include m = n-1 when it is composite
    if F<=n: bad.append(n)
print("count",len(bad),"last",bad[-5:])
