# Erdős 430: n is "bad" if every m in (1, n) whose prime factors all exceed n - m is prime.
# m = n - d is a term iff its least prime factor exceeds d. Find, per n, the least d giving a composite term.
import sys
N=int(sys.argv[1])
lpf=list(range(N+1))
for i in range(2,int(N**.5)+1):
    if lpf[i]==i:
        for j in range(i*i,N+1,i):
            if lpf[j]==j: lpf[j]=i
bad=[]; worst=(0,0)
for n in range(4,N+1):
    d=1; found=None
    while d < n-1:
        m=n-d
        if lpf[m]>d and lpf[m]!=m: found=d; break
        if (d+1)*(d+1) > m: break    # composite m with lpf > d needs m > d^2
        d+=1
    if found is None: bad.append(n)
    elif found>worst[0]: worst=(found,n)
print("bad n (all terms prime):", bad[-20:], "count", len(bad))
print("largest least-d needed:", worst)
