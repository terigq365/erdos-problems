import numpy as np, math
from math import lgamma, exp, log, sqrt, erf
d=np.load('w_full.npz'); n,w=d['n'],d['w']
# local mean/var in bins of 2000 consecutive candidates; compare counts of W<=t with models
B=2000; m=len(n)//B*B
nb=n[:m].reshape(-1,B); wb=w[:m].reshape(-1,B).astype(float)
mu=wb.mean(1); var=wb.var(1)
print('pooled var/mu (local bins, n>1e5):', (var/mu)[nb[:,0]>1e5].mean())
def pois(t,m): return sum(exp(-m+j*log(m)-lgamma(j+1)) for j in range(t+1))
def nrm(t,m,v): return 0.5*(1+erf((t+0.5-m)/sqrt(v)))
print('t  observed  E_Poisson  E_Normal(0.82mu)  E_Cheb  [over all candidates <=1.06e7]')
for t in [0,1,2,3,5,8]:
    obs=(w[:m]<=t).sum()
    ep=sum(B*pois(t,x) for x in mu); en=sum(B*nrm(t,x,0.82*x) for x in mu)
    ec=sum(B*min(1,0.82*x/(x-t)**2) if x>t else B for x in mu)
    print(t,obs,'%.1f'%ep,'%.1f'%en,'%.0f'%ec)
# extrapolate with mu(n)=4.3 sqrt n/log^2 n, candidate density 1/log n (n even, n-1 prime ~ 1/log n per integer... per even step 2/log n)
def tailsum(f,X,Y,steps=4000):
    xs=np.exp(np.linspace(log(X),log(Y),steps)); s=0
    for a,b in zip(xs[:-1],xs[1:]):
        x=sqrt(a*b); s+=f(4.3*sqrt(x)/log(x)**2)*(b-a)/log(x)
    return s
for X,Y in [(1e7,1e30),(1e10,1e30)]:
    print('expected #W=0 in (%.0e,%.0e): Poisson %.2e  Normal %.2e  Cheb %.2e'%(X,Y,
      tailsum(lambda m:exp(-m),X,Y),tailsum(lambda m:0.5*(1+erf((0.5-m)/sqrt(0.82*m))),X,Y),tailsum(lambda m:0.82/m,X,Y)))
for x in [1e8,1e10,1e12]:
    print('Cheb count up to %.0e: %.3g  ; sqrt(x)=%.3g'%(x,tailsum(lambda m:min(1,0.82/m),1e3,x),sqrt(x)))
