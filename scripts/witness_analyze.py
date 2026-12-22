import numpy as np, math, glob
from math import lgamma, exp, log, erf, sqrt
def pois_cdf(t,mu): return sum(exp(-mu+j*log(mu)-lgamma(j+1)) for j in range(int(t)+1))
def norm_cdf(x): return 0.5*(1+erf(x/sqrt(2)))
files=sorted(glob.glob('w_1e*_*.npz')+glob.glob('w_3e*_*.npz'),key=lambda f:float(f.split('_')[1]))
rows=[]
print('N cnt median_n mu var var/mu var/mu^2 min q1e-4 q1e-3 z_min')
for f in files:
    d=np.load(f); n,w=d['n'],d['w']; mu=w.mean(); v=w.var(); nm=float(np.median(n))
    q4=np.quantile(w,1e-4); q3=np.quantile(w,1e-3)
    rows.append((nm,mu,v,w.min(),q4,q3))
    print(f.split('_')[1],len(w),'%.3g'%nm,'%.1f'%mu,'%.1f'%v,'%.2f'%(v/mu),'%.4f'%(v/mu**2),w.min(),q4,q3,'%.2f'%((w.min()-mu)/sqrt(v)))
    if len(w)>=200000 or f.endswith('1e10_20000.npz'):
        print('   lower tail: t  emp  Poisson(mu)  Normal(mu,var)  Var/mu^2-cheb')
        for frac in [0.3,0.4,0.5,0.6,0.7,0.8]:
            t=int(frac*mu); e=(w<=t).mean()
            print('   %4d %.2e %.2e %.2e %.2e'%(t,e,pois_cdf(t,mu),norm_cdf((t+0.5-mu)/sqrt(v)),min(1,v/(mu-t)**2)))
R=np.array(rows); x=np.log(R[:,0])
for j,name in [(1,'mu'),(2,'var'),(3,'min'),(4,'q1e-4')]:
    a,b=np.polyfit(x,np.log(R[:,j]),1); print('fit %s ~ %.3g n^%.3f'%(name,exp(b),a))
# mu vs sqrt(n)/log^2 n
print('mu*log^2n/sqrt n:',[round(r[1]*log(r[0])**2/sqrt(r[0]),2) for r in R])
print('mu*log n/sqrt n:',[round(r[1]*log(r[0])/sqrt(r[0]),3) for r in R])
