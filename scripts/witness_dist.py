import numpy as np, sys, time, math
def primes_upto(n):
    s=np.ones(n+1,bool); s[:2]=False
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]
SP=primes_upto(200000)
def primes_in(lo,hi):  # primes in [lo,hi)
    s=np.ones(hi-lo,bool)
    for q in SP[SP*SP<hi]:
        st=max(q*q,((lo+q-1)//q)*q); s[st-lo::q]=False
    if lo<2: s[:2-lo]=False
    return lo+np.nonzero(s)[0]
def candidates(N,cnt):
    out=[];lo=N
    while sum(len(o) for o in out)<cnt:
        L=max(cnt*int(2.5*math.log(lo)),10**5)
        pr=primes_in(lo,lo+L); out.append(pr+1); lo+=L
    c=np.concatenate(out); c=c[c>=N+1][:cnt]; return c.astype(np.int64)
def W(ns):
    ns=np.asarray(ns,np.int64); hi=int(ns.max()); w=np.zeros(len(ns),np.int32)
    ps=SP[SP*SP<=int(ns.min())]   # p<=sqrt(n) for all n in window (+ handle edge below)
    ps=SP[SP*SP<=hi]
    for p in ps:
        p=int(p); ok=(p*p<=ns); k=ns//p; r=ns%p
        klo=int(k.min()); khi=int(k.max())+1
        # mf[k] = smallest prime factor < p of k, else big
        mf=np.full(khi-klo,1<<30,np.int32)
        for q in SP[SP<p][::-1]:   # descending so smallest overwrites
            q=int(q); st=((klo+q-1)//q)*q; mf[st-klo::q]=q
        good=ok&(r!=0)&(mf[k-klo]>r)  # k>=p automatic since p<=sqrt(n)
        w+=good
    return w
if __name__=="__main__":
    N=int(float(sys.argv[1])); cnt=int(sys.argv[2]); t=time.time()
    ns=candidates(N,cnt); w=W(ns)
    np.savez(f"/private/tmp/claude-501/s/166759007862/scratchpad/par/w_{sys.argv[1]}_{cnt}.npz",n=ns,w=w)
    print(N,cnt,ns[0],ns[-1],w.mean(),w.var(),w.min(),ns[w.argmin()],time.time()-t)
