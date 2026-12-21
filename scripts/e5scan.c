/* E5 endpoint scan for Erdos 317/311.
   For each prime power u in [7, N], n = u-1 (run endpoint). Walk the primes q in (n/2, n] upward from
   the smallest; residue r = lcm(1..n)/q mod q. A witness is r not in {1, q-1}.
   Reports how far up the list the first witness is (1 = smallest prime above n/2), and the endpoints
   where the smallest prime fails. Also tests the largest prime <= n. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static int *pr; static int np;
static uint64_t resid(int n, int q){           /* lcm(1..n)/q mod q */
  uint64_t acc=1;
  for(int i=0;i<np && pr[i]<=n;i++){
    int r=pr[i]; if(r==q) continue;
    uint64_t e=r;
    if((uint64_t)r*r<=(uint64_t)n){ while(e*r<=(uint64_t)n) e*=r; }
    acc=acc*(e%q)%q;
  }
  return acc;
}
int main(int argc,char**argv){
  int N=atoi(argv[1]);
  char *s=calloc(N+2,1); pr=malloc(sizeof(int)*(N/2+10)); np=0;
  for(int i=2;i<=N;i++){ if(!s[i]){pr[np++]=i; for(long j=(long)i*i;j<=N;j+=i) s[j]=1;} }
  long ends=0, failfirst=0, failboth=0, faillargest=0; int maxidx=0, maxidx_n=0;
  for(int i=0;i<np;i++){
    for(long u=pr[i]; u<=N; u*=pr[i]){
      if(u<7) continue;
      int n=(int)u-1; ends++;
      int lo=0,hi=np; while(lo<hi){int m=(lo+hi)/2; if(2L*pr[m]>n) hi=m; else lo=m+1;}   /* first prime > n/2 */
      int idx=0, k=lo;
      while(k<np && pr[k]<=n){
        int q=pr[k]; idx++;
        uint64_t r = (q==2)? 0 : resid(n,q);
        int bad = (q<5) || r==1 || r==(uint64_t)(q-1);
        if(!bad) break;
        if(idx==1){ failfirst++; printf("first-fails n=%d q=%d r=%s\n",n,q, r==1?"+1":"-1"); }
        k++;
      }
      if(k>=np || pr[k]>n){ printf("NO WITNESS n=%d\n",n); }
      if(idx>=3) failboth++;
      if(idx>maxidx){maxidx=idx; maxidx_n=n;}
      int hiq=pr[hi>0?0:0]; (void)hiq;
      /* largest prime <= n */
      int a=0,b=np; while(a<b){int m=(a+b)/2; if(pr[m]<=n) a=m+1; else b=m;}
      int ql=pr[a-1]; uint64_t rl=resid(n,ql);
      if(ql>=5 && (rl==1||rl==(uint64_t)(ql-1))) faillargest++;
    }
  }
  printf("N=%d endpoints=%ld smallest-prime-fails=%ld needs>=3rd=%ld max-index=%d (at n=%d) largest-prime-fails=%ld\n",
         N,ends,failfirst,failboth,maxidx,maxidx_n,faillargest);
  return 0;
}
