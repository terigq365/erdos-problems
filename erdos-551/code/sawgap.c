// Search for saws (order n=2k+1) with alpha <= r that MISS a long cycle length.
// Objective: maximize the largest cycle length L in [3, n] that is absent.
// Lemma le1.3 says all lengths in [4r, n] are present. We look for the true threshold.
// Usage: sawgap k r iters seed
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned int u32;
int n,k,r; u32 adj[32], base[32];
static unsigned char *dp; // dp[mask*n+v]: path from min(mask) to v using exactly mask
static int rec(u32 c,int sz){ if(sz>r) return 1; if(!c) return 0; if(sz+__builtin_popcount(c)<=r) return 0;
    int v=__builtin_ctz(c); if(rec(c&~(1u<<v)&~adj[v],sz+1)) return 1; return rec(c&~(1u<<v),sz); }
int alpha_le(int rr){ (void)rr; return !rec((1u<<n)-1,0); }
u32 cyclens(){ // bitmask of cycle lengths present
  u32 L=0; size_t N=(size_t)1<<n;
  for(int s=0;s<n;s++){ // cycles whose min vertex is s
    u32 allowed=((n==32)?0xffffffffu:((1u<<n)-1)) & ~((1u<<s)-1);
    // dp over masks containing s, subset of allowed
    // reuse dp: clear relevant
    for(size_t m=0;m<N;m++){ if(!((m>>s)&1) || (m&~allowed)) continue; memset(dp+m*n,0,n); }
    dp[((size_t)1<<s)*n+s]=1;
    for(size_t m=(size_t)1<<s;m<N;m++){ if(!((m>>s)&1) || (m&~allowed)) continue;
      int pc=__builtin_popcount((u32)m);
      for(int v=0;v<n;v++){ if(!dp[m*n+v]) continue;
        if(pc>=3 && ((adj[v]>>s)&1)) L|=1u<<pc;
        u32 nb=adj[v]&allowed&~(u32)m; while(nb){int w=__builtin_ctz(nb); nb&=nb-1; dp[(m|(1u<<w))*n+w]=1;} } }
  }
  return L;
}
int score(){ u32 L=cyclens(); for(int l=n;l>=3;l--) if(!((L>>l)&1)) return l; return 0; }
int main(int argc,char**argv){
  k=atoi(argv[1]); r=atoi(argv[2]); long iters=atol(argv[3]); srand(atoi(argv[4])); n=2*k+1;
  dp=malloc(((size_t)1<<n)*n);
  memset(base,0,sizeof base);
  #define ADD(A,a,b) do{A[a]|=1u<<(b);A[b]|=1u<<(a);}while(0)
  for(int i=0;i<n;i++) ADD(base,i,(i+1)%n);
  for(int s=1;s<=k;s++) ADD(base,2*s-2,2*s);
  memcpy(adj,base,sizeof adj);
  if(argc>5 && iters==0){ // block mode: argv[5]="s1,s2,..." block sizes along backbone; cliques on each block
    int pos=0; char *p=argv[5];
    while(*p){ int sz=strtol(p,&p,10); for(int a=pos;a<pos+sz;a++) for(int b=a+1;b<pos+sz;b++) ADD(adj,a,b); pos+=sz; if(*p==',') p++; }
    u32 L=cyclens(); int al=0; for(int t=1;t<=n;t++){ int save=r; r=t; if(alpha_le(t)){al=t; r=save; break;} r=save; }
    printf("n=%d alpha=%d missing:",n,al); for(int l=3;l<=n;l++) if(!((L>>l)&1)) printf(" %d",l); printf("\n"); return 0; }
  if(iters<0){ // test mode: -iters random minimal saws; report missing lengths >= thr
    int thr=atoi(argv[5]); long T=-iters, viol=0, worst=0;
    for(long tr=0;tr<T;tr++){ memcpy(adj,base,sizeof adj);
      while(!alpha_le(r)){ int a=rand()%n,b=rand()%n; if(a!=b) ADD(adj,a,b); }
      int ord[1024],ne=0; (void)ord;
      for(int pass=0;pass<2;pass++) for(int a0=0;a0<n;a0++){ int a=(a0*7+tr)%n; for(int b=0;b<n;b++){ if(a==b||!((adj[a]>>b)&1)||((base[a]>>b)&1)) continue;
        adj[a]^=1u<<b; adj[b]^=1u<<a; if(!alpha_le(r)){ adj[a]^=1u<<b; adj[b]^=1u<<a; } } }
      u32 L=cyclens(); int mx=0; for(int l=3;l<=n;l++) if(!((L>>l)&1)) mx=l; if(mx>worst) worst=mx;
      for(int l=thr;l<=n;l++) if(!((L>>l)&1)){ viol++; break; } (void)ne; }
    printf("n=%d r=%d trials=%ld: saws missing a length >= %d: %ld; largest missing length seen: %d\n",n,r,T,thr,viol,worst); return 0; }
  // start: add random edges until alpha<=r
  while(!alpha_le(r)){ int a=rand()%n,b=rand()%n; if(a!=b) ADD(adj,a,b); }
  // minimalize: drop extra edges while alpha stays <= r
  for(int pass=0;pass<2;pass++) for(int a=0;a<n;a++) for(int b=a+1;b<n;b++){
    if(!((adj[a]>>b)&1) || ((base[a]>>b)&1)) continue;
    adj[a]^=1u<<b; adj[b]^=1u<<a; if(!alpha_le(r)){ adj[a]^=1u<<b; adj[b]^=1u<<a; } }
  int cur=score(), best=cur; u32 bestadj[32]; memcpy(bestadj,adj,sizeof adj);
  for(long it=0;it<iters;it++){
    u32 save[32]; memcpy(save,adj,sizeof adj);
    int a=rand()%n,b=rand()%n; if(a==b) continue;
    if((base[a]>>b)&1) continue;
    adj[a]^=1u<<b; adj[b]^=1u<<a;
    if(1){ int c=rand()%n,d=rand()%n; if(c!=d && !((base[c]>>d)&1)){adj[c]^=1u<<d; adj[d]^=1u<<c;} }
    if(!alpha_le(r)){ memcpy(adj,save,sizeof adj); continue; }
    int sc=score();
    if(sc>=cur || rand()%20==0){ cur=sc; if(sc>best){best=sc; memcpy(bestadj,adj,sizeof adj);} }
    else memcpy(adj,save,sizeof adj);
  }
  printf("k=%d n=%d r=%d  best largest missing cycle length = %d  (le1.3 bound 4r=%d)\n",k,n,r,best,4*r);
  for(int i=0;i<n;i++){ printf("%2d:",i+1); for(int j=0;j<n;j++) if((bestadj[i]>>j)&1 && !((base[i]>>j)&1)) printf(" %d",j+1); printf("\n"); }
}
