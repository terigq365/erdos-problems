// Exhaustive: all hub non-neighbour sets of size exactly t for both hubs (minimal saw otherwise).
// Reports max over configs and pairs x!=y of (c - t), where c = least value with [c, d] inside R_S(x,y), d = 2k - t.
// Usage: sawx k t
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
int n,k,t; u64 base[32], adj[32]; unsigned char *seen;
void addE(u64*A,int a,int b){ if(a==b) return; A[a]|=1ULL<<b; A[b]|=1ULL<<a; }
int eval(int *wx,int *wy,int *wc){
  int d=2*k-t, worst=-1000; size_t N=(size_t)1<<n;
  for(int x=0;x<n;x++){
    memset(seen,0,N*n); seen[((size_t)1<<x)*n+x]=1; u64 R[32]; memset(R,0,sizeof R);
    for(size_t m=1;m<N;m++){ if(!(m>>x&1)) continue;
      for(int v=0;v<n;v++){ if(!seen[m*n+v]) continue; R[v]|=1ULL<<__builtin_popcountll(m);
        u64 nb=adj[v]&~(u64)m; while(nb){int w=__builtin_ctzll(nb); nb&=nb-1; seen[(m|(1ULL<<w))*n+w]=1;} } }
    for(int y=0;y<n;y++){ if(y==x) continue; int c;
      if(!(R[y]>>d&1)) c=999; else { c=d; while(c>=2 && (R[y]>>c&1)) c--; c++; }
      if(c-t>worst){worst=c-t;*wx=x;*wy=y;*wc=c;} } }
  return worst;
}
int main(int argc,char**argv){
  k=atoi(argv[1]); t=atoi(argv[2]); n=2*k+1;
  seen=malloc(((size_t)1<<n)*n);
  memset(base,0,sizeof base);
  for(int i=0;i<n;i++) addE(base,i,(i+1)%n);
  for(int s=1;s<=k;s++) addE(base,2*s-2,2*s);
  int h1=n-1,h2=n-2; int c1[32],n1=0,c2[32],n2=0;
  for(int v=0;v<n;v++){ if(v!=h1 && !(base[h1]>>v&1)) c1[n1++]=v; if(v!=h2 && !(base[h2]>>v&1)) c2[n2++]=v; }
  int worst=-1000; long long cnt=0;
  for(u64 A=0;A<(1ULL<<n1);A++){ if(__builtin_popcountll(A)!=t) continue;
    for(u64 B=0;B<(1ULL<<n2);B++){ if(__builtin_popcountll(B)!=t) continue;
      memcpy(adj,base,sizeof adj);
      int nonA[32]={0},nonB[32]={0};
      for(int i=0;i<n1;i++) if(A>>i&1) nonA[c1[i]]=1;
      for(int i=0;i<n2;i++) if(B>>i&1) nonB[c2[i]]=1;
      for(int v=0;v<n;v++){ if(v!=h1 && !nonA[v]) addE(adj,h1,v); if(v!=h2 && !nonB[v]) addE(adj,h2,v); }
      // hub-hub edge is backbone; degrees: check both >= d
      int x,y,c; int w=eval(&x,&y,&c); cnt++;
      if(w>worst){ worst=w; printf("new worst %d: x=v%d y=v%d c=%d  nonA=",w,x+1,y+1,c);
        for(int v=0;v<n;v++) if(nonA[v]) printf("v%d ",v+1); printf(" nonB="); for(int v=0;v<n;v++) if(nonB[v]) printf("v%d ",v+1); printf("\n"); fflush(stdout);} } }
  printf("k=%d t=%d configs=%lld worst c-t=%d\n",k,t,cnt,worst);
}
