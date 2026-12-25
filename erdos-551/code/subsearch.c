// Complete search on the sub-structure of a le1.3 configuration (section 2b, le1.3^(8)).
// Vertices: p_1..p_D (shortest v_1-v_x path, induced), tail v_{x+1}..v_L, optional route vertices.
// Known edges: P, tail backbone, saw chords v_{2s-1}v_{2s+1} inside v_x..v_L, v_x v_{x+1}, v_L v_1, links.
// Forbidden: extra P-P edges (P is induced); route-vertex edges to p_e with e > cap (minimality of P).
// Search (as sawsearch.c) for a graph containing these with alpha <= r and no C_s.  None => configuration impossible.
// Usage: [CAP=c] subsearch D T xpar r s c1 b1 [c2 b2 ...]  (link: v_{x+1} reaches p_c via b route vertices, b >= 0 vertices in a chain;
//        CAP = largest P-position a route vertex may see, D'-b+1 by minimality of P; default D, i.e. no restriction)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned int u32;
int N,R,S; u32 adj[32],forb[32]; long nodes=0;
static int dfs(int v,int target,u32 used,int len){
  if(len==S) return (adj[v]>>target)&1;
  u32 cand=adj[v]&~used;
  while(cand){ int w=__builtin_ctz(cand); cand&=cand-1; if(w==target) continue;
    if(dfs(w,target,used|(1u<<w),len+1)) return 1; }
  return 0; }
static int cycle_through(int a,int b){ return dfs(b,a,(1u<<a)|(1u<<b),2); }
static int ind(u32 cand,int need,int *out,int depth){
  if(need==0) return 1;
  while(cand){ if(__builtin_popcount(cand)<need) return 0; int v=__builtin_ctz(cand); cand&=cand-1;
    out[depth]=v; if(ind(cand&~adj[v],need-1,out,depth+1)) return 1; }
  return 0; }
static int search(){
  nodes++; if((nodes&0xFFFFF)==0) fprintf(stderr,"nodes %ld\n",nodes);
  int I[16]; u32 all=(N==32)?0xFFFFFFFFu:((1u<<N)-1);
  if(!ind(all,R+1,I,0)) return 1;
  int pa[64],pb[64],np=0;
  for(int i=0;i<=R;i++) for(int j=i+1;j<=R;j++){ int a=I[i],b=I[j]; if(!(forb[a]>>b&1)){ pa[np]=a; pb[np]=b; np++; } }
  int added[64]; int na=0; int ok=0;
  for(int e=0;e<np && !ok;e++){ int a=pa[e],b=pb[e];
    adj[a]|=1u<<b; adj[b]|=1u<<a;
    if(!cycle_through(a,b)){ if(search()) ok=1; }
    if(!ok){ adj[a]&=~(1u<<b); adj[b]&=~(1u<<a); forb[a]|=1u<<b; forb[b]|=1u<<a; added[na++]=e; } }
  if(!ok) for(int q=0;q<na;q++){ int a=pa[added[q]],b=pb[added[q]]; forb[a]&=~(1u<<b); forb[b]&=~(1u<<a); }
  return ok; }
#define E(a,b) {adj[a]|=1u<<(b); adj[b]|=1u<<(a);}
#define F(a,b) {forb[a]|=1u<<(b); forb[b]|=1u<<(a);}
int main(int argc,char**argv){ int D=atoi(argv[1]),T=atoi(argv[2]),xpar=atoi(argv[3]); R=atoi(argv[4]); S=atoi(argv[5]); int cap=getenv("CAP")?atoi(getenv("CAP")):D;
  int nl=(argc-6)/2; int nroute=0; for(int q=0;q<nl;q++) nroute+=atoi(argv[7+2*q]);
  N=D+(T-1)+nroute; if(N>32){ printf("too big\n"); return 1; }
  memset(adj,0,sizeof adj); memset(forb,0,sizeof forb);
  // p_i -> index i-1; tail vertex v_{x+1+j} (j=0..T-2) -> index D+j; global parity of v_{x+1+j} = xpar+1+j
  for(int i=0;i+1<D;i++) E(i,i+1);
  for(int i=0;i<D;i++) for(int k=i+2;k<D;k++) F(i,k);
  int vx=D-1; E(vx,D);                     // v_x v_{x+1}
  for(int j=0;j+1<T-1;j++) E(D+j,D+j+1);   // tail backbone
  E(D+T-2,0);                              // v_L v_1
  // chords between global odd indices two apart within v_x..v_L : v_x has parity xpar
  #define IDX(g) ((g)==0?vx:D+(g)-1)        // g = offset from x (0 = v_x)
  for(int g=0; g+2<=T-1; g++) if(((xpar+g)&1)==1) E(IDX(g),IDX(g+2));
  int nxt=D+T-1;
  for(int q=0;q<nl;q++){ int c=atoi(argv[6+2*q]), b=atoi(argv[7+2*q]);
    if(b==0) E(D,c-1) else { int prev=D; for(int q2=0;q2<b;q2++){ int w=nxt++; E(prev,w); for(int e=1;e<=D;e++) if(e>cap) F(w,e-1); prev=w; } E(prev,c-1); } }
  if(nxt!=N){ printf("route count mismatch\n"); return 1; }
  // sanity: base must not already contain C_s
  for(int a=0;a<N;a++) for(int b=a+1;b<N;b++) if(adj[a]>>b&1) if(cycle_through(a,b)){ printf("base already has C_%d\n",S); return 0; }
  int f=search();
  printf("D=%d T=%d xpar=%d r=%d s=%d N=%d: %s (nodes %ld)\n",D,T,xpar,R,S,N,f?"ADVERSARY GRAPH EXISTS":"impossible",nodes);
}
