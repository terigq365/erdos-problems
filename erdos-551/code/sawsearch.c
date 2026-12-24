// Search for a saw of order L (odd) with alpha <= r and no cycle of order s.
// Backtracking: pick an independent (r+1)-set, branch on which non-forbidden pair becomes an edge;
// after a branch fails the pair is forbidden (stays a non-edge) for later branches.
// Usage: sawsearch L r s
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned int u32;
int L,R,S; u32 adj[32]; u32 forb[32]; long nodes=0;
// does a cycle of order S pass through edge (a,b)? DFS for a path b -> a of order S avoiding nothing else
static int dfs(int v,int target,u32 used,int len){ // len = vertices on path so far
  if(len==S) return (adj[v]>>target)&1;
  u32 cand=adj[v]&~used;
  while(cand){ int w=__builtin_ctz(cand); cand&=cand-1;
    if(w==target) continue;
    if(dfs(w,target,used|(1u<<w),len+1)) return 1; }
  return 0; }
static int cycle_through(int a,int b){ return dfs(b,a,(1u<<a)|(1u<<b),2); }
static int has_cycle(){ for(int a=0;a<L;a++) for(int b=a+1;b<L;b++) if(adj[a]>>b&1) if(cycle_through(a,b)) return 1; return 0; }
// find independent set of size R+1; store in out
static int ind(u32 cand,int need,int *out,int depth){
  if(need==0) return 1;
  while(cand){ if(__builtin_popcount(cand)<need) return 0; int v=__builtin_ctz(cand); cand&=cand-1;
    out[depth]=v; if(ind(cand&~adj[v],need-1,out,depth+1)) return 1; }
  return 0; }
static int search(){
  nodes++; if((nodes&0xFFFFF)==0){ fprintf(stderr,"nodes %ld\n",nodes); }
  int I[16];
  if(!ind((1u<<L)-1,R+1,I,0)) return 1; // alpha <= R : counterexample
  // candidate pairs in I that are not forbidden
  int pa[64],pb[64],np=0;
  for(int i=0;i<=R;i++) for(int j=i+1;j<=R;j++){ int a=I[i],b=I[j]; if(!(forb[a]>>b&1)){ pa[np]=a; pb[np]=b; np++; } }
  int added[64]; int na=0; int ok=0;
  for(int e=0;e<np && !ok;e++){ int a=pa[e],b=pb[e];
    adj[a]|=1u<<b; adj[b]|=1u<<a;
    if(!cycle_through(a,b)){ if(search()) ok=1; }
    if(!ok){ adj[a]&=~(1u<<b); adj[b]&=~(1u<<a); forb[a]|=1u<<b; forb[b]|=1u<<a; added[na++]=e; }
  }
  if(!ok) for(int q=0;q<na;q++){ int a=pa[added[q]],b=pb[added[q]]; forb[a]&=~(1u<<b); forb[b]&=~(1u<<a); }
  return ok; }
int main(int argc,char**argv){ L=atoi(argv[1]); R=atoi(argv[2]); S=atoi(argv[3]);
  memset(adj,0,sizeof adj); memset(forb,0,sizeof forb);
  for(int i=0;i<L;i++){ int j=(i+1)%L; adj[i]|=1u<<j; adj[j]|=1u<<i; }
  for(int i=0;i+2<L;i+=2){ adj[i]|=1u<<(i+2); adj[i+2]|=1u<<i; }
  if(has_cycle()){ printf("L=%d r=%d s=%d: base saw already has C_s -> none\n",L,R,S); return 0; }
  int f=search();
  printf("L=%d r=%d s=%d: %s (nodes %ld)\n",L,R,S,f?"COUNTEREXAMPLE FOUND":"none",nodes);
  if(f){ for(int i=0;i<L;i++){ printf("%2d:",i+1); for(int j=0;j<L;j++) if(adj[i]>>j&1) printf(" %d",j+1); printf("\n"); } }
}
