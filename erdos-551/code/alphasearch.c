// Complete search: for a configuration (guaranteed saw graph G0 with given h- and g-miss sets, pair x,y, order o),
// is there a graph G >= G0 on the same vertices with alpha(G) <= r and no x-y path of order o?
// Backtracking as in sawsearch.c: find an independent (r+1)-set, branch on which of its pairs becomes an edge
// (skipping pairs that create the path or are forbidden); a failed branch forbids its pair for later branches.
// Input lines (stdin): o i j H <mh...> G <mg...>  ; args: k r
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned int u32;
int k,r,n,X,Y,O; long nodes;
static int dfs(u32*adj,int v,u32 used,int len){ if(v==Y) return len==O; if(len>=O) return 0;
  u32 c=adj[v]&~used; while(c){ int w=__builtin_ctz(c); c&=c-1; if(w==Y && len+1!=O) continue; if(dfs(adj,w,used|(1u<<w),len+1)) return 1; } return 0; }
static int haspath(u32*adj){ return dfs(adj,X,1u<<X,1); }
static int indset(u32*adj,u32 cand,int need,int*out,int d){ // find independent set of size need within cand
  if(need==0) return 1; if(__builtin_popcount(cand)<need) return 0;
  while(cand){ int v=__builtin_ctz(cand); cand&=cand-1; out[d]=v;
    if(indset(adj,cand&~adj[v],need-1,out,d+1)) return 1;
    if(__builtin_popcount(cand)<need) return 0; }
  return 0; }
static int search(u32*adj,u32*forb){ // returns 1 if adversary graph exists
  nodes++; int I[32];
  u32 all=0; for(int v=1;v<=n;v++) all|=1u<<v;
  if(!indset(adj,all,r+1,I,0)) return 1;
  u32 adj2[40], forb2[40]; memcpy(forb2,forb,sizeof(u32)*40);
  for(int a=0;a<=r;a++) for(int b=a+1;b<=r;b++){ int u=I[a],v=I[b];
    if(forb2[u]>>v&1) continue;
    memcpy(adj2,adj,sizeof(u32)*40); adj2[u]|=1u<<v; adj2[v]|=1u<<u;
    if(!haspath(adj2)){ if(search(adj2,forb2)) return 1; }
    forb2[u]|=1u<<v; forb2[v]|=1u<<u; }
  return 0; }
int main(int argc,char**argv){ k=atoi(argv[1]); r=atoi(argv[2]); n=2*k+1; char line[512]; long tot=0, adv=0;
  while(fgets(line,sizeof line,stdin)){ int mh[40]={0},mg[40]={0}; char*p=strtok(line," \n"); O=atoi(p); X=atoi(strtok(0," \n")); Y=atoi(strtok(0," \n"));
    int mode=0; while((p=strtok(0," \n"))){ if(p[0]=='H'){mode=1;continue;} if(p[0]=='G'){mode=2;continue;} if(mode==1) mh[atoi(p)]=1; else mg[atoi(p)]=1; }
    u32 adj[40]={0}, forb[40]={0};
    #define E(a,b) {adj[a]|=1u<<(b); adj[b]|=1u<<(a);}
    for(int v=1;v<n;v++) E(v,v+1); E(n,1); for(int v=1;v+2<=n;v+=2) E(v,v+2);
    for(int v=1;v<=2*k;v++) if(!mh[v]) E(n,v); for(int v=1;v<=2*k-1;v++) if(!mg[v]) E(2*k,v);
    tot++; nodes=0; int a=search(adj,forb); if(a){ adv++; printf("ADVERSARY EXISTS: o=%d x=%d y=%d nodes=%ld\n",O,X,Y,nodes); }
  }
  printf("configurations=%ld adversary-graphs=%ld\n",tot,adv); }
