// Like ordx, but prints every failing configuration (order, i, j, Mh, Mg) one per line, for post-processing.
// Usage: ordfail k t lo hi   (HPAIR=1 for pairs (h, v_j))
#include <stdio.h>
#include <stdlib.h>
typedef unsigned int u32;
int HM=0,k,t,n,LO,HI; u32 adj[40],base[40]; int mh[40],mg[40]; int target;
static int dfs(int v,int y,u32 used,int len){ if(v==y) return len==target; if(len>=target) return 0;
  u32 c=adj[v]&~used; while(c){ int w=__builtin_ctz(c); c&=c-1; if(w==y && len+1!=target) continue; if(dfs(w,y,used|(1u<<w),len+1)) return 1; } return 0; }
#define E(A,a,b) {A[a]|=1u<<(b); A[b]|=1u<<(a);}
int ci,cj,cmiss[20],ncm;
static void evalg(){ for(int v=1;v<=n;v++) adj[v]=base[v]; for(int v=1;v<=2*k-1;v++) if(!mg[v]) E(adj,2*k,v);
  for(int q=0;q<ncm;q++){ target=cmiss[q]; if(!dfs(ci,cj,1u<<ci,1)){ printf("%d %d %d H",target,ci,cj); for(int w=1;w<=2*k;w++) if(mh[w]) printf(" %d",w); printf(" G"); for(int w=1;w<=2*k;w++) if(mg[w]) printf(" %d",w); printf("\n"); } } }
static void recg(int v,int left){ if(left==0){ evalg(); return; } if(v>2*k-2) return; if(2*k-2-v+1<left) return; mg[v]=1; recg(v+1,left-1); mg[v]=0; recg(v+1,left); }
static void evalh(){ for(int v=1;v<=n;v++) base[v]=0; for(int v=1;v<n;v++) E(base,v,v+1); E(base,n,1);
  for(int v=1;v+2<=n;v+=2) E(base,v,v+2); for(int v=1;v<=2*k;v++) if(!mh[v]) E(base,n,v);
  for(int i=(HM?n:1);i<=(HM?n:2*k);i++) for(int j=(HM?1:i+1);j<=(HM?2*k-1:2*k);j++){
    for(int v=1;v<=n;v++) adj[v]=base[v]; ncm=0; for(target=LO;target<=HI;target++) if(!dfs(i,j,1u<<i,1)) cmiss[ncm++]=target;
    if(!ncm) continue; ci=i; cj=j; for(int v=0;v<40;v++) mg[v]=0; recg(1,(getenv("TG")?atoi(getenv("TG")):t)); } }
static void rec(int v,int left){ if(left==0){ evalh(); return; } if(v>2*k-2) return; if(2*k-2-v+1<left) return; mh[v]=1; rec(v+1,left-1); mh[v]=0; rec(v+1,left); }
int main(int argc,char**argv){ k=atoi(argv[1]); t=atoi(argv[2]); LO=atoi(argv[3]); HI=atoi(argv[4]); n=2*k+1; if(getenv("HPAIR")) HM=1; rec(2,(getenv("TH")?atoi(getenv("TH")):t)); }
