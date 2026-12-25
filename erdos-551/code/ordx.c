// Exact: for every h-miss set (size t, subset of v_2..v_{2k-2}) and every pair x=v_i,y=v_j (1<=i<j<=2k),
// stage 1: DFS on backbone + odd chords + h-edges; for each order in [lo,hi] not found,
// stage 2: every g-miss set (size t, subset of v_1..v_{2k-2}), DFS with g-edges added.
// Reports failures (an order missing in some fully specified worst-case configuration).
// Usage: ordx k t lo hi [NW WID]
#include <stdio.h>
#include <stdlib.h>
typedef unsigned int u32;
int HM=0,HG=0,CS=0; int k,t,n,LO,HI,NW=1,WID=0; u32 adj[40],base[40]; int mh[40],mg[40]; long fails=0,pairs=0,resid=0,gcnt=0;
int target;
static int dfs(int v,int y,u32 used,int len){
  if(v==y) return len==target;
  if(len>=target) return 0;
  u32 c=adj[v]&~used;
  while(c){ int w=__builtin_ctz(c); c&=c-1; if(w==y && len+1!=target) continue; if(dfs(w,y,used|(1u<<w),len+1)) return 1; }
  return 0; }
#define E(A,a,b) {A[a]|=1u<<(b); A[b]|=1u<<(a);}
int ci,cj,cmiss[20],ncm; int gbad;
static void evalg(){
  for(int v=1;v<=n;v++) adj[v]=base[v];
  for(int v=1;v<=2*k-1;v++) if(!mg[v]) E(adj,2*k,v);
  gcnt++;
  for(int q=0;q<ncm;q++){ target=cmiss[q]; if(!dfs(ci,cj,1u<<ci,1)){ fails++; gbad=1; if(fails<=8){ printf("FAIL order %d i=%d j=%d Mh:",target,ci,cj); for(int w=1;w<=2*k;w++) if(mh[w]) printf(" %d",w); printf(" Mg:"); for(int w=1;w<=2*k;w++) if(mg[w]) printf(" %d",w); printf("\n"); } return; } } }
static void recg(int v,int left){ if(left==0){ evalg(); return; } if(v>2*k-2) return; if(2*k-2-v+1<left) return;
  mg[v]=1; recg(v+1,left-1); mg[v]=0; recg(v+1,left); }
static void evalh(){
  for(int v=1;v<=n;v++) base[v]=0;
  for(int v=1;v<n;v++) E(base,v,v+1); E(base,n,1);
  for(int v=1;v+2<=n;v+=2) E(base,v,v+2);
  for(int v=1;v<=2*k;v++) if(!mh[v]) E(base,n,v);
  for(int i=(HM?n:1);i<=(HM?n:2*k);i++) for(int j=(HG?2*k:(HM?1:i+1));j<=(CS?(HM?1:(i+1<=2*k?i+1:0)):(HM?2*k-1+HG:2*k));j++){ pairs++;
    for(int v=1;v<=n;v++) adj[v]=base[v];
    ncm=0; for(target=LO;target<=HI;target++) if(!dfs(i,j,1u<<i,1)) cmiss[ncm++]=target;
    if(!ncm) continue; resid++; ci=i; cj=j; for(int v=0;v<40;v++) mg[v]=0; recg(1,(getenv("TG")?atoi(getenv("TG")):t)); } }
long hidx=0;
static void rec(int v,int left){ if(left==0){ if((hidx++)%NW==WID) evalh(); return; } if(v>2*k-2) return; if(2*k-2-v+1<left) return;
  mh[v]=1; rec(v+1,left-1); mh[v]=0; rec(v+1,left); }
int main(int argc,char**argv){ k=atoi(argv[1]); t=atoi(argv[2]); LO=atoi(argv[3]); HI=atoi(argv[4]); n=2*k+1;
  if(argc>6){NW=atoi(argv[5]);WID=atoi(argv[6]);} if(getenv("HPAIR")) HM=1; if(getenv("HGPAIR")){HM=1;HG=1;} if(getenv("CONSEC")) CS=1;
  rec(2,(getenv("TH")?atoi(getenv("TH")):t)); printf("k=%d t=%d orders [%d,%d]: pairs=%ld residual=%ld g-configs=%ld failures=%ld\n",k,t,LO,HI,pairs,resid,gcnt,fails); }
