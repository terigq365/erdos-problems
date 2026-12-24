// For every h-miss set (size t, subset of v_2..v_{2k-2}) and every P-pair x=v_i,y=v_j (1<=i<j<=2k),
// check that R_S(x,y) contains every order in [lo, hi] using ONLY backbone, odd chords and h edges
// (g = v_{2k} gets no extra edges: extra edges only add paths, so this is the worst case for g).
// Exact DFS. Usage: ord9 k t lo hi
#include <stdio.h>
#include <stdlib.h>
typedef unsigned int u32;
int k,t,n,LO,HI; u32 adj[40]; int mh[40]; long fails=0, pairs=0;
int target;
static int dfs(int v,int y,u32 used,int len){
  if(v==y) return len==target;
  if(len>=target) return 0;
  u32 c=adj[v]&~used;
  while(c){ int w=__builtin_ctz(c); c&=c-1; if(w==y && len+1!=target) continue; if(dfs(w,y,used|(1u<<w),len+1)) return 1; }
  return 0; }
static void evalh(){
  for(int v=1;v<=n;v++) adj[v]=0;
  #define E(a,b) {adj[a]|=1u<<(b); adj[b]|=1u<<(a);}
  for(int v=1;v<n;v++) E(v,v+1); E(n,1);
  for(int v=1;v+2<=n;v+=2) E(v,v+2);
  for(int v=1;v<=2*k;v++) if(!mh[v]) E(n,v);
  for(int i=1;i<=2*k;i++) for(int j=i+1;j<=2*k;j++){ pairs++;
    for(target=LO;target<=HI;target++) if(!dfs(i,j,1u<<i,1)){ fails++; if(fails<=10){ printf("missing %d: i=%d j=%d Mh:",target,i,j); for(int w=1;w<=2*k;w++) if(mh[w]) printf(" %d",w); printf("\n"); } break; } } }
static void rec(int v,int left){ if(left==0){ evalh(); return; } if(v>2*k-2) return; if(2*k-2-v+1<left) return;
  mh[v]=1; rec(v+1,left-1); mh[v]=0; rec(v+1,left); }
int mg[40]; long gfail=0,gcnt=0;
static void evalg(int i,int j){
  for(int v=1;v<=n;v++) adj[v]=0;
  for(int v=1;v<n;v++) E(v,v+1); E(n,1);
  for(int v=1;v+2<=n;v+=2) E(v,v+2);
  for(int v=1;v<=2*k;v++) if(!mh[v]) E(n,v);
  for(int v=1;v<=2*k-1;v++) if(!mg[v]) E(2*k,v);
  gcnt++; for(target=LO;target<=HI;target++) if(!dfs(i,j,1u<<i,1)){ gfail++; if(gfail<5){printf("gfail %d Mg:",target); for(int w=1;w<=2*k;w++) if(mg[w]) printf(" %d",w); printf("\n");} break; } }
static void recg(int v,int left,int i,int j){ if(left==0){ evalg(i,j); return; } if(v>2*k-2) return; if(2*k-2-v+1<left) return;
  mg[v]=1; recg(v+1,left-1,i,j); mg[v]=0; recg(v+1,left,i,j); }
int main(int argc,char**argv){ if(argc>5){ k=atoi(argv[1]); t=atoi(argv[2]); LO=atoi(argv[3]); HI=atoi(argv[4]); n=2*k+1;
  for(int a=5;a<argc;a++) mh[atoi(argv[a])]=1; recg(1,t,1,2); printf("g-configs=%ld failures=%ld\n",gcnt,gfail); return 0; } k=atoi(argv[1]); t=atoi(argv[2]); LO=atoi(argv[3]); HI=atoi(argv[4]); n=2*k+1;
  rec(2,t); printf("k=%d t=%d orders [%d,%d]: pairs=%ld failures=%ld\n",k,t,LO,HI,pairs,fails); }
