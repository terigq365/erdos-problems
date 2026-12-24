// Exact residual check for P-pairs x=v_i, y=v_j (1<=i<j<=2k) in a saw of order 2k+1, h=v_{2k+1}, g=v_{2k}.
// Stage 1: all h-miss sets (size t, subset of v_2..v_{2k-2}); C1-C3 (hub h, backbone v_1..v_{2k}) give a set U.
//          A pair is residual if [lo, TARGET] is not inside U.
// Stage 2: for each residual (M_h, i, j) with j <= 2k-1, all g-miss sets (size t, subset of v_1..v_{2k-2});
//          add C1-C3 with hub g (backbone v_1..v_{2k-1}) and two-hub paths (configs 1,3,4). Report any failure.
// Every order added is realised by an explicit path (rays/segments reduced by Lemma pr1(i), disjoint regions).
// Usage: resexact k t lo TARGET
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
int k,t,LO,TG,n2; int mh[64], mg[64];
static u64 red(int l){ u64 S=0; if(l<=0) return 0; if(l==1) return 1ULL<<1; for(int a=(l+1)/2+1;a<=l;a++) S|=1ULL<<a; return S; }
static u64 rayset(int *miss,int start,int dir,int stop){ u64 S=0; int q=0; if((dir>0&&start>stop)||(dir<0&&start<stop)) return 0;
  for(int v=start;;v+=dir){ q++; if(!miss[v]){ S|=red(q); if(q==1) S|=2; } if(v==stop) break; } return S; }
static u64 sum(u64 A,u64 B){ u64 R=0; for(int a=0;a<64;a++) if(A>>a&1) R|=B<<a; return R; }
// orders of A..B mid segments inside [lo,hi]: v_b nbr of hub A, v_c nbr of hub B
static u64 midset(int *mA,int *mB,int lo,int hi){ u64 S=0; if(lo>hi) return 0;
  for(int b=lo;b<=hi;b++) if(!mA[b]) for(int c=lo;c<=hi;c++) if(!mB[c]){ int l=abs(c-b)+1; if(b==c) S|=2; else S|=red(l); } return S; }
static int run_ok(u64 U){ for(int a=LO;a<=TG;a++) if(!(U>>a&1)) return 0; return 1; }
static u64 Cset(int *m,int i,int j,int top){ // hub-only paths, backbone v_1..v_top
  u64 U=0, L=rayset(m,i,-1,1), R=rayset(m,j,+1,top);
  U|=sum(L,R)<<1;
  if(j-1>=i+1){ U|=sum(L,rayset(m,j,-1,i+1))<<1; U|=sum(rayset(m,i,+1,j-1),R)<<1; }
  return U; }
long resid=0, fails=0, checked=0;
static void stage2(int i,int j,u64 U0);
static int gcount; static int gi,gj; static u64 gU0;
static void recg(int v,int left){
  if(left==0){ // evaluate
    int top=n2-1; u64 U=gU0|Cset(mg,gi,gj,top);
    if(!run_ok(U)){
      int *A[2]={mh,mg},*B[2]={mg,mh};
      for(int o=0;o<2 && !run_ok(U);o++){
        int *a=A[o],*b=B[o];
        // config 1: x-ray down (hub a) , mid in (i,j) from a-nbr to b-nbr, y-ray up (hub b) to top
        U|=sum(sum(rayset(a,gi,-1,1),midset(a,b,gi+1,gj-1)),rayset(b,gj,+1,top))<<2;
        // config 3: x-ray down (hub a), y-ray down into (i,j] (hub b), mid in (j,top]
        for(int m=gi+1;m<gj;m++){} // y-ray down region (i, j]
        U|=sum(sum(rayset(a,gi,-1,1),midset(a,b,gj+1,top)),rayset(b,gj,-1,gi+1))<<2;
        // config 4: x-ray up into [i,j) (hub a), y-ray up (hub b), mid in [1,i)
        U|=sum(sum(rayset(a,gi,+1,gj-1),midset(a,b,1,gi-1)),rayset(b,gj,+1,top))<<2;
      }
    }
    checked++;
    if(!run_ok(U)){ fails++; if(fails<=5){ printf("FAIL i=%d j=%d Mh:",gi,gj); for(int w=1;w<=n2;w++) if(mh[w]) printf(" %d",w); printf(" Mg:"); for(int w=1;w<=n2;w++) if(mg[w]) printf(" %d",w); printf(" missing:"); for(int a=LO;a<=TG;a++) if(!(U>>a&1)) printf(" %d",a); printf("\n"); } }
    return; }
  if(v>n2-2) return; if(n2-2-v+1<left) return;
  mg[v]=1; recg(v+1,left-1); mg[v]=0; recg(v+1,left); }
static void stage2(int i,int j,u64 U0){ gi=i; gj=j; gU0=U0; recg(1,t); }
static void evalh(){
  for(int i=1;i<=n2;i++) for(int j=i+1;j<=n2;j++){
    u64 U=Cset(mh,i,j,n2);
    if(run_ok(U)) continue;
    resid++;
    if(j==n2){ fails++; printf("FAIL y=g i=%d\n",i); continue; }
    stage2(i,j,U);
  } }
long hidx=0; int NW=1, WID=0;   // optional split: resexact k t lo hi NW WID
static void rech(int v,int left){ if(left==0){ if((hidx++)%NW==WID) evalh(); return; } if(v>n2-2) return; if(n2-2-v+1<left) return;
  mh[v]=1; rech(v+1,left-1); mh[v]=0; rech(v+1,left); }

int adjm[64][64]; int NV; u64 found;
static void dfsp(int v,int y,u64 used,int len){ if(v==y){ found|=1ULL<<len; return; }
  for(int w=1;w<=NV;w++) if(adjm[v][w] && !(used>>w&1)) dfsp(w,y,used|(1ULL<<w),len+1); }
static u64 fullU(int i,int j){ int top=n2-1; u64 U=Cset(mh,i,j,n2)|Cset(mg,i,j,top);
  int *A[2]={mh,mg},*B[2]={mg,mh};
  for(int o=0;o<2;o++){ int *a=A[o],*b=B[o];
    U|=sum(sum(rayset(a,i,-1,1),midset(a,b,i+1,j-1)),rayset(b,j,+1,top))<<2;
    U|=sum(sum(rayset(a,i,-1,1),midset(a,b,j+1,top)),rayset(b,j,-1,i+1))<<2;
    U|=sum(sum(rayset(a,i,+1,j-1),midset(a,b,1,i-1)),rayset(b,j,+1,top))<<2; }
  return U; }
int validate(int kk,int tt,int trials){ k=kk;t=tt;n2=2*k; NV=2*k+1; long bad=0, cnt=0; srand(12345);
  for(int tr=0;tr<trials;tr++){
    for(int v=0;v<64;v++){mh[v]=0;mg[v]=0;}
    for(int c=0;c<t;c++){ mh[2+rand()%(n2-3)]=1; mg[1+rand()%(n2-2)]=1; }
    for(int a=0;a<64;a++) for(int b=0;b<64;b++) adjm[a][b]=0;
    #define E(a,b) {adjm[a][b]=adjm[b][a]=1;}
    for(int v=1;v<NV;v++) E(v,v+1); E(NV,1);
    for(int v=1;v+2<=NV;v+=2) E(v,v+2);
    for(int v=1;v<=n2;v++) if(!mh[v]) E(NV,v);
    for(int v=1;v<=n2-1;v++) if(!mg[v]) E(n2,v);
    for(int i=1;i<=n2-1;i++) for(int j=i+1;j<=n2-1;j++){
      u64 U=fullU(i,j); found=0; dfsp(i,j,1ULL<<i,1);
      cnt++; if(U & ~found){ bad++; if(bad<5) printf("UNSOUND i=%d j=%d\n",i,j); } } }
  printf("validate k=%d t=%d: pairs=%ld unsound=%ld\n",k,t,cnt,bad); return 0; }
int main(int argc,char**argv){ if(argc==4 && argv[1][0]=='v') return validate(atoi(argv[2]),atoi(argv[3]),40); k=atoi(argv[1]); t=atoi(argv[2]); LO=atoi(argv[3]); TG=atoi(argv[4]); n2=2*k; if(argc>6){NW=atoi(argv[5]);WID=atoi(argv[6]);}
  rech(2,t);
  printf("k=%d t=%d target [%d,%d]: residual (Mh,pair)=%ld, g-configs checked=%ld, failures=%ld\n",k,t,LO,TG,resid,checked,fails); }
