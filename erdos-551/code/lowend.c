// Exact ray-set version of C1, C2, C3 for P-pairs (x=v_i, y=v_j, i<j<=2k), adversarial over all h-miss sets.
// h-miss set M has size t, M subset of {v_2..v_{2k-2}} (v_1, v_{2k-1}, v_{2k} are forced neighbours of h).
// Ray set of a ray w_1..w_m: union over neighbour positions q of [ceil(q/2)+1, q], plus {1} if w_1 is a neighbour.
// Reports the worst (largest) bottom b such that [b, t+5] is contained in the union of the three constructions.
// Usage: lowend k t
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
int k,t,n2; int miss[64];
u64 rayset(int start,int dir,int stop){ // positions from start stepping dir until stop (inclusive)
  u64 S=0; int q=0;
  for(int v=start;;v+=dir){ q++; if(!miss[v]){ if(q==1) S|=1ULL<<1; else for(int a=(q+1)/2+1;a<=q;a++) S|=1ULL<<a; } if(v==stop) break; }
  return S; }
u64 sum(u64 A,u64 B){ u64 R=0; for(int a=0;a<64;a++) if(A>>a&1) R|=B<<a; return R; }
int worst=0; long cnt=0;
void eval(){
  for(int i=1;i<=n2;i++) for(int j=i+1;j<=n2;j++){
    u64 U=0;
    u64 L=rayset(i,-1,1), R=rayset(j,+1,n2);
    U|=sum(L,R)<<1;
    // C2: middle ray from y down to i+1 (needs some neighbour there)
    if(j-1>=i+1){ u64 M=rayset(j,-1,i+1); U|=sum(L,M)<<1; u64 M2=rayset(i,+1,j-1); U|=sum(M2,R)<<1; }
    int b=t+5; if(!(U>>b&1)){ b=999; } else { while(b-1>=1 && (U>>(b-1)&1)) b--; }
    if(b>worst){ worst=b; printf("new worst bottom %d at i=%d j=%d misses:",b,i,j); for(int v=1;v<=n2;v++) if(miss[v]) printf(" %d",v); printf("\n"); }
  }
  cnt++;
}
void rec(int v,int left){ if(left==0){ eval(); return; } if(v>n2-2) return;
  if(n2-2-v+1<left) return; miss[v]=1; rec(v+1,left-1); miss[v]=0; rec(v+1,left); }
int main(int argc,char**argv){ k=atoi(argv[1]); t=atoi(argv[2]); n2=2*k;
  rec(2,t); printf("k=%d t=%d miss-sets=%ld worst bottom=%d (target <= t+4 = %d)\n",k,t,cnt,worst,t+4); }
