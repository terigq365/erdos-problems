// Validate the proved interval claims against exact R_S(x,y) on random saws.
// Claims (indices 1..n, n=2k+1, g=v_{2k}, h=v_{2k+1}, H = N(h), G = N(g)):
//  P-pairs x=v_i,y=v_j (i<j<=2k), D=j-i:
//   C1 : [t+5, 2k+2-D]          subset of R
//   C2 : [t+5, j+1-rho_i]       (rho_i = run of h-misses v_{i+1},v_{i+2},...), if some H vertex in v_{i+1..j}
//   C3 : [t+5, 2k-i+2-rho_j]    (rho_j = run of h-misses v_{j-1},v_{j-2},...), if some H vertex in v_{i..j-1}
//  h-pairs (h, v_j), j<=2k-1:
//   H2 : [t+6, 2k+1-lam]        (lam = run of g-misses v_{j-1},v_{j-2},...), if some G vertex in v_1..v_{j-1}
//   H1 : [t+6, 2k-j+2]          (always)
// Here t = 2k - min(deg h, deg g) in S.  Usage: check_lemma k trials seed
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
int n,k; u64 adj[40]; unsigned char *seen;
void addE(int a,int b){ if(a==b) return; adj[a]|=1ULL<<b; adj[b]|=1ULL<<a; }
#define E(a,b) ((adj[a]>>(b))&1)
int main(int argc,char**argv){
  k=atoi(argv[1]); int trials=atoi(argv[2]); srand(atoi(argv[3])); n=2*k+1;
  size_t N=(size_t)1<<n; seen=malloc(N*n); long long checked=0, viol=0;
  for(int tr=0;tr<trials;tr++){
    memset(adj,0,sizeof adj);
    for(int i=0;i<n;i++) addE(i,(i+1)%n);
    for(int s=1;s<=k;s++) addE(2*s-2,2*s);
    int h=n-1,g=n-2; int tmax=rand()%(k/2+1);
    for(int hh=0;hh<2;hh++){ int hub=hh?g:h; int non[40]={0},cnt=0,want=rand()%(tmax+1);
      int mode=rand()%3, st=rand()%n;
      for(int guard=0;cnt<want&&guard<5000;guard++){ int v = mode==0? rand()%n : (st+guard)%n;
        if(v!=hub&&!non[v]&&!E(hub,v)){non[v]=1;cnt++;} }
      for(int v=0;v<n;v++) if(v!=hub&&!non[v]) addE(hub,v); }
    int dh=__builtin_popcountll(adj[h]), dg=__builtin_popcountll(adj[g]); int d=dh<dg?dh:dg; int t=2*k-d;
    // exact R for all pairs
    static u64 R[40][40];
    for(int x=0;x<n;x++){ memset(seen,0,N*n); seen[((size_t)1<<x)*n+x]=1; for(int y=0;y<n;y++) R[x][y]=0;
      for(size_t m=1;m<N;m++){ if(!(m>>x&1)) continue; for(int v=0;v<n;v++){ if(!seen[m*n+v]) continue;
        R[x][v]|=1ULL<<__builtin_popcountll(m); u64 nb=adj[v]&~(u64)m; while(nb){int w=__builtin_ctzll(nb); nb&=nb-1; seen[(m|(1ULL<<w))*n+w]=1;} } } }
    #define CHK(lo,hi,name) do{ for(int s=(lo); s<=(hi); s++){ checked++; if(!(R[x][y]>>s&1)){ viol++; if(viol<20) printf("VIOL %s k=%d t=%d x=v%d y=v%d s=%d\n",name,k,t,x+1,y+1,s);} } }while(0)
    for(int x=0;x<2*k;x++) for(int y=x+1;y<2*k;y++){ int i=x+1,j=y+1,D=j-i;
      CHK(t+5,2*k+2-D,"C1");
      int anyH=0; for(int q=i+1;q<=j;q++) if(E(h,q-1)) anyH=1;
      if(anyH){ int rho=0; while(i+1+rho<=j && !E(h,i+rho)) rho++; CHK(t+5,j+1-rho,"C2"); }
      anyH=0; for(int q=i;q<=j-1;q++) if(E(h,q-1)) anyH=1;
      if(anyH){ int rho=0; while(j-1-rho>=i && !E(h,j-2-rho)) rho++; CHK(t+5,2*k-i+2-rho,"C3"); }
    }
    for(int y=0;y<2*k-1;y++){ int x=h; int j=y+1;
      CHK(t+6,2*k-j+2,"H1");
      int anyG=0; for(int q=1;q<=j-1;q++) if(E(g,q-1)) anyG=1;
      if(anyG){ int lam=0; while(j-1-lam>=1 && !E(g,j-2-lam)) lam++; CHK(t+6,2*k+1-lam,"H2"); }
    }
    if(k>=t+5){ int U=(3*k-t+1)/2; if(U>k+6) U=k+6;
      for(int x=0;x<2*k;x++) for(int y=x+1;y<2*k;y++) CHK(t+5,U,"ZP");
      for(int y=0;y<2*k-1;y++){ int x=h; CHK(t+6,k+6,"ZH"); }
      { int x=h,y=g; CHK(2,2*k+1,"HG"); } }
    // H0: (h, v_j): [t+3, j+1]  (left ray from y down to an h-neighbour, then h)
    for(int y=0;y<2*k;y++){ int x=h; int j=y+1; CHK(t+3,j+1,"H0"); }
    // D and D' for P-pairs
    for(int x=0;x<2*k;x++) for(int y=x+1;y<2*k-1;y++){ int i=x+1,j=y+1;
      int sL=0; for(int q=1;q<=i;q++) if(!E(h,q-1)) sL++;
      int sR=0; for(int q=j;q<=2*k-1;q++) if(!E(h,q-1)) sR++;
      int rho_i=0; while(i+1+rho_i<j && !E(h,i+rho_i)) rho_i++;
      int rho_j=0; while(j-1-rho_j>i && !E(h,j-2-rho_j)) rho_j++;
      int a=i+rho_i+1; // first h-neighbour right of x (must be < j)
      if(a<j && E(h,a-1)){ int c=-1; for(int q=j-1;q>=a;q--) if(E(g,q-1)){c=q;break;}
        if(c>0) CHK(sL+t+8, c-rho_i+2*k+2-j, "D"); }
      int m=j-rho_j-1; // highest h-neighbour left of y (must be > i)
      if(m>i && E(h,m-1)){ int c2=-1; for(int q=i+1;q<=m;q++) if(E(g,q-1)){c2=q;break;}
        int e=-1; for(int q=1;q<=i;q++) if(E(g,q-1)){e=q;break;}
        if(c2>0 && e>0) CHK(sR+t+8, 2*k+2-rho_j-c2+i-e, "D'"); }
    }
  }
  printf("k=%d trials=%d orders checked=%lld violations=%lld\n",k,trials,checked,viol);
}
