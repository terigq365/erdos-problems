// Exact path-order sets R_S(x,y) in a minimal saw with adversarial hub neighbourhoods.
// Vertices 0..n-1 stand for v_1..v_n, n = 2k+1. Hubs: v_{2k} = index n-2, v_{2k+1} = index n-1.
// Edges: backbone cycle, chords v_{2s-1}v_{2s+1} (indices 2s-2, 2s), hub edges.
// Usage: saw k t trials seed   (t = 2k - d = number of non-neighbours allowed per hub)
// For every pair x<y, find the least c such that [c, d] is inside R(x,y).  Report max over pairs of c - t.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
int n, k, t;
u64 adj[32];
static unsigned *reach; // reach[mask*n+v] bit: is there a path from s through exactly mask ending at v
void addE(int a,int b){ if(a==b) return; adj[a]|=1ULL<<b; adj[b]|=1ULL<<a; }
int main(int argc,char**argv){
  k=atoi(argv[1]); t=atoi(argv[2]); int trials=atoi(argv[3]); srand(atoi(argv[4]));
  int mode = argc>5 ? atoi(argv[5]) : 0; // 0 random non-neighbours, 1 contiguous block
  n=2*k+1; int d=2*k-t;
  size_t N=(size_t)1<<n;
  unsigned char *seen = malloc(N*n);
  int worst=-1000;
  for(int tr=0;tr<trials;tr++){
    memset(adj,0,sizeof adj);
    for(int i=0;i<n;i++) addE(i,(i+1)%n);
    for(int s=1;s<=k;s++) addE(2*s-2,2*s);
    int h1=n-1,h2=n-2;
    // hub h: adjacent to all except t chosen vertices (not its forced neighbours)
    for(int hh=0;hh<2;hh++){
      int h= hh?h2:h1;
      int non[32]; memset(non,0,sizeof non);
      int cnt=0;
      if(mode==1){ int st=rand()%n; for(int j=0;cnt<t && j<n;j++){int v=(st+j)%n; if(v!=h && !(adj[h]>>v&1)){non[v]=1;cnt++;}} }
      else { int guard=0; while(cnt<t && guard<10000){guard++; int v=rand()%n; if(v!=h && !non[v] && !(adj[h]>>v&1)){non[v]=1;cnt++;}} }
      for(int v=0;v<n;v++) if(v!=h && !non[v]) addE(h,v);
    }
    // degree check
    int dS = __builtin_popcountll(adj[h1]); int d2=__builtin_popcountll(adj[h2]); if(d2<dS) dS=d2;
    for(int x=0;x<n;x++){
      memset(seen,0,N*n);
      // BFS/DP over masks in increasing order
      seen[((size_t)1<<x)*n+x]=1;
      u64 Rset[32]; memset(Rset,0,sizeof Rset); // Rset[y] bit m: path of order m from x to y
      for(size_t m=1;m<N;m++){
        if(!(m>>x&1)) continue;
        for(int v=0;v<n;v++){
          if(!seen[m*n+v]) continue;
          Rset[v] |= 1ULL<<__builtin_popcountll(m);
          u64 nb=adj[v]&~(u64)m;
          while(nb){int w=__builtin_ctzll(nb); nb&=nb-1; seen[(m|(1ULL<<w))*n+w]=1;}
        }
      }
      for(int y=x+1;y<n;y++){
        // least c with [c,dS] subset of R
        int c=dS; while(c>=2 && (Rset[y]>>c&1)) c--; c++;
        if(!(Rset[y]>>dS&1)) c=999;
        int tt=2*k-dS;
        if(c-tt>worst){ worst=c-tt; printf("trial %d: x=v%d y=v%d c=%d t=%d d=%d  c-t=%d\n",tr,x+1,y+1,c,tt,dS,c-tt); }
      }
    }
  }
  printf("k=%d t=%d worst c-t = %d\n",k,t,worst);
  return 0;
}
