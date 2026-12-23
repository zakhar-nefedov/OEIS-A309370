/* sidon7_extend.c -- for each class B (a Sidon set in {0,1}^6, read as 64-bit masks), decide
   whether there is a Sidon set A in {0,1}^6 with |A| = K - |B| and no nonzero difference in
   common with B; equivalently (A x {0}) u (B x {1}) is a Sidon set of size K in {0,1}^7.
   Exhaustive depth-first search over A in increasing order.
   Compile: gcc -O3 -o sidon7_extend sidon7_extend.c
   Usage:   ./sidon7_extend lev13.bin K START END [SECONDS]   (likewise lev14.bin, lev15.bin) */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>
#define N 64
static uint8_t used[4096]; static int S[32],T; static long long nodes; static int best;
static inline int dk(int a,int b){return ((a&~b)<<6)|(b&~a);} // difference a-b as (plus,minus)
static int dfs(int k,uint64_t c){ nodes++; if(k>best)best=k; if(k==T) return 1;
  while(c){ if(k+__builtin_popcountll(c)<T) return 0;
    int v=__builtin_ctzll(c); c&=c-1;
    for(int j=0;j<k;j++){used[dk(S[j],v)]=1;used[dk(v,S[j])]=1;}
    S[k]=v; uint64_t nc=0;
    for(uint64_t t=c;t;t&=t-1){int w=__builtin_ctzll(t),ok=1;
      for(int j=0;j<=k;j++) if(used[dk(S[j],w)]){ok=0;break;}
      // two new differences S[j]-w = w-S[l] would need 2w=S[j]+S[l], impossible for distinct points
      if(ok) nc|=1ULL<<w;}
    int r=dfs(k+1,nc);
    for(int j=0;j<k;j++){used[dk(S[j],v)]=0;used[dk(v,S[j])]=0;}
    if(r) return 1; }
  return 0;}
int main(int ac,char**av){ // file K start end
  FILE*f=fopen(av[1],"rb"); int K=atoi(av[2]); long a=atol(av[3]),b=atol(av[4]); double lim=ac>5?atof(av[5]):1e9;
  fseek(f,8*a,0); uint64_t m; long i=a,found=0; int gb=0; clock_t t0=clock();
  for(;i<b&&fread(&m,8,1,f)==1;i++){
    if((double)(clock()-t0)/CLOCKS_PER_SEC>lim) break;
    int e[64],n=0; for(uint64_t t=m;t;t&=t-1)e[n++]=__builtin_ctzll(t);
    for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y)used[dk(e[x],e[y])]=1;
    T=K-n; best=0; if(dfs(0,~0ULL)){found++; if(found<=3){printf("FOUND B=");for(int x=0;x<n;x++)printf("%d ",e[x]);printf("A=");for(int x=0;x<T;x++)printf("%d ",S[x]);puts("");}}
    if(best>gb)gb=best;
    for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y)used[dk(e[x],e[y])]=0; }
  printf("%s K=%d done [%ld,%ld) found=%ld max|A|=%d nodes=%lld %.1fs\n",av[1],K,a,i,found,gb,nodes,(double)(clock()-t0)/CLOCKS_PER_SEC);}
