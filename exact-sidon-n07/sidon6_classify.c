/* sidon6_classify.c -- classes of Sidon sets in {0,1}^6 that can reach size TARGET.
   Symmetry group: x -> sigma(x xor t), sigma a coordinate permutation, t in {0,1}^6
   (order 46080). Canonical form: minimum 64-bit mask over the images of T that contain 0.
   Compile: gcc -O2 -o sidon6_classify sidon6_classify.c
   Usage:   ./sidon6_classify TARGET L [R0 R1]
     reads lev<L>.bin (classes of size L; lev1.bin = {0} is created if absent) and writes the
     classes of size L+1 to lev<L+1>.bin, or, with R0 R1, extends input records [R0,R1) only
     and writes lev<L+1>_<R0>.bin (merge the chunks with sidon6_merge).
   A set is kept only if |T| + #(points compatible with T) >= TARGET. Run with TARGET = 13. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#define n 6
#define N 64
static int perm[720][N]; static int np=0;
static void genperms(){int p[6]={0,1,2,3,4,5};
  // heap's algorithm
  int c[6]={0}; 
  #define REC() { for(int x=0;x<N;x++){int y=0;for(int i=0;i<n;i++) if(x>>i&1) y|=1<<p[i]; perm[np][x]=y;} np++; }
  REC(); int i=0;
  while(i<6){ if(c[i]<i){ if(i%2==0){int t=p[0];p[0]=p[i];p[i]=t;} else {int t=p[c[i]];p[c[i]]=p[i];p[i]=t;} REC(); c[i]++; i=0;} else {c[i]=0;i++;} }
}
static uint64_t canon(uint64_t m){
  int el[64],k=0; for(uint64_t t=m;t;t&=t-1) el[k++]=__builtin_ctzll(t);
  uint64_t best=~0ULL;
  for(int a=0;a<k;a++){ int tr=el[a];   // translate so that el[a] -> 0 (canonical has 0 in it)
    for(int q=0;q<np;q++){ uint64_t im=0; for(int j=0;j<k;j++) im|=1ULL<<perm[q][el[j]^tr];
      if(im<best) best=im; } }
  return best;
}
static inline int key(int a,int b){return ((a&b)<<n)|(a|b);}
static uint64_t cand(uint64_t m){ // points compatible with Sidon set m
  static uint8_t used[4096]; memset(used,0,sizeof used);
  int el[64],k=0; for(uint64_t t=m;t;t&=t-1) el[k++]=__builtin_ctzll(t);
  for(int i=0;i<k;i++)for(int j=0;j<i;j++) used[key(el[i],el[j])]=1;
  uint64_t c=0;
  for(int v=0;v<N;v++){ if(m>>v&1) continue; int ok=1;
    for(int j=0;j<k&&ok;j++) if(used[key(el[j],v)]) ok=0;
    if(ok) c|=1ULL<<v; }
  return c;
}
// hash set
static uint64_t *H; static size_t HS;
static int ins(uint64_t x){ size_t h=(x*0x9E3779B97F4A7C15ULL)>>20; h%=HS;
  while(H[h]){ if(H[h]==x) return 0; h=(h+1)%HS;} H[h]=x; return 1;}
int main(int argc,char**argv){
  int TARGET=atoi(argv[1]); int L0=atoi(argv[2]); long R0=argc>3?atol(argv[3]):0, R1=argc>4?atol(argv[4]):-1; // read level L0 file, write level L0+1
  genperms();
  char fn[64]; sprintf(fn,"lev%d.bin",L0); FILE*f=fopen(fn,"rb");
  if(!f){ if(L0==1){ uint64_t one=1; f=fopen(fn,"wb"); fwrite(&one,8,1,f); fclose(f); f=fopen(fn,"rb"); } else {printf("missing\n");return 1;} }
  fseek(f,0,SEEK_END); long cntin=ftell(f)/8; rewind(f);
  uint64_t *in=malloc(8*cntin); fread(in,8,cntin,f); fclose(f);
  HS=(size_t)cntin*80+1000003; H=calloc(HS,8);
  if(R1<0||R1>cntin) R1=cntin; if(argc>3) sprintf(fn,"lev%d_%ld.bin",L0+1,R0); else sprintf(fn,"lev%d.bin",L0+1); FILE*o=fopen(fn,"wb"); long outc=0; clock_t t=clock();
  for(long r=R0;r<R1;r++){ uint64_t m=in[r]; uint64_t c=cand(m);
    if(L0+__builtin_popcountll(c)<TARGET) continue;
    for(uint64_t cc=c;cc;cc&=cc-1){ int v=__builtin_ctzll(cc); uint64_t m2=m|1ULL<<v;
      uint64_t c2=cand(m2); if(L0+1+__builtin_popcountll(c2)<TARGET) continue;
      uint64_t cf=canon(m2); if(ins(cf)){ fwrite(&cf,8,1,o); outc++; } } }
  fclose(o); printf("level %d: %ld orbits (from %ld) %.1fs\n",L0+1,outc,cntin,(double)(clock()-t)/CLOCKS_PER_SEC);
}
