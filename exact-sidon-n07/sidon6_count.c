/* sidon6_count.c -- consistency check for the classification. For each class T: checks that
   T is Sidon, counts compatible points c(T) and the stabiliser of T in the group of order 46080.
   Prints C_k = sum 46080/|Stab| (number of Sidon k-sets) and sum (46080/|Stab|) c(T) / (k+1),
   which must equal C_{k+1} when no class at level k was pruned that has a size-(k+1) superset.
   Compile: gcc -O3 -o sidon6_count sidon6_count.c     Usage: ./sidon6_count lev12.bin lev13.bin ... */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#define N 64
int perm[720][N];
int main(int ac,char**av){int np=0; for(int c=0;c<46656;c++){int p[6],t=c,s=0;for(int i=0;i<6;i++){p[i]=t%6;t/=6;s|=1<<p[i];} if(s!=63)continue;
  for(int x=0;x<N;x++){int y=0;for(int i=0;i<6;i++)if(x>>i&1)y|=1<<p[i];perm[np][x]=y;}np++;}
 for(int a=1;a<ac;a++){FILE*f=fopen(av[a],"rb");uint64_t m;long long C=0,L=0;int sz=0,bad=0;
  while(fread(&m,8,1,f)==1){int e[64],n=0;for(uint64_t t=m;t;t&=t-1)e[n++]=__builtin_ctzll(t);sz=n;
   static uint8_t sum[4096];memset(sum,0,4096);
   int p3[64];for(int x=0;x<64;x++){int r=0,q=1;for(int i=0;i<6;i++){r+=(x>>i&1)*q;q*=3;}p3[x]=r;}
   for(int i=0;i<n;i++)for(int j=0;j<i;j++){int s=p3[e[i]]+p3[e[j]];if(sum[s])bad++;sum[s]=1;}
   int c=0;for(int v=0;v<64;v++)if(!(m>>v&1)){int ok=1;for(int j=0;j<n;j++)if(sum[p3[e[j]]+p3[v]])ok=0;c+=ok;}
   int st=0;for(int q=0;q<720;q++)for(int i=0;i<n;i++){int t=e[i]^0; int im0=perm[q][e[0]]; // translate so image of e[0] is e[i]
      int tr=im0^t,ok=1;for(int j=0;j<n&&ok;j++)if(!(m>>(perm[q][e[j]]^tr)&1))ok=0;st+=ok;}
   C+=46080/st;L+=(long long)(46080/st)*c;}
  printf("size %d sets %lld ext-sum %lld /(k+1)=%.4f nonSidon %d\n",sz,C,L,(double)L/(sz+1),bad);}}
