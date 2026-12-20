// Simulated annealing for Sidon sets in {0,1}^n (integer addition).
// Penalty = sum over pair-sums s of C(cnt[s],2), pairs of distinct elements.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
static int n,N,K,T3; static int tern[4096]; static int *cnt;
static unsigned long long rs;
static inline unsigned long long rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static inline int sumcode(int a,int b){return tern[a]+tern[b];}
int main(int argc,char**argv){
  n=atoi(argv[1]);K=atoi(argv[2]);double secs=atof(argv[3]);rs=atoll(argv[4])*2654435761ULL+1;
  N=1<<n;T3=1;for(int i=0;i<n;i++)T3*=3;
  for(int x=0;x<N;x++){int t=0,p=1;for(int i=0;i<n;i++){if(x>>i&1)t+=p;p*=3;}tern[x]=t;}
  cnt=calloc(2*T3,sizeof(int));
  int S[4096],in[4096];memset(in,0,sizeof in);
  for(int i=0;i<K;){int x=rnd()%N;if(!in[x]){in[x]=1;S[i++]=x;}}
  long pen=0;
  for(int i=0;i<K;i++)for(int j=i+1;j<K;j++){int s=sumcode(S[i],S[j]);pen+=cnt[s];cnt[s]++;}
  double T=1.0; clock_t st=clock(); long it=0; long best=pen;
  while(pen>0){
    if((it&0xffff)==0){double el=(double)(clock()-st)/CLOCKS_PER_SEC; if(el>secs)break; T=0.6*(1-el/secs)+0.05;}
    it++;
    int i=rnd()%K, v; do v=rnd()%N; while(in[v]);
    int u=S[i];
    // remove u
    long d=0;
    for(int j=0;j<K;j++)if(j!=i){int s=sumcode(u,S[j]);cnt[s]--;d-=cnt[s];}
    for(int j=0;j<K;j++)if(j!=i){int s=sumcode(v,S[j]);d+=cnt[s];cnt[s]++;}
    if(d<=0 || exp(-d/T)*4294967296.0 > (rnd()&0xffffffffULL)){
      S[i]=v;in[u]=0;in[v]=1;pen+=d; if(pen<best)best=pen;
    } else {
      for(int j=0;j<K;j++)if(j!=i){cnt[sumcode(v,S[j])]--;}
      for(int j=0;j<K;j++)if(j!=i){cnt[sumcode(u,S[j])]++;}
    }
  }
  if(pen==0){printf("FOUND n=%d K=%d it=%ld:",n,K,it);for(int i=0;i<K;i++)printf(" %d",S[i]);printf("\n");}
  else printf("fail n=%d K=%d best=%ld it=%ld\n",n,K,best,it);
}
