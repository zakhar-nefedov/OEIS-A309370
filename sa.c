#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
static int n,N,K; static int tern[1<<14]; static int *cnt;
static unsigned long long rs;
static inline unsigned long long rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
#define SC(a,b) (tern[a]+tern[b])
int S[1<<14],in[1<<14];
static int conf(int i){int u=S[i],c=0;for(int j=0;j<K;j++)if(j!=i)c+=cnt[SC(u,S[j])]-1;return c;}
int main(int argc,char**argv){
 n=atoi(argv[1]);K=atoi(argv[2]);double secs=atof(argv[3]);rs=atoll(argv[4])*2654435761ULL+1;
 double T0=argc>5?atof(argv[5]):0.65, T1=argc>6?atof(argv[6]):0.05;
 N=1<<n;int T3=1;for(int i=0;i<n;i++)T3*=3;
 for(int x=0;x<N;x++){int t=0,p=1;for(int i=0;i<n;i++){if(x>>i&1)t+=p;p*=3;}tern[x]=t;}
 cnt=calloc(2*T3,sizeof(int));
 for(int i=0;i<K;){int x=rnd()%N;if(!in[x]){in[x]=1;S[i++]=x;}}
 long pen=0;
 for(int i=0;i<K;i++)for(int j=i+1;j<K;j++){int s=SC(S[i],S[j]);pen+=cnt[s];cnt[s]++;}
 double T=T0; clock_t st=clock(); long it=0,best=pen;
 while(pen>0){
  if((it&0xfff)==0){double el=(double)(clock()-st)/CLOCKS_PER_SEC; if(el>secs)break; T=(T0-T1)*(1-el/secs)+T1;}
  it++;
  int i=rnd()%K;
  if(rnd()&1){int i2=rnd()%K; if(conf(i2)>conf(i)) i=i2;}
  int v; do v=rnd()%N; while(in[v]);
  int u=S[i]; long d=0;
  for(int j=0;j<K;j++)if(j!=i){int s=SC(u,S[j]);cnt[s]--;d-=cnt[s];}
  for(int j=0;j<K;j++)if(j!=i){int s=SC(v,S[j]);d+=cnt[s];cnt[s]++;}
  if(d<=0 || exp(-d/T)*4294967296.0 > (double)(rnd()&0xffffffffULL)){
   S[i]=v;in[u]=0;in[v]=1;pen+=d; if(pen<best)best=pen;
  } else {
   for(int j=0;j<K;j++)if(j!=i)cnt[SC(v,S[j])]--;
   for(int j=0;j<K;j++)if(j!=i)cnt[SC(u,S[j])]++;
  }
 }
 if(pen==0){printf("FOUND n=%d K=%d it=%ld:",n,K,it);for(int i=0;i<K;i++)printf(" %d",S[i]);printf("\n");}
 else printf("fail n=%d K=%d best=%ld it=%ld\n",n,K,best,it);
}
