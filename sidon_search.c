/* sidon_search.c -- simulated annealing for Sidon subsets of {0,1}^n (OEIS A309370)

   Compile:  gcc -O3 -march=native -o sidon_search sidon_search.c -lm

   1. Symmetric search: sets of size K that are unions of orbits of one signed permutation g.
        ./sidon_search sym n K seconds seed T0 T1 cycles flipmask [extra]
      cycles   cycle lengths, one digit each: "333" = three 3-cycles on coordinates
               0-2, 3-5, 6-8; remaining coordinates are fixed. "1" = no symmetry.
      flipmask coordinates complemented after permuting (0 = none).
      extra    use (K mod m) + extra*m fixed points instead of K mod m (m = order of g).
      Only orbits of full length m and fixed points of g are used.

   2. Extension: read a Sidon set from stdin (integers separated by spaces) and look for one
      with one more element, without symmetry, restarting from the given set.
        ./sidon_search extend n seconds seed T < set.txt

   A success prints "FOUND n=.. K=.. it=..: x1 x2 ...". Coordinate i of the vector encoded
   by x is binary digit i of x (least significant first). Check output with verify_lower.py.
   Temperature depends on CPU time, so a seed does not reproduce a run exactly. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <stdint.h>
#define MAXN 14
#define MAXK 1024
#define MAXM 16
static int n, N, T3, K;
static int tern[1<<MAXN];            /* base-3 code: tern[a]+tern[b] encodes a+b */
static int *cnt;                     /* number of pairs with a given sum */
static int tS[MAXK], V[MAXK];        /* current set: base-3 codes and integers */
static uint64_t rs;
static inline uint64_t rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (rs*0x2545F4914F6CDD1DULL)>>16;}
static double expo(void){return -log(((rnd()&0xffffffff)+1)/4294967296.0);} /* Exp(1) */
static double cpu(clock_t s){return (double)(clock()-s)/CLOCKS_PER_SEC;}
static void die(const char *m){fprintf(stderr,"error: %s\n",m);exit(2);}

static void setup(int n_, long long seed){
  n=n_; if(n<1||n>MAXN) die("n out of range");
  N=1<<n; T3=1; for(int i=0;i<n;i++) T3*=3;
  for(int x=0;x<N;x++){int t=0,p=1;for(int i=0;i<n;i++){if(x>>i&1)t+=p;p*=3;}tern[x]=t;}
  cnt=calloc(T3,sizeof *cnt); if(!cnt) die("out of memory");
  rs=(uint64_t)seed*2654435761ULL+88172645463325252ULL; for(int i=0;i<20;i++) rnd();
}
static void report(long it){
  printf("FOUND n=%d K=%d it=%ld:",n,K,it); for(int i=0;i<K;i++) printf(" %d",V[i]); puts("");
}

/* ---------- symmetric search ---------- */
static int g[1<<MAXN], osz[1<<MAXN], mem[1<<MAXN][MAXM], F[1<<MAXN], P[1<<MAXN], O[MAXK];
static uint8_t seen[1<<MAXN], used[1<<MAXN];

static int sym(int K_, double secs, double T0, double T1, const char *cyc, int flip, int extra){
  K=K_; if(K<1||K>MAXK||K>N) die("K out of range");
  int pm[MAXN], pos=0; for(int i=0;i<n;i++) pm[i]=i;
  for(const char *q=cyc;*q;q++){int L=*q-'0'; if(L<1||L>9||pos+L>n) die("bad cycle type");
    for(int i=0;i<L;i++) pm[pos+i]=pos+(i+1)%L;
    pos+=L;}
  if(flip<0||flip>=N) die("bad flipmask");
  for(int x=0;x<N;x++){int y=0;for(int i=0;i<n;i++)if(x>>i&1)y|=1<<pm[i];g[x]=y^flip;}
  int no=0, m=1;
  for(int x=0;x<N;x++) if(!seen[x]){int y=x,s=0;
    do{if(s==MAXM) die("orbit too long"); seen[y]=1;mem[no][s++]=y;y=g[y];}while(y!=x);
    osz[no++]=s; if(s>m) m=s;}
  /* usable orbits: full length and Sidon by themselves; or fixed points */
  int nf=0,np=0;
  for(int o=0;o<no;o++){int s=osz[o],ok=1;
    for(int i=0;i<s;i++)for(int j=0;j<i;j++) if(cnt[tern[mem[o][i]]+tern[mem[o][j]]]++) ok=0;
    for(int i=0;i<s;i++)for(int j=0;j<i;j++) cnt[tern[mem[o][i]]+tern[mem[o][j]]]=0;
    if(ok){if(s==m)F[nf++]=o; else if(s==1)P[np++]=o;}}
  int f=K%m+extra*m; if(f<0||f>K) die("bad extra");
  int q=(K-f)/m, B=q+f;
  if(f>np||q>nf){printf("infeasible: need %d fixed points (have %d), %d orbits (have %d)\n",f,np,q,nf);return 1;}
  if((f&&f==np)||(q&&q==nf)) die("no free orbit left to move to");
#define BASE(i) ((i)<q?(i)*m:q*m+(i)-q)
#define PICK(i) ((i)<q?F[rnd()%nf]:P[rnd()%np])
  for(int i=0;i<B;){int o=PICK(i); if(used[o]) continue; used[o]=1;O[i]=o;
    for(int j=0;j<osz[o];j++){V[BASE(i)+j]=mem[o][j];tS[BASE(i)+j]=tern[mem[o][j]];} i++;}
  long pen=0,best,it=0;
  for(int i=0;i<K;i++)for(int j=0;j<i;j++) pen+=cnt[tS[i]+tS[j]]++;
  best=pen; double T=T0; clock_t st=clock();
  while(pen>0){
    if((it&0xfff)==0){double e=cpu(st); if(e>secs)break; T=(T0-T1)*(1-e/secs)+T1;}
    it++;
    int i=rnd()%B, s=i<q?m:1, b=BASE(i), o; do o=PICK(i); while(used[o]);
    /* cheap rejection from one representative; the slack of 8 is heuristic */
    int r=0; for(int j=0;j<K;j++) r+=cnt[tS[b]+tS[j]]; r-=cnt[2*tS[b]]+K-1;
    double lim=T*expo(); int L=r+(int)lim+8, d=0, tv=tern[mem[o][0]];
    for(int j=0;j<K&&d<=L;j++) d+=cnt[tv+tS[j]];
    if(d>L) continue;
    /* exact change of the penalty */
    int nw[MAXM],old[MAXM]; long D=0;
    for(int k=0;k<s;k++){nw[k]=tern[mem[o][k]];old[k]=tS[b+k];}
    for(int k=0;k<s;k++){for(int j=0;j<K;j++)if(j<b||j>=b+s)D-=--cnt[old[k]+tS[j]];
      for(int l=0;l<k;l++)D-=--cnt[old[k]+old[l]];}
    for(int k=0;k<s;k++){for(int j=0;j<K;j++)if(j<b||j>=b+s)D+=cnt[nw[k]+tS[j]]++;
      for(int l=0;l<k;l++)D+=cnt[nw[k]+nw[l]]++;}
    if(D<=lim*s){used[O[i]]=0;used[o]=1;O[i]=o;
      for(int k=0;k<s;k++){tS[b+k]=nw[k];V[b+k]=mem[o][k];}
      pen+=D; if(pen<best)best=pen;}
    else for(int k=0;k<s;k++){
      for(int j=0;j<K;j++)if(j<b||j>=b+s){cnt[nw[k]+tS[j]]--;cnt[old[k]+tS[j]]++;}
      for(int l=0;l<k;l++){cnt[nw[k]+nw[l]]--;cnt[old[k]+old[l]]++;}}
  }
  if(pen==0){report(it);return 0;}
  printf("fail n=%d K=%d cycles=%s flip=%d best=%ld end=%ld it=%ldM\n",n,K,cyc,flip,best,pen,it/1000000);
  return 1;
}

/* ---------- extension by one element, no symmetry ---------- */
static int extend(double secs, double T){
  static int S0[MAXK]; static uint8_t in[1<<MAXN]; int K0=0,x;
  while(scanf("%d",&x)==1){if(K0>=MAXK-1||x<0||x>=N)die("bad input set");S0[K0++]=x;}
  if(!K0||K0>=N) die("bad input set");
  K=K0+1; long it=0,best=-1; int R=0; clock_t st=clock();
  for(;;){ R++;
    memset(in,0,sizeof in); memset(cnt,0,T3*sizeof *cnt);
    for(int i=0;i<K0;i++){if(in[S0[i]])die("repeated element");in[S0[i]]=1;V[i]=S0[i];}
    int v; do v=rnd()&(N-1); while(in[v]); V[K0]=v; in[v]=1;
    for(int i=0;i<K;i++) tS[i]=tern[V[i]];
    long pen=0; for(int i=0;i<K;i++)for(int j=0;j<i;j++) pen+=cnt[tS[i]+tS[j]]++;
    if(best<0||pen<best)best=pen;
    for(long c=0;pen>0&&c<30000000;c++){ it++;
      if(!(c&4095)&&cpu(st)>secs){
        printf("fail target %d best=%ld restarts=%d it=%ldM\n",K,best,R,it/1000000);return 1;}
      int i=rnd()%K,u=V[i],tu=tS[i],r=0;
      for(int j=0;j<K;j++)if(j!=i)r+=cnt[tu+tS[j]]-1;
      if(r==0&&(rnd()&3)) continue;              /* favour elements in conflict */
      do v=rnd()&(N-1); while(in[v]);
      int tv=tern[v],d=0; double lim=r+T*expo();
      for(int j=0;j<K&&d<=lim+6;j++)if(j!=i)d+=cnt[tv+tS[j]];   /* heuristic slack 6 */
      if(d>lim+6) continue;
      for(int j=0;j<K;j++)if(j!=i)cnt[tu+tS[j]]--;
      d=0; for(int j=0;j<K;j++)if(j!=i)d+=cnt[tv+tS[j]];
      if(d<=lim){for(int j=0;j<K;j++)if(j!=i)cnt[tv+tS[j]]++;
        V[i]=v;tS[i]=tv;in[u]=0;in[v]=1;pen+=d-r; if(pen<best)best=pen;}
      else for(int j=0;j<K;j++)if(j!=i)cnt[tu+tS[j]]++;
    }
    if(pen==0){report(it);return 0;}
  }
}

int main(int c,char **a){
  if(c>=10&&!strcmp(a[1],"sym")){setup(atoi(a[2]),atoll(a[5]));
    return sym(atoi(a[3]),atof(a[4]),atof(a[6]),atof(a[7]),a[8],atoi(a[9]),c>10?atoi(a[10]):0);}
  if(c==6&&!strcmp(a[1],"extend")){setup(atoi(a[2]),atoll(a[4]));return extend(atof(a[3]),atof(a[5]));}
  fprintf(stderr,"usage: %s sym n K seconds seed T0 T1 cycles flipmask [extra]\n"
                 "       %s extend n seconds seed T < set.txt\n",a[0],a[0]);
  return 2;
}
