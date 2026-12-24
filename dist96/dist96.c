#include <stdio.h>
/* Section 5.5: enumerates the distance distributions that the constraints of that section
   allow for a Sidon set of size 25 in {0,1}^7, and counts those with N_7 = 0 and N_7 = 2.
   Usage: ./dist96 [anything]; with an argument, N_d is required to be even for d >= 1, as in
   the paper; without it the evenness constraint is dropped, for comparison.

   distance distributions N_0..N_7 for a Sidon set of size 25 in {0,1}^7:
   N_0 = 25, sum = 625, 0 <= N_d <= c_d, N_d even (d>=1),
   for all k: sum_d N_d K_k(d) >= C(7,k) and == C(7,k) mod 8 */
long C(int n,int k){ if(k<0||k>n) return 0; long r=1; for(int i=0;i<k;i++) r=r*(n-i)/(i+1); return r; }
long K[8][8];
int main(int argc,char**argv){
  int even = argc>1;
  for(int k=0;k<8;k++) for(int d=0;d<8;d++){ long s=0; for(int j=0;j<=k;j++) s+=((j&1)?-1:1)*C(d,j)*C(7-d,k-j); K[k][d]=s; }
  long cap[8]; cap[0]=25; for(int d=1;d<8;d++){ long a=1L<<d, b=1L<<(8-d); cap[d]=C(7,d)*(a<b?a:b); }
  long tot=0, n7z=0, n7two=0; int st = even?2:1;
  long N[8]; N[0]=25;
  for(N[1]=0;N[1]<=cap[1];N[1]+=st) for(N[2]=0;N[2]<=cap[2];N[2]+=st)
  for(N[6]=0;N[6]<=cap[6];N[6]+=st) for(N[7]=0;N[7]<=cap[7];N[7]+=st)
  for(N[3]=0;N[3]<=cap[3];N[3]+=st) for(N[4]=0;N[4]<=cap[4];N[4]+=st){
    N[5]=625-25-N[1]-N[2]-N[3]-N[4]-N[6]-N[7];
    if(N[5]<0) break; if(N[5]>cap[5]) continue; if(even && (N[5]&1)) continue;
    int ok=1;
    for(int k=0;k<8&&ok;k++){ long s=0; for(int d=0;d<8;d++) s+=N[d]*K[k][d];
      long b=C(7,k); if(s<b || ((s-b)%8)!=0) ok=0; }
    if(ok){ tot++; if(N[7]==0) n7z++; if(N[7]==2) n7two++; }
  }
  printf("even=%d total=%ld N7=0:%ld N7=2:%ld\n", even, tot, n7z, n7two);
}
