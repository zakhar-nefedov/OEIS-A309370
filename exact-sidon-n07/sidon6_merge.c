/* sidon6_merge.c -- merge chunk files of canonical masks, removing duplicates.
   Usage: ./sidon6_merge OUT IN1 IN2 ... */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int cmp(const void*a,const void*b){uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b;return x<y?-1:x>y;}
int main(int c,char**v){ // merge v[2..] into v[1]
 long tot=0; uint64_t *buf=NULL;
 for(int i=2;i<c;i++){FILE*f=fopen(v[i],"rb");fseek(f,0,2);long k=ftell(f)/8;rewind(f);
   buf=realloc(buf,8*(tot+k)); if(fread(buf+tot,8,k,f)){} tot+=k; fclose(f);}
 qsort(buf,tot,8,cmp); long u=0; for(long i=0;i<tot;i++) if(!u||buf[i]!=buf[u-1]) buf[u++]=buf[i];
 FILE*o=fopen(v[1],"wb"); fwrite(buf,8,u,o); fclose(o); printf("%ld unique of %ld\n",u,tot);}
