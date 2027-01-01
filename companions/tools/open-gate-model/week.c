/* Second version. One bot, one week of 1 s prices, every pricing rule on the same data. What changed against sim.c: gains are measured against the
 * average exchange price 3 to 10 s AFTER the fill (so no rule is good by construction), prices older than the limit cannot be used, the public price is
 * LAG s behind the exchange, two-step fills use the mark of the moment of the fill, and an honest trader's costs are measured on the same run.
 * The bot sees the exchange at once and lands at once. Two accounts (one long, one short), half the pool each, open at edge > ko, close at edge > kc,
 * the best pair of 81 is printed. Opening costs him sp + 10 bps; the pool gets sp - 10. "pool worst" = the bot for whom the fees come back (the market's maker).
 * rules: 0 at the mark | 1 gate of #79 | 2 gate + closes at the worse of mark and source | 3 worse of mark and a price of the trader's choice, at most A s old
 *  4 first price D s after the order | 5 any price D..D+A s after it, the bot chooses | 6 as 4, but the bot may let it lapse during A s after seeing the price (pays the spread)
 *  user tokens, source = average over W s: 7 gate on the posted average | 8 average over the W s after the order | 9 as 8, may lapse | 10 as 8 + never better than the pushers' last spot, may lapse */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
static double *x,*cs; static long N;
static long cl(long i){ return i<0?0:(i>=N?N-1:i); }
static double at(long i){ return x[cl(i)]; }
static double avg(long a,long b){ a=cl(a); b=cl(b); return (cs[b+1]-cs[a])/(b-a+1); }
static int cmp(const void*a,const void*b){ double d=*(double*)a-*(double*)b; return d<0?-1:d>0; }
int main(int c,char**v){
  FILE*f=fopen(v[1],"rb"); if(!f) return 1; fseek(f,0,SEEK_END); N=ftell(f)/8; rewind(f); x=malloc(N*8); if(fread(x,8,N,f)!=(size_t)N) return 1; fclose(f);
  cs=malloc((N+1)*8); cs[0]=0; for(long i=0;i<N;i++) cs[i+1]=cs[i]+x[i];
  int rule=atoi(v[2]); double C=atof(v[3]); int P=atoi(v[4]),land=atoi(v[5]),A=atoi(v[6]); double lim=atof(v[7]),sp=atof(v[8]),beta=atof(v[9]),ccl=atof(v[10]); int D=atoi(v[11]),LAG=atoi(v[12]),W=atoi(v[13]); double LC=c>16?atof(v[16]):sp; int every=c>17?atoi(v[17]):0;
  enum{K=9}; double KO[K]={-5,2,5,10,20,31,40,60,100},KC[K]={-1,2,5,10,15,20,30,50,100}; static double raw[K][K],cost[K][K]; static long n[K][K]; static char pos[K][K][2];
  double band=sp<30?sp:30; if(rule==0) band=1e9;
  double m=x[0],e=x[0],src=x[0],acc=0; long last=0,hn=0,ref=0; double *hs=malloc(N/30*8+80),hsum=0;
  for(long i=0;i<N;i++){
    int push=rule>=7;
    if(i%P==0){ last=i-land; src=push?avg(last-W+1,last):at(last-LAG); }
    for(acc+=1;acc>=C;acc-=C){ e=push?src:e+(src-e)*.5; double l=m*lim/1e4,g=e-m; m+=fabs(g)<=l?g:(g>0?l:-l); }
    double X=x[i],F=avg(i+3,i+10),b=0,s=0,cb,cs_; int open=1;                      /* b: price to buy at, s: price to sell at */
    int two=rule>=4&&rule!=7; long o=two?i-D-(push?W:0):i;                         /* when the order was given */
    if(!two){
      double lo=1e300,hi=0; int can=0; long from=i-A; if(from<last) from=last;
      if(push){ can=fabs(src-m)/m*1e4<=band; }
      else for(long j=from;j<=i;j++){ double y=j==last?src:at(j-LAG); if(i-j>A) continue; if(y<lo)lo=y; if(y>hi)hi=y; if(fabs(y-m)/m*1e4<=band)can=1; }
      b=s=m; cb=cs_=m; open=rule==0||can;
      if(rule==2){ cb=fmax(m,lo); cs_=fmin(m,hi); } if(rule==3){ b=cb=fmax(m,lo); s=cs_=fmin(m,hi); open=1; }
    } else {
      double lo,hi; if(push){ lo=hi=avg(i-W+1,i); if(rule==10){ double y=at(i-2); lo=fmax(lo,y); hi=fmin(hi,y);} }
      else { lo=hi=at(o+D-LAG); }
      b=cb=fmax(m,lo); s=cs_=fmin(m,hi);
    }
    double B=b,S=s,Cb=cb,Cs=cs_,V=X; int sees=!two;
    if(rule==5){ long t=o+D; double lo=1e300,hi=0; for(long j=t;j<=t+A;j++){ double y=at(j-LAG); if(y<lo)lo=y; if(y>hi)hi=y; } B=Cb=fmax(m,lo); S=Cs=fmin(m,hi); V=at(t+A); F=avg(t+A+3,t+A+10); sees=1; }
    if(rule==6||rule==9||rule==10){ V=at(i+A); F=avg(i+A+3,i+A+10); }
    double ub=beta*fabs(B-m)/m*1e4,us=beta*fabs(S-m)/m*1e4;
    double eb=(V-B)/X*1e4-ub,es=(S-V)/X*1e4-us,gb=(V-Cb)/X*1e4-ub-ccl,gs=(Cs-V)/X*1e4-us-ccl;       /* what he sees */
    double Eb=(F-B)/X*1e4-ub,Es=(S-F)/X*1e4-us,Gb=(F-Cb)/X*1e4-ub-ccl,Gs=(Cs-F)/X*1e4-us-ccl;       /* what it was worth */
    double sg=(at(o)-at(o-2))/X*1e4+(at(o)-m)/X*1e4; int lapse=rule==6||rule==9||rule==10;             /* what he knows when he gives a two-step order */
    if(two&&o<0) continue;
    for(int a=0;a<K;a++) for(int k=0;k<K;k++) for(int q=0;q<2;q++){
      double si=q?-sg:sg, eo=q?es:eb, Eo=q?Es:Eb, ec=q?gb:gs, Ec=q?Gb:Gs;
      if(!pos[a][k][q]){ if(!open) continue;
        if(sees){ if(eo>KO[a]){ pos[a][k][q]=1; raw[a][k]+=Eo; n[a][k]++; } }
        else if(lapse){ if(i%(D+A+(push?W:0)+1)==0&&(every||si>KO[a])){ if(eo>(every?KO[a]:0)){ pos[a][k][q]=1; raw[a][k]+=Eo; n[a][k]++; } else cost[a][k]+=LC; } }
        else if(si>KO[a]){ pos[a][k][q]=1; raw[a][k]+=Eo; n[a][k]++; }
      } else if(sees? ec>KC[k] : lapse? ((every||-si>KC[k])&&ec>(every?KC[k]:0)) : -si>KC[k]){ pos[a][k][q]=0; raw[a][k]+=Ec; } }
    if(i%60==30&&i>100){ int up=(i/60)&1; double shown=at(o); if(!open) ref++; else { double bb=rule==3?fmax(m,at(i-LAG)):b, ss=rule==3?fmin(m,at(i-LAG)):s; double sl=(up?bb-shown:shown-ss)/shown*1e4; hs[hn++]=sl; hsum+=sl; } }
  }
  double bt=0,wp=0,pb=0; int ba=0,bk=0,wa=0,wk=0; long bn=0,wn=0; for(int a=0;a<K;a++) for(int k=0;k<K;k++){ double t=raw[a][k]-(sp+10)*n[a][k]-cost[a][k],p=-raw[a][k]+(sp-10)*n[a][k]+cost[a][k]; if(t>bt){bt=t;bn=n[a][k];pb=p;ba=a;bk=k;} if(p<wp){wp=p;wn=n[a][k];wa=a;wk=k;} }
  qsort(hs,hn,8,cmp);
  printf("%-8s|%-44s| bot best %6.2f %% (%4ld, open>%g close>%g), pool then %7.2f %% | pool worst %7.2f %% (%4ld, open>%g close>%g)\n",v[14],v[15],bt/200,bn,KO[ba],KC[bk],pb/200,wp/200,wn,KO[wa],KC[wk]);
}
