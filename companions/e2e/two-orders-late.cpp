/* Two orders X and Y with ONE number and the same slots, and the servers' words about them on their way (two-orders-model.py has the slots, with answers that come at once).
 *   c++ -O2 -std=c++17 -o /tmp/late e2e/two-orders-late.cpp && /tmp/late          the full world of the hacked server, the first fault with three honest ones, and that of each weaker rule: some minutes
 *
 * The trader gives each order to each server once, at any time. An order is looked at for as long as it takes, then it is open or refused, for whatever reason (no money yet, or the number has not come: he can bring about both), and what is opened is passed
 * on to the others. A line keeps its order and may be as slow as it likes. What is said of an order o (orders-server/server.ts, `passed`):
 *   P  "I have taken o"
 *   W  "nothing against o": the answer, at once, if no other one is open here
 *   O  "in the way here is r": else. r stays, and o is not signed over there until its W comes
 *   both others have o: r ends here, and they get W for o
 *   an order that was answered with O and gets no W ends (server.ts: after a second; here: when no word is on its way and nothing is being looked at)
 *   an order that was signed never gives way
 * A server signs only what every other one has given its word on. (That it goes on after 250 ms when one says NOTHING is the limit "is slow" on the page, and not in here.)
 * Three honest servers and a cheating trader:
 *   CHOICE  an order that was open at two servers, so that it would have been filled, is ended all the same. THIS HAPPENS with the servers' rules (known; docs/pool-orders.md, "What a free look is still worth"): a server that
 *           has just given the second order up again has told the others of it before, or the second one ends at the third server and the one that was told "in the way" never hears of that. All of it while the words of the beginning are on
 *           their way. How seldom that is, and that a second order which comes later ends nothing, is in the scenes of orders-servers.ts, not in here: the weaker rules show CHOICE too
 *   STUCK   all is said, and an order that is open at two servers has not got its words
 * Two honest servers and a hacked one that signs all, says all and brings all:
 *   PAIR    both orders are signed by honest servers */
#include <cstdio>
#include <string>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <cstring>
#include <map>
using namespace std; typedef unsigned char u8;
enum{NONE,DEAD,CHECK,OPEN,SIGNED};
struct Sv{u8 st[2],word[2],by[2],ag[2];};
struct S{Sv v[3];string l[9];u8 g[6];u8 look;};           // l[a*3+b]
bool evil,first_;int n;const int ALL=7,HACK=4;bool both_,stubborn,stale,old_,mute_,given;
string enc(const S&s){string k;for(int i=0;i<n;i++){k.append((const char*)&s.v[i],8);k.push_back(s.g[2*i]|s.g[2*i+1]<<1);}k.push_back(s.look);for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b){k+=s.l[a*3+b];k.push_back((char)99);}return k;}
S dec(const string&k){S s;memset(s.v,0,sizeof s.v);memset(s.g,0,6);size_t p=0;for(int i=0;i<n;i++){memcpy(&s.v[i],&k[p],8);p+=8;s.g[2*i]=k[p]&1;s.g[2*i+1]=k[p]>>1;p++;}s.look=k[p++];for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b){while(k[p]!=99)s.l[a*3+b].push_back(k[p++]);p++;}return s;}
string same(const S&s){if(evil)return enc(s);int p[3]={0,1,2};string best;do{S t;for(int k=0;k<3;k++){t.v[k]=s.v[p[k]];auto f=[&](u8 b){u8 r=0;for(int q=0;q<3;q++)if(b>>p[q]&1)r|=1<<q;return r;};for(int o=0;o<2;o++){t.v[k].word[o]=f(s.v[p[k]].word[o]);t.v[k].by[o]=f(s.v[p[k]].by[o]);t.v[k].ag[o]=f(s.v[p[k]].ag[o]);t.g[2*k+o]=s.g[2*p[k]+o];}}for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b)t.l[a*3+b]=s.l[p[a]*3+p[b]];t.look=s.look;string e=enc(t);if(best.empty()||e<best)best=e;}while(next_permutation(p,p+3));return best;}
enum{P=0,O=1,W=2};char msg(int k,int o){return k*2+o;}
void say(S&s,int i,int to,int k,int o){if(to<n)s.l[i*3+to].push_back(msg(k,o));}
void arrives(S&s,int i,int o,int frm,int kind){Sv&v=s.v[i];int r=1-o,bit=frm<0?HACK:1<<frm;bool honest=frm>=0;v.by[o]|=bit;if(!old_)v.by[r]&=~bit;if(stale)v.word[o]|=bit;
 if(v.st[r]>=OPEN){if(v.st[r]==OPEN&&(both_||((v.by[o]|1<<i)==ALL&&!stubborn))){v.st[r]=DEAD;if(both_){if(honest&&kind==P)say(s,i,frm,O,r);}else for(int j=0;j<n;j++)if(j!=i&&v.by[o]>>j&1)say(s,i,j,W,o);}
  else{if(given&&v.st[r]==SIGNED&&(v.by[o]|1<<i)==ALL)for(int j=0;j<n;j++)if(j!=i)say(s,i,j,W,o);
  if(kind==O)v.ag[r]|=bit;else if(honest)say(s,i,frm,mute_?W:O,mute_?o:r);return;}}
 else if(kind==P&&honest)say(s,i,frm,W,o);
 if(v.st[o]==NONE)v.st[o]=CHECK;}
struct Nd{const string*from;string how;};unordered_map<string,pair<const string*,string>>way;vector<const string*>todo;map<string,string>found;
void note(const char*k,const string*s,string a){if(found.count(k))return;string out=a;while(way[*s].first){auto&w=way[*s];out=w.second+" > "+out;s=w.first;}found[k]=out;if(first_)throw 1;}
string world(bool e,string v,bool f){evil=e;first_=f;n=evil?2:3;way.clear();todo.clear();found.clear();both_=v=="both";stubborn=v=="stubborn";stale=v=="stale";old_=v=="old";mute_=v=="mute";given=v=="given";
 S s0;memset(s0.v,0,sizeof s0.v);for(int i=0;i<6;i++)s0.g[i]=i<2*n;s0.look=0;auto it=way.emplace(same(s0),make_pair((const string*)0,string())).first;todo.push_back(&it->first);const char*N="XY";
 try{for(size_t z=0;z<todo.size();z++){const string*key=todo[z];if(z%10000000==9999999)fprintf(stderr,"   %zu looked at, %zu known\n",z+1,way.size());S s=dec(*key);
  auto go=[&](S&t,string h){if(t.look){int k=0;for(int i=0;i<n;i++)k+=t.v[i].st[0]>=OPEN;if(k<2){note("CHOICE",key,h);return;}}auto r=way.emplace(same(t),make_pair(key,h));if(r.second)todo.push_back(&r.first->first);};
  bool quiet=true,chk=false;for(auto&l:s.l)if(!l.empty())quiet=false;for(int i=0;i<n;i++)for(int o=0;o<2;o++)chk|=s.v[i].st[o]==CHECK;
  for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y&&!s.l[x*3+y].empty()){S t=s;string&l=t.l[x*3+y];int k=l[0]/2,o=l[0]%2;l.erase(0,1);if(k==W){t.v[y].word[o]|=1<<x;t.v[y].ag[o]&=~(1<<x);}else arrives(t,y,o,x,k);go(t,to_string(y)+" hears from "+to_string(x)+(k==P?" taken ":k==O?" in the way is ":" nothing against ")+N[o]);}
  for(int i=0;i<n;i++)for(int o=0;o<2;o++){int r=1-o;auto&w=s.v[i];string I=to_string(i),Q(1,N[o]);
   if(s.g[2*i+o]&&w.st[o]==NONE){S t=s;t.v[i].st[o]=CHECK;t.g[2*i+o]=0;go(t,"give "+Q+" to "+I);}
   if(w.st[o]==CHECK){S t=s;t.v[i].st[o]=DEAD;go(t,I+" refuses "+Q);if(w.st[r]<OPEN){S u=s;u.v[i].st[o]=OPEN;for(int j=0;j<n;j++)if(j!=i)say(u,i,j,P,o);go(u,I+" takes "+Q);}}
   if(w.st[o]==OPEN){if(evil||!s.look||o){S t=s;t.v[i].st[o]=DEAD;go(t,I+" gives up "+Q);}else if(w.ag[o]&&quiet&&!chk){S t=s;t.v[i].st[o]=DEAD;go(t,I+" gives up "+Q+": no word came");}
    if(evil&&(w.word[o]>>(1-i)&1)){string h=I+" signs "+Q;for(int j=0;j<n;j++)if(s.v[j].st[r]==SIGNED)note("PAIR",key,h);S t=s;t.v[i].st[o]=SIGNED;go(t,h);}}
   if(evil)for(int k=0;k<2;k++){S t=s;arrives(t,i,o,-1,k);go(t,"hacked to "+I+(k?" in the way is ":" taken ")+Q);}}
  if(!evil&&!s.look){int k=0;for(int i=0;i<n;i++)k+=s.v[i].st[0]==OPEN;if(k>=2){S t=s;t.look=1;go(t,"the price is out");}}
  if(s.look&&quiet&&!chk)for(int i=0;i<n;i++)if(s.v[i].st[0]==OPEN)for(int j=0;j<n;j++)if(j!=i&&!(s.v[i].word[0]>>j&1))note("STUCK",key,"all is said");}
 }catch(int){}
 string k;printf("%s, %s: %zu states%s",v.c_str(),evil?"one hacked":"three honest",way.size(),found.empty()?", no fault":"");for(auto&f:found){printf("\n   %s: %s",f.first.c_str(),f.second.c_str());k+=f.first;}printf("\n");fflush(stdout);return k;}
/** each weaker rule, and the fault that it must show. both: the one that comes late ends the one that stands (4335f09db). stubborn: nobody gives way. old: who has moved on to the other order still counts for the first. stale: what was said of an order before it was passed on counts as a word. mute: the word is given whatever stands there. given: a signed one gives way (2018e7f8) */
int main(int c,char**a){if(c>2){world(a[1][0]=='1',a[2],false);return 0;}
 bool ok=world(true,"new",false).empty();for(string v:{"new","both","stubborn","old"})ok&=world(false,v,true)=="CHOICE";for(string v:{"stale","mute","given"})ok&=world(true,v,true)=="PAIR";printf(ok?"as claimed\n":"NOT AS CLAIMED\n");return !ok;}
