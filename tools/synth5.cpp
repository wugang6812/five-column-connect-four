// Small five-column real/zone synthesis, no stored opening policies as inputs.
#include <bits/stdc++.h>
using namespace std;
#ifndef HEIGHT
#define HEIGHT 9
#endif
using U=uint64_t;
constexpr int W=5,H=HEIGHT,S=10;
constexpr U mask=(1ULL<<H)-1,bot=0x10040100401ull,grid=bot*mask;
static_assert(bot==1+(1ull<<10)+(1ull<<20)+(1ull<<30)+(1ull<<40));
const int pw[]={1,3,9,27,81},fw[]={1,5,25,125,625};
int ht(U z,int i){return __builtin_popcountll((z>>(S*i))&mask);}
int pc(U z){return __builtin_popcountll(z);}
U moves(U z){return (z+bot)&grid;}
U drop(U z,int c){return moves(z)&(mask<<(S*c));}
U low(U&z){U a=z&-z;z-=a;return a;}
int col(U a){return __builtin_ctzll(a)/S;}
bool four(U b){for(int d:{1,9,10,11}){U q=b&(b>>d);if(q&(q>>(2*d)))return true;}return false;}
U hot(U p,U z){
 U r=(p<<1)&(p<<2)&(p<<3);
 for(int d:{S-1,S,S+1}){
   U m=(p<<d)&(p<<(2*d)),n=(p>>d)&(p>>(2*d));
   r|=(m&((p<<(3*d))|(p>>d)))|(n&((p>>(3*d))|(p<<d)));
 }
 return r&grid&~z;
}
bool cla(U b,U z){
 U next=moves(z);
 if(((b&(b<<1)&(b<<2))<<1)&next)return false;
 U danger=(b|next)&(bot|(b<<1)),front=next&0x5555555555555555ull;
 while(front){
   U m=low(front),a=(grid^(z^b))&~((m*0xAA)&(mask<<(S*col(m))));
   bool pass=true;
   for(int d:{9,10,11}){
     U r=a&(a>>d),e=danger|(danger>>d);
     if(r&(r>>(2*d))&(e|(e>>(2*d)))){pass=false;break;}
   }
   if(pass)return true;
 }
 return false;
}
struct State{U b,z;int l;
 U key()const{return (b+z+bot)|(U(l)<<50);}
 int lab(int i)const{return l/pw[i]%3;}
 int priority()const{return pc(z)+l%3+l/3%3+l/9%3+l/27%3+l/81%3;}
};
const int MAX=200000000;
struct Memo{int cost=0,fail=0,rep=0;};
struct Child{State state;int priority,index;};
struct Solve{
 bool real;int thresh;
 long calls=0,cap=25000000,leaf=0,win=0;
 unordered_map<U,Memo> mm;
 map<array<int,11>,int> out;
 int children(const State&s,int i,Child *p){
   int a=s.lab(i);
   if(a==2)return -2;
   U m=drop(s.z,i);
   if(a==0&&!m){
     if(real)return -2;
     p[0]={{s.b,s.z,s.l+2*pw[i]},0,0};
     return 1;
   }
   U b=s.b|m,z=s.z|m,w=b^z;
   int l=s.l+a*pw[i];
   if(four(b))return 0;
   if((real&&z==grid)||l==242)return -2;
   U wi=hot(w,z)&moves(z);if(wi)return -3-col(wi);
   U bt=hot(b,z),blk=bt&moves(z);
   if(blk&(blk-1))return 0;
   int n=0;
   for(int j=0;j<W;j++){
     if(!real&&m&&j!=i&&ht(s.z,i)+5>H)continue;
     int r=l/pw[j]%3;if(r==2)continue;
     U x=drop(z,j);
     if((!x&&real)||(blk&&blk!=x)||(x&(bt>>1)))continue;
     U v=z|x,u=hot(w|x,v);
     State ch{b,v,l+(x?0:pw[j])};
     if(cla(b,v))return -3-j;
     int score=pc(u&moves(v))*50+pc(u)*6+(i==j?5:0)-abs(j-2);
     int k=n++;
     while(k>0&&p[k-1].priority<score){p[k]=p[k-1];k--;}
     p[k]={ch,score,j};
   }
   return n;
 }
 int solve(const State&s,int limit){
   if(limit<=1)return limit;
   U k=s.key();
   if(auto it=mm.find(k);it!=mm.end()){
     const auto&x=it->second;
     if(x.cost)return x.cost;
     if(x.fail>=limit)return limit;
   }
   if(++calls>cap||mm.size()>7100000)throw 1;
   if(cla(s.b,s.z))return 0;
   if(hot(s.b,s.z)&moves(s.z)){mm[k].fail=MAX;return MAX;}
   Child p[5][5];int n[5]={},sum=1,rep=0;
   for(int i=0;i<5;i++){
     int r=children(s,i,p[i]);
     if(r==0){mm[k].fail=MAX;return MAX;}
     if(r<0){if(r< -2)rep+=fw[i]*(-3-r);continue;}
     n[i]=r;
   }
   bool stop=s.priority()<thresh;
   for(int cnt=1;cnt<=5;cnt++)for(int i=0;i<5;i++)if(n[i]==cnt){
     int best=limit-sum,at=-1;
     for(int j=0;j<cnt;j++){
       int v=solve(p[i][j].state,best);
       if(v<best){best=v;at=p[i][j].index;if(stop||v<=1)break;}
     }
     if(at<0){mm[k].fail=limit;return limit;}
     sum+=best;rep+=fw[i]*at;
   }
   mm[k]={sum,0,rep};return sum;
 }
 void rec(const State&s){
   assert(!four(s.b));
   if(cla(s.b,s.z)){leaf++;return;}
   auto a=mm.at(s.key());assert(a.cost);
   array<int,11> ar{};
   for(int i=0;i<5;i++){ar[i]=(s.b>>(10*i))&mask;ar[i+5]=ht(s.z,i);}
   ar[10]=s.l;
   if(!out.emplace(ar,a.rep).second)return;
   for(int i=0;i<5;i++){
     int t=s.lab(i),j=a.rep/fw[i]%5;
     if(t==2)continue;
     U m=drop(s.z,i);
     if(!t&&!m){if(!real)rec({s.b,s.z,s.l+pw[i]*2});continue;}
     U b=s.b|m,z=s.z|m;int l=s.l+pw[i]*t;
     assert(!four(b));
     if((real&&z==grid)||l==242)continue;
     U x=drop(z,j);
     if(x&&four((z|x)^b)){win++;continue;}
     assert((real&&x)||(!real&&l/pw[j]%3<2&&(!m||j==i||ht(s.z,i)+5<=H)));
     rec({b,z|x,l+(x?0:pw[j])});
   }
 }
 void run(string seq){
   State s{0,0,0};assert(seq.size()>=2&&seq.size()%2==0);
   for(char c:seq){U m=drop(s.z,c-'0');assert(m);if(pc(s.z)%2==0)s.b|=m;s.z|=m;}
   cout<<(real?"exact":"zone")<<H<<" "<<seq<<" cut="<<thresh;
   try{
     int c=solve(s,getenv("BOUND")?atoi(getenv("BOUND")):MAX);
     if(c>=(getenv("BOUND")?atoi(getenv("BOUND")):MAX))cout<<" failed";
     else{
       rec(s);
       cout<<" checked="<<out.size()<<" tree="<<c<<" claim="<<leaf<<" win="<<win;
       if(getenv("SAMPLE")||getenv("EXPORT")){
         bool sample=getenv("SAMPLE");
         if(!sample)assert(out.size()<=25000);
         vector<pair<array<int,11>,int>> v(out.begin(),out.end());
         if(sample){
           auto rank=[](const auto&x){
             int u=accumulate(x.first.begin()+5,x.first.begin()+10,0);
             for(int j=0;j<5;j++)u+=x.first[10]/pw[j]%3;
             return u;};
           sort(v.begin(),v.end(),[&](auto&a,auto&b){return rank(a)>rank(b);});
           assert(v.size()>=50);v.resize(50);sort(v.begin(),v.end());
         }
         ofstream f(string("tmp/")+(real?"real":"zone")+to_string(H)+(sample?"sample":seq));
         for(auto&[a,r]:v){for(int x:a)f<<x<<" ";f<<r<<"\n";}
       }
     }
   }catch(int){cout<<" LIMIT";}
   cout<<" calls="<<calls<<" cached="<<mm.size()<<endl;
 }
};
int main(int argc,char**argv){
 for(int i=3;i<argc;i++){Solve g;if(getenv("WORK"))g.cap=atol(getenv("WORK"));g.real=atoi(argv[1]);g.thresh=atoi(argv[2]);g.run(argv[i]);}
}
