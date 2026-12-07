// Independent exhaustive full-board replay of sg5.py, both height families.
// g++ -std=c++20 -O3 -march=native -fopenmp replay.cpp -o replay
// replay [first_b=5] [last_b=10] [M=0 (both), 1 (tight), 3 (mid)]
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
#include <omp.h>
using namespace std;
using U=__uint128_t;
constexpr U one(int r){return U(1)<<r;}
constexpr unsigned tight[]={
    0x2c00403,0x80a02,0x3180204,0x80607,0x17c00802,0x14800809,0x1440080a,0x440100b,0x3140c0c,0x14400403,
    0x6400602,0x2d8040f,0x1940610,0x2980611,0x18c02403,0x2d41c13,0x13400602,0x1580415,0x2900416,0x2e42e02,
    0x2980602,0x2880419,0x2900403,0x19403602,0x1040341c,0xfc0301d,0x19003c03,0x2dc061f,0x19804003,0x3082821,
    0x3c00622,0x2400601,0x19004803,0x19804a03,0x44626,0x2e40602,0x3180604,0x2980629,0x11800604,0x2d4542b,
    0x2d0062c,0x18c062d,0x5405c04,0x3c0502f,0x18400803,0x3146203,0x1d00832,0xb000633,0x2ec0831,0x19406835,
    0x6c06c03,0x1700803,0x4400638,0x6c00639,0x2ec063a,0x12407604,0x2406e3c,0x1100603d,0x740604,0x1380083f,
    0x1d88004,0x1e40604,0x18808242,0x2240643,0x6c00604,0x12008a03,0x4408846,0x4008e03,0x13c07c48,0x18c00403,
    0x2949402,0x11809604,0x1040924c,0x30c4e4d,0xfc00602,0x1000064f,0x1400a002,0x13800651,0x168a403,0x2e8a602,
    0x4000654,0x7c00403,0x2d8ac03,0x1980aa57,0x3c00658,0x1f0b203,0x2880604,0x1cc065b,0x1380b803,0x1340404,
    0x314bc03,0x1880085f,0x13800660,0x440c203,0x1500403,0x18c00404,0x10800464,0x2980465,0x2400666,0x1380c667,
    0x11000204,0x1d80869,0x318026a,0x2980601,0x380066c,0x188d66d,0x314d06e,0x288c46f,0x1840ba70,0x4000671,
    0x7400803,0x4400673,0x1600604,0x1d8ea03,0x14400676,0x2d8e877,0x18ce478,0x30cb479,0x14400803,0x15cf603,
    0x14400203,0x440f87d,0x18c01e02,0x1a00fc7f,0x19cf480,0x2d40681,0x89c82,0x2c41a83,0x1580403,0xcc0485,
    0x2410c03,0x19c1e02,0x1611003,0x2e11203,0x1880068a,0x2d50e8b,0x10400602,0x11811a02,0xfc0048e,0x224068f,
    0xcc0403,0x18400691,0xb000692,0x13412602,0x2900694,0x10c00602,0x18812a96,0x28d2097,0x2953056,0x12003202,
    0xfc0049a,0x18400403,0x1881369c,0x1000049d,0x18d3c02,0x135329f,0x28002a0,0x14014203,0x2c404a2,0x1340602,
    0x18400404,0x140148a5,0x144146a6,0x14000604,0x144006a8,0x4014ea9,0x10000203,0x13c15601,0x184002ac,0x29806ad,
    0x6c15c01,0x2400401,0x1955eb0,0x4016203,0x28808b2,0x32c0604,0x19008b4,0x14416a04,0x14400604,0x32d6e04,
    0x19008b8,0x1500601,0x2e008ba,0x2d80203,0x1cd76bc,0x28972bd,0x3816cbe,0x1c408bf,0x138008c0,0x4418204,
    0x2d008c2,0x31d66c3,0x31808c4,0x31154c5,0x30c08c6,0x30518c7,0xd08c8,
};
constexpr unsigned mid[]={
    0x2c00403,0x80a02,0x2980801,0x3200e04,0x80608,0x14c00404,0x1580040a,0x1b81604,0x1440080c,0x440120d,
    0x31c0c0e,0x13400602,0x1580410,0x11002202,0x2ec2402,0x2a00602,0x2880414,0xfc02615,0x19002c03,0x2ec0602,
    0x13800604,0x12800619,0x13c03404,0x1100301b,0x4003803,0x3142e1d,0x19803c03,0x18c00403,0x2940420,0x29c4202,
    0x1e84402,0x10403e23,0x3100624,0x19c00403,0x6400602,0x5404e02,0x1605003,0x18800629,0x2dc4c2a,0x3005603,
    0x1904a2c,0x2f80803,0x6c0062e,0x11805e03,0x2f40630,0x18800803,0x1686403,0x4400833,0x3200634,0x18c06a04,
    0x13c06236,0x2d80604,0x2dc7003,0x5407204,0x2a06e3a,0x3185a3b,0x4000203,0x19007a03,0x19807c03,0x31c0803,
    0x18000640,0x1d40803,0x18c8403,0x1e48604,0x13808244,0x6c08a03,0x7c00803,0x31c8e03,0xb009004,0x12809204,
    0x18809403,0x19409604,0x6c09804,0x4409a03,0x13c08c4e,0x10409e04,0x2480604,0x1980651,0x318a403,0x380a053,
    0x3147e54,0x47855,0x2240604,0x2d40657,0x2240602,0x284b059,0x1400b403,0x19c0065b,0x10800803,0x234ba04,
    0x298065e,0x1cc065f,0x188c003,0x1dc0604,0x234c404,0x3800802,0x1e40664,0x1880c665,0x440cc03,0x1880667,
    0x10000403,0x3100602,0x18800802,0x158046b,0x2a0d46c,0x1000066d,0x13cdc03,0x188d26f,0x2340602,0x440e203,
    0x1880e403,0x13c0803,0x2340674,0x1880ea03,0x290e676,0x13800677,0xc40203,0x188f203,0x2a0f401,0x440f603,
    0x18c00801,0x1100027d,0x2f8f87e,0x324fe04,0x298f080,0x31ce081,0x288d082,0x1840c283,0x4000684,0x2340604,
    0x3290c03,0x10010e04,0x14400688,0x13800602,0x400068a,0x298068b,0x3151803,0x1d5128d,0x18d0a8e,0x13c00403,
    0x1a000690,0x2e12203,0x2400403,0x19812603,0x2f00694,0xb812a02,0x4000696,0x3112497,0x1e91e98,0x14400803,
    0x15d3403,0x3300203,0x441369c,0x2a00403,0x18c13c02,0x1a013a9f,0x19d32a0,0x2dcb8a1,0x8aca2,0x2c41ea3,
    0xcc0414,0x3c006a5,0x19c4e02,0x1614e03,0x188006a8,0x148006a9,0x2dd4caa,0x1b00802,0x190008ac,0x15800802,
    0x11c15aae,0x18400404,0x144004b0,0x12400204,0xb000602,0xcc04b3,0xb400403,0x7c004b5,0x13816c03,0xfc16e03,
    0x184006b8,0x12000602,0x10417402,0xfc004bb,0x7c178b5,0x16172bd,0x15968be,0x10c17e03,0x11000403,0x12818202,
    0x100004c2,0xfc004c3,0x1500403,0x18018a02,0x188188c6,0x2f404c7,0x194180c8,0x6419202,0x11c19404,0x10c00602,
    0x18c19803,0x114196cd,0x12419c04,0x28164cf,0x2480803,0x28806d1,0x118006d2,0x401a0d3,0x10c00803,0x1141aa03,
    0x2e56602,0x13c1acd7,0x1441a8d8,0x2916a03,0x1481b2da,0x2c162db,0x7c00604,0x11c1ba04,0x2e9bc04,0x2e008df,
    0x40008e0,0x1d9c204,0x2900803,0xb0008e3,0x6c00601,0x10000203,0x2f402e6,0x1801ce01,0x2a1cae8,0x195d201,
    0x3c014ea,0x401d603,0x299c8ec,0x2340803,0x17c008ee,0x1841de04,0x140008f0,0x1580204,0x235e401,0x15006f3,
    0x2e808f4,0x4000601,0xc40604,0x2a1ee03,0x2e1ecf8,0x1cdeaf9,0x1441f404,0x1c408fb,0x299e2fc,0x138008fd,
    0x441fc04,0x2d808ff,0x325db00,0x321c501,0x319b902,0x3155f03,0x3055704,0xd4905,
};
struct State {
    U b=0,w=0;
    int h[5]={};
};
struct Hash{
    size_t operator()(U v)const{
        uint64_t x=uint64_t(v)^(uint64_t(v>>64)*0x9e3779b97f4a7c15ULL);
        x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;
        return x^(x>>31);
    }
};
struct Board {
    int H,M,N,D,S;
    U all=0,base=0,col[5]={},even[5]={},odd[5]={};
    vector<U> whites,blacks;
    State root;
    unordered_set<U,Hash> seen;
    uint64_t edges=0,wins=0,draws=0,claims=0,longs=0,ctrl=0,cap[5]={},pc[5]={};
    string history;
    U bit(int i,int r)const{return one(i*S+r);}
    void drop(State& s,int c,bool black)const{
        (black?s.b:s.w)|=bit(c,s.h[c]++);
    }
    Board(int b,int m):H(2*b+1+m),M(m),N(min(13+m,H)),D(H-N),S(H+1){
        for(int i=0;i<5;i++){
            base|=bit(i,0);
            for(int r=0;r<H;r++){
                U p=bit(i,r);all|=p;col[i]|=p;(r%2?odd[i]:even[i])|=p;
            }
        }
        for(int r=0;r<2*b;r++)drop(root,1,r%2);
        drop(root,1,true);drop(root,2,true);drop(root,2,false);drop(root,2,true);drop(root,3,false);
        for(int x=0;x<=1;x++)for(int v=-1;v<=1;v++)for(int r=0;r<H;r++){
            if(r+3*v<0||r+3*v>=H)continue;
            U z=0;for(int j=0;j<4;j++)z|=bit(x+j,r+j*v);
            if(!(root.b&z))whites.push_back(z);
            if(!(root.w&z))blacks.push_back(z);
        }
    }
    bool four(U p)const{
        for(int t:{1,S-1,S,S+1}){
            U a=p&(p>>t);
            if(a&(a>>(2*t)))return true;
        }
        return false;
    }
    // -1 means no analytic certificate. 0..4 and 5..9 encode Claim and LongThreat.
    int plan(const State&s)const{
        U free=all&~(s.b|s.w),next=free&((s.b|s.w)+base);
        if(next&(s.w<<1)&(s.w<<2)&(s.w<<3))return -1;
        U exc=(s.w|next)&((s.w<<1)|base);
        U holes[160]; int k=0;
        for(U z:whites)if(!(z&s.b)&&(z&exc))holes[k++]=z&free;
        auto protects=[&](U p){for(int i=0;i<k;i++)if(!(p&holes[i]))return false;return true;};
        U cover=0;
        for(int i=0;i<5;i++){
            if(s.h[i]&1){if(protects(even[i]))return i;}
            else cover|=odd[i];
        }
        U targets=0;
        for(U z:blacks){
            U u=z&~s.b;
            if(!(u&(u-1)))targets|=u&free;
        }
        for(int i=0;i<5;i++)if(s.h[i]&1){
            U y=targets&even[i];
            if(y&&protects(cover|even[i]|(col[i]&-(y&-y))))return 5+i;
        }
        return -1;
    }
    int decide(const State&s,int c)const{
        if(c==0 || (c<=2 && s.h[c]<H-1))return c;
        int f[28]={c,N,M};int h[5]={},q[5]={};int K[5]={8,0,7,8,7};
        for(int i=0;i<5;i++){
            int a=i<2?0:clamp(s.h[i]-K[i],0,D);
            h[i]=i==0?min(8,s.h[i]):i==1?s.h[i]-D:s.h[i]-a;
            q[i]=a&1;
            f[3+i]=h[i]; f[8+i]=N-h[i]; f[13+i]=(h[i]+q[i])&1;f[18+i]=q[i];
            if(i==2||i==4)for(int r=0;r<a;r+=2)if(s.b&bit(i,K[i]+r))f[23+i]=1;
        }
        const unsigned* a=M==1?tight:mid;
        int p=(M==1?size(tight):size(mid))+4;
        while(p>=5){
            unsigned u=a[p-5];int j=u>>22,x;
            if(j<28)x=f[j];else{
                int i=(j-28)/16,r=(j-28)%16;
                if(i==1)x=r<M&&bool(s.b&bit(i,H-M+r));
                else x=r<h[i]&&bool(s.b&bit(i,r+((i>=2&&r>=K[i])?D:0)));
            }
            p=(u>>(x<=int((u>>18)&15)?9:0))&511;
        }
        return p;
    }
    int reply(const State&s,const State&v,int i,int a){
        if(a>=0){
            if(v.h[i]<H)return i;
            for(int j=0;j<5;j++)if(v.h[j]<H&&j!=a%5&&(a<5||(v.h[j]&1)))return j;
            return -1;
        }
        int k=i==3?8:7;
        if((i==0&&s.h[0]>=8)||(i>=2&&k<=s.h[i]&&s.h[i]<k+D))return i;
        for(int j=0;j<5;j++)if(v.h[j]<H&&four(v.b|bit(j,v.h[j])))return j;
        for(int j=0;j<5;j++)if(v.h[j]<H){
            State t=v;drop(t,j,true);if(plan(t)>=0)return j;
        }
        ctrl++;return decide(s,i);
    }
    void visit(const State&s){
        U key=s.w|((s.w|s.b)+base);
        if(!seen.insert(key).second)return;
        int a=plan(s); if(a>=0)(a<5?claims:longs)++;
        for(int i=0;i<5;i++)if(s.h[i]<H){
            edges++;history+=char(48+i);
            State t=s;drop(t,i,false);
            if(t.h[i]==H)cap[i]++;
            if(four(t.w))throw string("White wins");
            if((t.w|t.b)==all){draws++;history.pop_back();continue;}
            int j=reply(s,t,i,a);
            if(j<0||j>=5||t.h[j]>=H)throw string("illegal Black reply");
            if(history.size()==1)pc[i]=j;
            history+=char(48+j);drop(t,j,true);
            if(four(t.b))wins++;
            else visit(t);
            history.resize(history.size()-2);
        }
    }
};
int main(int argc,char**argv){
    int lo=argc>1?atoi(argv[1]):5,hi=argc>2?atoi(argv[2]):10,which=argc>3?atoi(argv[3]):0;
    if(lo<5||hi>10||lo>hi||(which!=0&&which!=1&&which!=3))return 2;
    int failures=0;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:failures)
    for(int id=0;id<2*(hi-lo+1);id++){
        int b=lo+id/2,m=1+2*(id%2);
        if(which&&m!=which)continue;
        Board v(b,m);
        try{
            v.visit(v.root);
            #pragma omp critical
            {
             cout<<"PASS b="<<b<<" H="<<v.H<<" M="<<m<<" positions="<<v.seen.size()
                 <<" white_edges="<<v.edges<<" B_win_edges="<<v.wins<<" draws="<<v.draws
                 <<" claim="<<v.claims<<" long="<<v.longs<<" controller="<<v.ctrl<<" caps=";
             for(auto n:v.cap)cout<<n<<",";
             cout<<" root=";for(auto n:v.pc)cout<<n;cout<<endl;
            }
        }catch(const string&e){
            failures++;
            #pragma omp critical
            {cerr<<"FAIL b="<<b<<" M="<<m<<" "<<e<<" "<<v.history<<endl;}
        }
    }
    return failures!=0;
}
