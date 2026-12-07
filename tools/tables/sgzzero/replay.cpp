// Exact two-ply breadth-first traversal. Every visited board lives at one ply only.
// g++ -std=c++20 -O3 -fopenmp -static replay.cpp -o replay.exe
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <omp.h>
using std::array;
using Word = uint32_t;
using Key = __uint128_t;
using Five = array<Word,5>;
using Heights = array<int,5>;
constexpr Word bit(int r) { return Word(1) << r; }
constexpr Word below(int h) { return bit(h)-1; }
constexpr array<int,5> preference = {3,2,4,1,0};

struct Node { unsigned char f, limit; unsigned short yes, no; };
constexpr Node program[] = {
    {67,0,4,5},
    {99,0,5,6},
    {28,0,2,5},
    {62,0,5,8},
    {9,12,5,2},
    {28,0,2,10},
    {76,0,9,11},
    {10,11,12,5},
    {64,0,2,5},
    {67,0,14,2},
    {55,0,2,15},
    {7,13,5,16},
    {15,0,17,5},
    {99,0,18,5},
    {11,6,13,19},
    {9,6,5,2},
    {64,0,5,21},
    {65,0,2,5},
    {10,10,2,23},
    {30,0,2,24},
    {103,0,22,25},
    {81,0,20,26},
    {10,8,7,27},
    {68,0,28,5},
    {7,13,5,1},
    {98,0,5,30},
    {0,1,29,31},
    {10,12,2,5},
    {99,0,33,5},
    {5,10,34,5},
    {5,4,5,2},
    {56,0,35,36},
    {95,0,5,37},
    {9,9,36,2},
    {9,8,5,39},
    {64,0,38,40},
    {11,6,5,41},
    {106,0,4,1},
    {96,0,43,5},
    {105,0,44,2},
    {80,0,42,45},
    {77,0,5,46},
    {0,2,32,47},
    {84,0,4,5},
    {82,0,5,49},
    {99,0,50,4},
    {9,8,4,1},
    {1,15,52,1},
    {81,0,5,4},
    {80,0,53,54},
    {0,2,5,55},
    {11,9,51,56},
    {16,0,5,4},
    {94,0,4,5},
    {81,0,4,59},
    {26,0,5,1},
    {96,0,61,5},
    {9,14,60,62},
    {80,0,4,63},
    {0,2,58,64},
    {11,10,57,65},
    {4,4,1,4},
    {71,0,67,2},
    {10,16,5,68},
    {6,1,5,69},
    {6,7,4,1},
    {4,8,1,71},
    {11,11,72,4},
    {11,9,2,73},
    {9,6,2,74},
    {6,3,70,75},
    {0,2,5,76},
    {55,0,4,5},
    {78,0,4,78},
    {76,0,79,5},
    {7,15,80,4},
    {95,0,81,5},
    {98,0,82,4},
    {11,11,5,4},
    {54,0,84,4},
    {2,3,83,85},
    {26,0,86,4},
    {11,13,87,5},
    {10,15,88,4},
    {97,0,89,5},
    {6,9,90,4},
    {15,0,91,5},
    {7,13,5,4},
    {6,7,4,5},
    {76,0,94,5},
    {10,13,5,95},
    {11,9,93,96},
    {26,0,97,4},
    {6,3,5,4},
    {3,16,99,4},
    {7,15,98,100},
    {10,11,5,101},
    {98,0,5,4},
    {2,3,103,5},
    {5,3,4,104},
    {71,0,5,105},
    {3,16,106,5},
    {72,0,102,107},
    {16,0,108,5},
    {9,3,109,5},
    {7,13,5,2},
    {78,0,5,111},
    {62,0,112,2},
    {64,0,2,113},
    {9,9,110,114},
    {26,0,5,4},
    {79,0,116,5},
    {4,12,117,5},
    {11,10,5,118},
    {11,8,4,5},
    {8,4,119,120},
    {6,6,5,121},
    {5,7,5,4},
    {9,12,123,4},
    {6,5,124,5},
    {81,0,5,125},
    {10,8,5,126},
    {9,10,122,127},
    {14,0,115,128},
    {13,0,92,129},
    {10,11,5,4},
    {6,2,5,131},
    {11,12,5,132},
    {7,17,133,58},
    {9,9,5,2},
    {77,0,5,135},
    {64,0,5,136},
    {10,12,134,137},
    {0,2,130,138},
    {5,1,77,139},
    {10,2,66,140},
    {11,7,48,141},
    {11,6,5,2},
    {68,0,5,143},
    {99,0,5,144},
    {63,0,2,5},
    {2,1,2,146},
    {10,12,147,5},
    {11,4,2,5},
    {65,0,149,5},
    {5,7,150,2},
    {30,0,2,151},
    {10,8,5,152},
    {5,6,148,153},
    {9,8,5,154},
    {15,0,145,155},
    {83,0,5,2},
    {96,0,2,5},
    {14,0,158,5},
    {64,0,159,2},
    {80,0,157,160},
    {54,0,3,2},
    {70,0,162,5},
    {7,13,163,5},
    {80,0,3,164},
    {64,0,2,3},
    {95,0,166,3},
    {4,6,2,167},
    {67,0,168,2},
    {3,15,169,2},
    {7,13,162,170},
    {79,0,171,5},
    {30,0,1,3},
    {71,0,5,173},
    {6,9,174,5},
    {73,0,175,1},
    {7,13,3,2},
    {78,0,3,177},
    {63,0,2,178},
    {64,0,2,179},
    {9,9,3,180},
    {9,6,176,181},
    {13,0,172,182},
    {10,11,165,183},
    {10,3,161,184},
    {5,8,3,2},
    {5,6,3,2},
    {5,8,187,3},
    {7,13,188,3},
    {9,6,186,189},
    {78,0,5,3},
    {80,0,190,191},
    {15,0,185,192},
    {11,7,156,193},
    {10,7,3,5},
    {10,3,2,195},
    {81,0,5,196},
    {96,0,5,197},
    {82,0,5,198},
    {71,0,5,3},
    {2,3,200,5},
    {55,0,5,201},
    {73,0,202,3},
    {15,0,5,203},
    {5,4,5,204},
    {9,12,5,3},
    {4,16,3,5},
    {9,2,207,5},
    {13,0,208,3},
    {96,0,206,209},
    {2,1,3,5},
    {7,15,5,3},
    {76,0,3,212},
    {10,12,211,213},
    {11,13,210,214},
    {11,15,215,5},
    {72,0,216,5},
    {72,0,3,5},
    {63,0,1,5},
    {6,5,219,3},
    {11,13,220,1},
    {9,10,218,221},
    {6,3,5,222},
    {80,0,223,5},
    {5,5,217,224},
    {77,0,205,225},
    {10,8,199,226},
    {55,0,3,5},
    {14,0,2,3},
    {9,7,228,229},
    {9,6,5,230},
    {5,9,5,2},
    {6,4,3,232},
    {15,0,233,5},
    {11,12,231,234},
    {10,14,5,3},
    {11,14,5,236},
    {83,0,3,1},
    {67,0,238,5},
    {95,0,1,3},
    {10,15,3,240},
    {26,0,241,1},
    {10,13,1,242},
    {1,15,239,243},
    {9,10,244,1},
    {11,10,5,245},
    {95,0,3,5},
    {5,10,247,5},
    {11,12,246,248},
    {9,6,237,249},
    {13,0,235,250},
    {16,0,227,251},
    {11,8,194,252},
    {0,3,142,253},
};

// Empty slots are zero. A nonempty column code always has its height marker.
// Exact 128-bit comparisons resolve hash collisions. Only two plies are retained.
class Positions {
    std::vector<Key> slots;
    size_t count = 0;

    static uint64_t hash(Key k) {
        uint64_t x = uint64_t(k) ^ (uint64_t(k >> 64) * 0x9e3779b97f4a7c15ULL);
        x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27; x *= 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }
    void insertRaw(Key k) {
        size_t mask = slots.size()-1, pos = hash(k) & mask;
        while (slots[pos] && slots[pos] != k) pos = (pos+1) & mask;
        if (!slots[pos]) { slots[pos]=k; ++count; }
    }
public:
    Positions() : slots(16) {}
    void add(Key k) {
        if (4*count >= 3*slots.size()) {
            std::vector<Key> old(2*slots.size());
            slots.swap(old); count=0;
            for (Key v : old) if (v) insertRaw(v);
        }
        insertRaw(k);
    }
    size_t size() const { return count; }
    const auto& entries() const { return slots; }
    void clear() { std::fill(slots.begin(),slots.end(),0); count=0; }
};

struct State { Five black{}, white{}; Heights h{}; };
struct Witness { int t=-1; bool longThreat=false; };
struct Counts {
    uint64_t positions=0, edges=0, wins=0, draws=0, controls=0, peak=0;
    uint64_t highTail=0,boundary=0,oddCover=0,deadCover=0,toOdd=0,toDead=0;
    array<uint64_t,5> caps{};
    array<int,5> opening{};
};

class Game {
    int b,M,H,Z,n,gap,prefix,shift[5]{},width[5]{};
    Word full,even,wallBlack;
    static constexpr int seam[5]={6,0,7,8,7};

    Key encode(const State &s) const {
        Key k=0;
        for(int i=0;i<5;i++){
            Word code = s.black[i] | bit(s.h[i]);
            if(i==1) code >>= prefix;
            k |= Key(code) << shift[i];
        }
        return k;
    }
    State decode(Key key) const {
        State s;
        for(int i=0;i<5;i++){
            Word code=Word(key>>shift[i]) & below(width[i]);
            int h=std::bit_width(code)-1;
            s.black[i]=code^bit(h);
            if(i==1){s.black[i]=(s.black[i]<<prefix)|wallBlack; h+=prefix;}
            s.h[i]=h; s.white[i]=below(h)^s.black[i];
        }
        return s;
    }
    static void put(State& s,int i,bool black) {
        (black?s.black:s.white)[i] |= bit(s.h[i]++);
    }
    static bool four(const Five& stones) {
        for(Word p:stones){Word a=p&(p>>1);if(a&(a>>2))return true;}
        for(int i=0;i<2;i++){
            Word a=stones[i],b=stones[i+1],c=stones[i+2],d=stones[i+3];
            if((a&b&c&d) || (a&(b>>1)&(c>>2)&(d>>3)) ||
               (a&(b<<1)&(c<<2)&(d<<3)))return true;
        }
        return false;
    }
    void checkDiscipline(const State& s) const {
        for(int i=0;i<5;i++){
            Word w=s.white[i];
            if(w&((w<<1)|1)&~below(Z-3))throw std::logic_error("DiscE at a White turn");
            int h=s.h[i];
            if(h<H && h+4>Z && (!h || (w&bit(h-1))))throw std::logic_error("TCol at a White turn");
        }
    }
    static Word align(Word p,int d) { return d<0?p<<(-d):p>>d; }

    // Enumerate the three-of-four patterns simultaneously at all starting rows.
    Five threats(const Five& p,bool vertical) const {
        Five t{};
        if(vertical)for(int i=0;i<5;i++)t[i]=(p[i]<<1)&(p[i]<<2)&(p[i]<<3);
        for(int x=0;x<2;x++)for(int v=-1;v<=1;v++){
            Word a=p[x],b=align(p[x+1],v),c=align(p[x+2],2*v),d=align(p[x+3],3*v);
            t[x]|=b&c&d; t[x+1]|=align(a&c&d,-v);
            t[x+2]|=align(a&b&d,-2*v); t[x+3]|=align(a&b&c,-3*v);
        }
        return t;
    }
    Witness plan(const State& s) const {
        Five ex{},space{};
        for(int i=0;i<5;i++){
            Word w=s.white[i], top=bit(s.h[i])&full;
            if(top&(w<<1)&(w<<2)&(w<<3))return {};
            ex[i]=(w|top)&(1|(w<<1)); space[i]=full^below(s.h[i]);
        }
        struct Line { int x,v; Word origins; };
        Line danger[6];int num=0;
        for(int x=0;x<2;x++)for(int v=-1;v<=1;v++){
            Word starts=full & align(full,3*v);
            Word marked=0,occupied=0;
            for(int j=0;j<4;j++){marked|=align(ex[x+j],j*v);occupied|=align(s.black[x+j],j*v);}
            Word d=starts & marked & ~occupied;
            if(d)danger[num++]={x,v,d};
        }
        for(int t=0;t<5;t++)if(s.h[t]&1){
            bool ok=true;
            for(int a=0;a<num;a++){
                auto [x,v,d]=danger[a];
                if(t<x || t>x+3 || (d&~align(even&space[t],(t-x)*v))){ok=false;break;}
            }
            if(ok)return {t,false};
        }
        Five target=threats(s.black,false),guard{};
        for(int i=0;i<5;i++)if(!(s.h[i]&1))guard[i]=space[i]&~even;
        for(int t=0;t<5;t++)if(s.h[t]&1){
            Word ts=target[t]&space[t]&even;
            if(!ts)continue;
            guard[t]=space[t]&(even|-(ts&-ts));
            bool ok=true;
            for(int a=0;a<num;a++){
                auto [x,v,d]=danger[a]; Word protectedStarts=0;
                for(int j=0;j<4;j++)protectedStarts|=align(guard[x+j],j*v);
                if(d&~protectedStarts){ok=false;break;}
            }
            if(ok)return {t,true};
            guard[t]=0;
        }
        return {};
    }
    int control(const State& s,int w) const {
        int f[27]{w,n},level[5]{};
        for(int i=0;i<5;i++){
            int h=s.h[i],k=seam[i];
            int a=i<2?0:std::clamp(h-k,0,gap);
            int p=i==0?std::min(h,6):i==1?std::min(h,Z)-gap:std::min(h,Z)-a;
            if(i && h>=Z)p=n+(h&1);
            level[i]=p; f[2+i]=p;f[7+i]=n+2-p;f[12+i]=(p+(a&1))&1;f[17+i]=a&1;
            if(i==2||i==4)f[22+i]=bool((s.black[i]>>k)&below(a)&0x55555555U);
        }
        if(w==0 || (level[w]!=n+1 && (w<=2||(w==3&&level[w]>=7)||(w==4&&level[w]>=11))))return w;
        int pc=int(std::size(program))+5;
        while(pc>=6){
            auto [index,limit,yes,no]=program[pc-6];int value;
            if(index<27)value=f[index];
            else {
                int i=(index-27)/16,r=(index-27)%16;
                if(i==1)value=r>=n-3 && r<n && bool(s.black[i]&bit(r+gap));
                else value=r<(i==0?6:n) && bool(s.black[i]&bit(r+(i>=2&&r>=seam[i]?gap:0)));
            }
            pc=value<=limit?yes:no;
        }
        if(pc<5)return pc;
        if(level[w]!=n+1)return w;
        for(int j:preference)if(j!=w&&(level[j]<(j==0?6:n)||level[j]==n+1))return j;
        return 0;
    }
    int reply(const State& s,State& v,int w,Witness a,const Five& targets,uint64_t& controls) const {
        for(int j=0;j<5;j++)if(v.h[j]<H&&(targets[j]&bit(v.h[j])))return j;
        bool cap=v.h[w]==H;
        if(*std::min_element(s.h.begin(),s.h.end())>Z){
            if(!cap)return w;
            for(int j=0;j<5;j++)if(v.h[j]<H)return j;
        }
        if(a.t>=0){
            if(!cap)return w;
            for(int j=0;j<5;j++)
                if(j!=a.t && v.h[j]<H && (!a.longThreat || (v.h[j]&1)))return j;
            throw std::logic_error("missing analytic cap reply");
        }
        if((w==0&&s.h[0]>=6)||(w>=2&&s.h[w]>=seam[w]&&s.h[w]<seam[w]+gap)||
           (s.h[w]>=Z&&!cap))return w;
        for(int j=0;j<5;j++)if(v.h[j]<H && (j==w||cap||s.h[w]+5<=Z)){
            Word p=bit(v.h[j]);
            put(v,j,true);bool ok=plan(v).t>=0; v.black[j]^=p; --v.h[j];
            if(ok)return j;
        }
        ++controls;return control(s,w);
    }
public:
    Game(int b_,int m_):b(b_),M(m_),H(2*b+1+M),Z(2*b+4),n(std::min(Z,16)),
        gap(Z-n),prefix(2*b+1),full(below(H)),even(full&0x55555555U),
        wallBlack((below(2*b)&~even)|bit(2*b)) {
        int offset=0;
        for(int i=0;i<5;i++){shift[i]=offset;width[i]=(i==1?M:H)+1;offset+=width[i];}
        if(H>30||offset>128)throw std::logic_error("replay key capacity");
    }
    int query(const array<std::string,5>& words,int w) const {
        State s;
        for(int i=0;i<5;i++)if(words[i]!="-")for(char colour:words[i]){
            if(s.h[i]>=H||(colour!='B'&&colour!='W'))throw std::logic_error("bad input word");
            put(s,i,colour=='B');
        }
        if(w<0||w>=5||s.h[w]>=H)throw std::logic_error("bad input move");
        State v=s;put(v,w,false);
        if(*std::min_element(v.h.begin(),v.h.end())==H)return -1;
        uint64_t calls=0;
        return reply(s,v,w,plan(s),threats(s.black,true),calls);
    }
    Counts run() const {
        Counts c;Positions now,next;
        State root{};root.h[1]=prefix;root.black[1]=wallBlack;root.white[1]=below(prefix)^wallBlack;
        put(root,2,true);put(root,2,false);put(root,2,true);put(root,3,false);
        if(four(root.white)||four(root.black))throw std::logic_error("terminal root");
        now.add(encode(root));
        for(int layer=0;now.size();++layer){
            c.positions+=now.size();c.peak=std::max<uint64_t>(c.peak,now.size());
            for(Key k:now.entries())if(k){
                State s=decode(k);checkDiscipline(s);
                if(*std::min_element(s.h.begin(),s.h.end())>Z)++c.highTail;
                Witness a=plan(s);Five targets=threats(s.black,true);
                for(int w=0;w<5;w++)if(s.h[w]<H){
                    ++c.edges;State v=s;put(v,w,false);
                    if((v.white[w]&((v.white[w]<<1)|1))&~below(Z-3))
                        throw std::logic_error("DiscE after White");
                    if(four(v.white))throw std::logic_error("White four at layer "+std::to_string(layer));
                    if(v.h[w]==H)++c.caps[w];
                    if(*std::min_element(v.h.begin(),v.h.end())==H){++c.draws;continue;}
                    int j=reply(s,v,w,a,targets,c.controls);
                    if(j<0||j>4||v.h[j]>=H)throw std::logic_error("illegal Black reply");
                    if(layer==0)c.opening[w]=j;
                    put(v,j,true);
                    if(four(v.black))++c.wins;
                    else {
                        if(j==w && s.h[w]==Z)++c.boundary;
                        if(j==w && s.h[w]>Z)((s.h[w]&1)?c.oddCover:c.deadCover)++;
                        if(v.h[j]==Z+1)++c.toOdd;
                        if(v.h[j]>Z+1 && !(v.h[j]&1))++c.toDead;
                        next.add(encode(v));
                    }
                }
            }
            now.clear();std::swap(now,next);
        }
        return c;
    }
};

int main(int argc,char**argv){
    std::vector<std::pair<int,int>> cases;
    if(argc==2 && std::string(argv[1])=="--probe"){
        int b,m,w;array<std::string,5> words;
        while(std::cin>>b>>m>>w){
            if(b<5||b>10||m<5||m>15||m%2==0||2*b+1+m>30||4*(2*b+m+2)+m+1>128)return 2;
            for(auto &s:words)if(!(std::cin>>s))return 2;
            std::cout<<Game(b,m).query(words,w)<<'\n';
        }
        return 0;
    } else if(argc==3){
        int b=std::atoi(argv[1]),m=std::atoi(argv[2]),h=2*b+1+m;
        if(b<5||b>10||m<5||m>15||m%2==0||h>30||4*(h+1)+m+1>128)return 2;
        cases.emplace_back(b,m);
    } else if(argc==1){
        for(int b=5;b<=8;b++)for(int m:{5,7,9})cases.emplace_back(b,m);
        cases.emplace_back(9,5);
    } else return 2;
    int failures=0;uint64_t total=0,positions=0,draws=0,wins=0;
    std::cout<<"Exact full boards; OpenMP threads="<<omp_get_max_threads()<<" cases="<<cases.size()<<std::endl;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:failures,total,positions,draws,wins)
    for(int i=0;i<int(cases.size());i++){
        auto [b,m]=cases[i];
        try {
            auto c=Game(b,m).run();total+=c.edges;positions+=c.positions;draws+=c.draws;wins+=c.wins;
            std::ostringstream row;
            row<<"PASS b="<<b<<" M="<<m<<" H="<<2*b+1+m<<" positions="<<c.positions
               <<" white_edges="<<c.edges<<" black_wins="<<c.wins<<" draws="<<c.draws
               <<" residual_calls="<<c.controls<<" peak_layer="<<c.peak<<" white_caps=";
            for(auto x:c.caps)row<<x<<',';
            row<<" opening=";for(auto x:c.opening)row<<x;
            row<<" actual_all_high="<<c.highTail<<" boundary_covers="<<c.boundary
               <<" odd_covers="<<c.oddCover<<" dead_covers="<<c.deadCover
               <<" black_low_odd="<<c.toOdd<<" black_odd_dead="<<c.toDead;
            #pragma omp critical
            std::cout<<row.str()<<std::endl;
        } catch(const std::exception& e){
            ++failures;
            #pragma omp critical
            std::cerr<<"FAIL b="<<b<<" M="<<m<<" "<<e.what()<<std::endl;
        }
    }
    std::cout<<"TOTAL cases="<<cases.size()<<" positions="<<positions<<" white_edges="<<total
             <<" black_wins="<<wins<<" draws="<<draws<<" counterexamples="<<failures<<std::endl;
    return failures?1:0;
}
