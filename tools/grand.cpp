// Synthesize and export a closed strategy. Zone mode has physical encoding
// K+2; the two cells above K encode low->odd->dead, with their colors erased.
#include "solver.hpp"
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <unordered_set>
#include <omp.h>
using namespace game;
template<int K,bool Zone> struct Engine {
    static constexpr int H=K+(Zone?2:0);
    using B=Board<H>;
    static constexpr Bits low=B::bottom*((Bits(1)<<K)-1);
    static constexpr Bits high=B::bottom<<K;
    std::vector<Entry> tt;
    std::unordered_set<Bits> visited;
    std::uint64_t nodes=0, edges=0,leafEdges=0;
    explicit Engine(int power):tt(size_t(1)<<power) {}
    static bool leaf(Position p) {
        Bits white=p.us&low,mask=p.mask&low,black=mask^white,legal=B::legal(p)&low;
        Bits witnesses=legal&B::oddRows;
        if(!witnesses || (white<<1 & white<<2 & white<<3 & legal)) return false;
        Bits exc=(white|legal)&(B::bottom|white<<1);
        Bits possible=low^black;
        Bits threats[3];
        int j=0;
        for(int s:{B::stride-1,B::stride,B::stride+1})
            threats[j++]=B::lines(possible,s)&(exc|exc>>s|exc>>(2*s)|exc>>(3*s));
        if(!(threats[0]|threats[1]|threats[2])) return true;
        for(int c=0;c<5;++c) {
            if(!(witnesses&B::col(c))) continue;
            Bits hold=B::col(c)&low&~mask&~B::oddRows;
            bool good=true; j=0;
            for(int s:{B::stride-1,B::stride,B::stride+1})
                if(threats[j++] & ~(hold|hold>>s|hold>>(2*s)|hold>>(3*s))) {good=false;break;}
            if(good) return true;
        }
        return false;
    }
    static Bits packed(Position p) {
        // Each digit stores an exact white word and its length or high label.
        Bits key=0;
        for(int c=4;c>=0;--c) {
            int n=__builtin_popcountll(p.mask&B::col(c));
            Bits white=(p.us>>(c*B::stride))&((Bits(1)<<K)-1);
            Bits sign=n<=K ? Bits(1)<<n : Bits(n-K+1)<<K;
            key=(key<<(K+(Zone?2:1)))| (sign+white);
        }
        return key;
    }
    static size_t hash(Wide k) {
        Bits x=Bits(k)^((k>>64)*0xc2b2ae3d27d4eb4fULL);
        x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
        return x^(x>>27);
    }
    bool hold(Position p) {
        ++nodes;
        if(B::wins(p.us&low)&B::legal(p)&low) return false;
        Wide key=B::key({p.us&low,p.mask});
        auto &entry=tt[hash(key)&(tt.size()-1)];
        if(entry.values && entry.key==Bits(key) && entry.high==unsigned(key>>64))
            return entry.values==2;
        bool ok=true;
        if(!leaf(p))
            for(int w:{1,2,3,0,4}) if(event(p,w,nullptr)<0) {ok=false;break;}
        entry={Bits(key),std::uint8_t(key>>64),std::uint8_t(ok?2:1)};
        return ok;
    }
    // 0..4 = selected black move, 5 = dead/full/no-response event,
    // 6 = fixed K->dead event, 7 = immediate black win (recover on board).
    int event(Position p,int w,Position *out) {
        Bits wm=B::legal(p)&B::col(w);
        if(!wm) return 5;
        if(wm & B::wins(p.us&low)&low) return -1;
        Position a=B::play(p,wm);
        Bits legal=B::legal(a);
        if(Zone && (wm&high)) {
            Position child=B::play(a,legal&B::col(w));
            if(out) *out=child;
            return hold(child)?6:-1;
        }
        if(!legal) return 5;
        if(B::wins(a.us&low)&legal&low) return 7;
        Bits opts=legal;
        if constexpr (Zone) {
            if((wm&low) && !(wm&(B::bottom*((Bits(1)<<(K-4))-1))))
                opts &= B::col(w);
        }
        Bits threats=B::wins((a.mask^a.us)&low)&low,force=threats&legal;
        if(force&(force-1))return -1;
        opts &= ~(threats>>1);
        if(force) opts &= force;
        int candidates[5],n=0;
        for(int j:{w,2,1,3,0,4}) {
            Bits bm=opts&B::col(j);
            if(!bm)continue;
            opts ^= bm;
            auto child=B::play(a,bm);
            if(leaf(child)) { if(out)*out=child;return j; }
            candidates[n++]=j;
        }
        for(int i=0;i<n;++i) {
            int j=candidates[i];
            Position child=B::drop(a,j);
            if(hold(child)) {if(out)*out=child;return j;}
        }
        return -1;
    }
    void exportNode(Position p,std::ostream &file) {
        if(leaf(p)) {++leafEdges;return;}
        Bits key=packed(p);
        if(!visited.insert(key).second) return;
        int rep=0;
        std::array<Position,5> child{};
        std::array<bool,5> next{};
        for(int w=0;w<5;++w) {
            int e=event(p,w,&child[w]);
            if(e<0)throw std::runtime_error("inconsistent child");
            rep|=e<<(3*w);
            next[w]=e<=4 || e==6;
            edges+=bool(B::legal(p)&B::col(w));
        }
        file<<key<<" "<<rep<<"\n";
        for(int w=0;w<5;++w)if(next[w])exportNode(child[w],file);
    }
    void partition(Position p,int w,const std::string &stem) {
        std::string prefix=stem+"."+std::to_string(w);
        std::ofstream diary(prefix+".log");
        Position child{};
        int e=event(p,w,&child);
        diary<<"root_action "<<e<<" search_nodes "<<nodes<<std::endl;
        if(e<0) return;
        std::ofstream file(prefix+".rows");
        if(e<=4 || e==6) exportNode(child,file);
        file.close();
        diary<<"PASS rows "<<visited.size()<<" legal_edges "<<edges<<" claim_edges "<<leafEdges
             <<" search_nodes "<<nodes<<std::endl;
    }
};
template<int K,bool Zone> void run(int opening,const std::string &stem,int power) {
    auto root=Engine<K,Zone>::B::drop({},opening);
    #pragma omp parallel for schedule(dynamic,1)
    for(int w=0;w<5;++w) Engine<K,Zone>(power).partition(root,w,stem);
}
#ifndef GRAND_LIBRARY
int main(int argc,char **argv) {
    if(argc!=5)return 2;
    int k=std::atoi(argv[1]),opening=std::atoi(argv[2]),power=std::atoi(argv[4]);
    if(k==-10)run<10,true>(opening,argv[3],power);
    else switch(k) {
    case 2:run<2,false>(opening,argv[3],power);break;
    case 4:run<4,false>(opening,argv[3],power);break;
    case 6:run<6,false>(opening,argv[3],power);break;
    case 8:run<8,false>(opening,argv[3],power);break;
    case 10:run<10,false>(opening,argv[3],power);break;
    default:return 2;
    }
}
#endif
