// Two monotone decision problems on the same real/zone game: a global
// active-switch budget, or an upper bound on the number of effective rounds.
#define GRAND_LIBRARY
#include "grand.cpp"
#include "long_leaf.hpp"
#include <unordered_map>

struct ProofRange {
    Bits low=0;
    std::uint8_t high=0;
    std::int8_t fail=-1,success=100;
};
template<int K,bool Z> struct BoundedGame {
    using E=Engine<K,Z>;using B=typename E::B;
    std::vector<ProofRange> table;
    bool byRounds;
    int stopRank=100;
    bool claimOnly=false;
    std::uint64_t nodes=0,limit;
    BoundedGame(bool rounds,int power,std::uint64_t maximum):
        table(size_t(1)<<power),byRounds(rounds),limit(maximum){}
    bool leaf(Position p) const {
        return claimOnly?E::leaf(p):claimOrLongThreat<B>(p.us&E::low,p.mask,E::low,B::legal(p)&E::low);
    }
    bool event(Position p,int w,int k,int *action=nullptr,Position *childOut=nullptr) {
        auto accept=[&](int c,Position child=Position{}) {
            if(action)*action=c;
            if(childOut)*childOut=child;
            return true;
        };
        Bits wm=B::legal(p)&B::col(w);
        if(!wm)return accept(5);
        auto a=B::play(p,wm);Bits slots=B::legal(a);
        if(!slots)return accept(5);
        int next=k-int(byRounds);
        if(Z && (wm&E::high)){
            auto cap=B::play(a,slots&B::col(w));
            return holds(cap,next)&&accept(6,cap);
        }
        if(B::wins(a.us&E::low)&slots&E::low)return accept(7);
        Bits opts=slots;
        if(Z&&(wm&E::low)&&__builtin_popcountll(p.mask&B::col(w))+5>K)opts&=B::col(w);
        bool canCover=slots&B::col(w);
        if(!byRounds && k==0 && canCover)opts&=B::col(w);
        Bits threats=B::wins((a.mask^a.us)&E::low)&E::low,force=threats&slots;
        if(force&(force-1))return false;
        if(force)opts&=force;
        opts&=~(threats>>1);
        int n=0,remaining[5],columns[5];Position children[5];
        for(int c:{w,2,1,3,0,4}){
            Bits bm=opts&B::col(c);if(!bm)continue;
            opts^=bm;
            auto child=B::play(a,bm);
            if(leaf(child))return accept(c,child);
            children[n]=child;
            columns[n]=c;
            remaining[n++]=next-int(!byRounds&&canCover&&c!=w);
        }
        for(int i=0;i<n;++i)if(holds(children[i],remaining[i]))return accept(columns[i],children[i]);
        return false;
    }
    bool holds(Position p,int k) {
        if(++nodes>limit)throw Limit{};
        Bits moves=B::legal(p);
        if(B::wins(p.us&E::low)&E::low&moves)return false;
        if(!moves)return true;
        Wide key=B::key({p.us&E::low,p.mask});
        auto &slot=table[E::hash(key)&(table.size()-1)];
        if(slot.low==Bits(key)&&slot.high==unsigned(key>>64)){
            if(k<=slot.fail)return false;
            if(k>=slot.success)return true;
        }
        bool ok=leaf(p);
        if(!ok && (!byRounds || k>0) && __builtin_popcountll(p.mask)<stopRank){
            ok=true;
            for(int w:{1,2,3,0,4})if(!event(p,w,k)){ok=false;break;}
        }
        if(slot.low!=Bits(key)||slot.high!=unsigned(key>>64))
            slot={Bits(key),std::uint8_t(key>>64),-1,100};
        if(ok)slot.success=std::min<int>(slot.success,k);
        else slot.fail=std::max<int>(slot.fail,k);
        return ok;
    }
    void range(int op,int lo,int hi){
        auto root=B::drop({},op);
        for(int k=lo;k<=hi;++k){
            nodes=0;
            char const* value="?";bool ok=false;
            try{ok=holds(root,k);value=ok?"HOLD":"FAIL";}catch(const Limit&){}
            std::cout<<(Z?-K:K)<<" "<<op<<" "<<(byRounds?"rounds":"switches")<<" "
                     <<k<<" "<<value<<" "<<nodes<<std::endl;
            if(ok)break;
        }
    }
    struct Record { int budget,actions; };
    std::unordered_map<Bits,Record> witness;
    void collect(Position p,int budget,bool root=false) {
        if(!root&&leaf(p))return;
        Bits key=E::packed(p);
        auto it=witness.find(key);
        if(it!=witness.end()&&it->second.budget<=budget)return;
        int actions=0,codes[5];Position children[5];
        for(int w=0;w<5;++w){
            if(!event(p,w,budget,&codes[w],&children[w]))throw std::runtime_error("witness edge");
            actions|=codes[w]<<(3*w);
        }
        witness[key]={budget,actions};
        for(int w=0;w<5;++w){
            int c=codes[w];if(c==5||c==7)continue;
            bool cover= B::legal(B::drop(p,w))&B::col(w);
            int cost=byRounds?1:int(c<5&&c!=w&&cover);
            if(!leaf(children[w]) && cost>budget)throw std::runtime_error("negative budget");
            collect(children[w],budget-cost);
        }
    }
    void emit(Position p,std::ofstream &out,std::unordered_set<Bits> &seen,bool root=false){
        if(!root&&leaf(p))return;
        Bits key=E::packed(p);
        if(!seen.insert(key).second)return;
        auto rec=witness.at(key);
        out<<key<<" "<<rec.actions<<"\n";
        for(int w=0;w<5;++w){
            int c=(rec.actions>>(3*w))&7;
            if(c<5||c==6)emit(B::drop(B::drop(p,w),c==6?w:c),out,seen);
        }
    }
    void write(int op,int budget,const char* filename){
        auto p=B::drop({},op);
        if(!holds(p,budget))throw std::runtime_error("cannot hold root");
        // The operational certificate keeps a literal root row even if the
        // root is already a proved analytic exit. Its bound is then zero.
        collect(p,budget,true);
        std::ofstream out(filename);
        if(!out)throw std::runtime_error("cannot write certificate");
        std::unordered_set<Bits> seen;
        emit(p,out,seen,true);
        std::cout<<"PASS witness K="<<(Z?-K:K)<<" first="<<op<<" "<<(byRounds?"rounds":"switches")
                 <<"="<<budget<<" reached="<<seen.size()<<" considered="<<witness.size()
                 <<" search_calls="<<nodes<<std::endl;
    }
};

#ifndef BOUNDED_LIBRARY
int main(int argc,char**argv){
    if(argc<8||argc>11)return 2;
    int k=std::atoi(argv[1]),op=std::atoi(argv[2]),lo=std::atoi(argv[4]),hi=std::atoi(argv[5]);
    std::string mode=argv[3];
    bool claimOnly=mode=="claim-rounds"||mode=="claim-switches";
    bool rounds=mode=="rounds"||mode=="claim-rounds";
    if(!rounds&&mode!="switches"&&mode!="claim-switches")return 2;
    int power=std::atoi(argv[6]);auto lim=std::strtoull(argv[7],nullptr,10);
    const char* output=argc==9?argv[8]:nullptr;
    int rankCap=100;
    if(argc>=10){
        if(rounds || std::string(argv[8])!="--horizon")return 2;
        int d=std::atoi(argv[9]);if(d<0||d>40)return 2;
        rankCap=1+2*d;
        if(argc==11)output=argv[10];
        std::cout<<"joint_horizon "<<d<<std::endl;
    }
    #define CASE(N,ISZONE) {BoundedGame<N,ISZONE> g(rounds,power,lim);g.stopRank=rankCap;g.claimOnly=claimOnly;if(output)g.write(op,lo,output);else g.range(op,lo,hi);return 0;}
    switch(k){case 2:CASE(2,false);case 4:CASE(4,false);case 6:CASE(6,false);
              case 8:CASE(8,false);case 10:CASE(10,false);case -10:CASE(10,true);}
    return 2;
}
#endif
