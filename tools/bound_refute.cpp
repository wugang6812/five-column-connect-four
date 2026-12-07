// A failed bounded search supplies only White's choices. The independent
// verifier expands every admissible Black reply, including tactically bad ones.
#define BOUNDED_LIBRARY
#include "constrained_zone.cpp"
#include <map>

template<int K,bool Z> struct Negative : BoundedGame<K,Z> {
    using G=BoundedGame<K,Z>;using E=typename G::E;using B=typename G::B;
    std::map<std::pair<Bits,int>,int> policy;
    Negative(int d):G(false,K>=10?24:20,10000000000ULL){this->stopRank=1+2*d;}
    void visit(Position p,int k){
        auto key=std::make_pair(E::packed(p),k);
        if(policy.count(key))return;
        Bits moves=B::legal(p);
        if((B::wins(p.us&E::low)&moves&E::low)!=0)return;
        if(!moves||this->leaf(p))throw std::logic_error("positive leaf");
        if(__builtin_popcountll(p.mask)>=this->stopRank)return;
        for(int w:{1,2,3,0,4}){
            Bits wm=moves&B::col(w);
            if(!wm||this->event(p,w,k))continue;
            policy[key]=w;
            auto a=B::play(p,wm);Bits slots=B::legal(a);
            if(Z&&(wm&E::high)){
                visit(B::drop(a,w),k);return;
            }
            if(!slots||B::wins(a.us&E::low)&slots&E::low)throw std::logic_error("Black terminal");
            bool cover=slots&B::col(w);
            if(Z&&(wm&E::low)&&__builtin_popcountll(p.mask&B::col(w))+5>K)slots&=B::col(w);
            for(int c=0;c<5;++c){
                Bits bm=slots&B::col(c);
                int cost=cover&&c!=w;
                if(bm&&cost<=k)visit(B::play(a,bm),k-cost);
            }
            return;
        }
        throw std::logic_error("failed to refute");
    }
    void write(int op,int k,const char* path){
        auto root=B::drop({},op);
        if(this->holds(root,k))throw std::logic_error("root holds");
        visit(root,k);
        std::ofstream out(path);
        for(auto const& [key,w]:policy)out<<key.first<<" "<<key.second<<" "<<w<<"\n";
        if(!out)throw std::runtime_error("write failed");
        std::cout<<"PASS negative witness K="<<(Z?-K:K)<<" first="<<op<<" switches="<<k
                 <<" rounds="<<(this->stopRank-1)/2<<" recorded="<<policy.size()
                 <<" calls="<<this->nodes<<std::endl;
    }
};
int main(int argc,char**argv){
    if(argc!=6)return 2;
    int cut=std::atoi(argv[1]),op=std::atoi(argv[2]),k=std::atoi(argv[3]),d=std::atoi(argv[4]);
    #define NEG(N,Z) { Negative<N,Z> solver(d);solver.write(op,k,argv[5]);return 0; }
    switch(cut){case -10:NEG(10,true);case 10:NEG(10,false);case 8:NEG(8,false);
                case 6:NEG(6,false);case 4:NEG(4,false);case 2:NEG(2,false);}
    return 2;
}
