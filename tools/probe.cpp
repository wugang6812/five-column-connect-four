#include "solver.hpp"
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <set>
#include <omp.h>
#include <tuple>

using namespace game;
struct Task { std::string label; Position p; bool white; };
std::string outcome(int black) { return black<0?"W":black>0?"B":"D"; }

template<int H> void run(const std::string &mode, int power, std::uint64_t budget,
                          const std::vector<std::string> &args) {
    using B=Board<H>;
    std::vector<Task> tasks;
    if(mode=="A") {
        std::set<std::string> wanted;
        if(!args.empty()) {
            std::ifstream in(args.at(0));
            std::string prev,label,value;
            int height; unsigned long long visited;
            while(in>>prev>>height>>label>>value>>visited)
                if(value=="?") wanted.insert(label);
        }
        for(int a=0;a<=H/2;++a) for(int b=0;b<=H/2;++b)
        for(int c=0;c<=H/2;++c) for(int d=0;d<=H/2;++d) {
            if(std::tie(a,b,c,d)>std::tie(d,c,b,a)) continue;
            std::string label=std::to_string(a)+","+std::to_string(b)+","+
                              std::to_string(c)+","+std::to_string(d);
            if(!args.empty() && !wanted.count(label)) continue;
            tasks.push_back({label,B::cap(a,b,c,d),false});
        }
        // Small endgames warm the tables and get a result even on limited runs.
        std::stable_sort(tasks.begin(),tasks.end(),[](const auto &a,const auto &b){
            return __builtin_popcountll(a.p.mask)>__builtin_popcountll(b.p.mask);
        });
    } else {
        std::vector<std::string> prefixes=args;
        if(prefixes.empty()) prefixes={"0","1","220","221","222",
                          "210","211","212","213","214",
                          "22210","22211","22212","22213","22214"};
        for(auto &s:prefixes) tasks.push_back({s,B::prefix(s),bool(s.size()%2)});
    }
    #pragma omp parallel
    {
        Solver<H> solver(power);
        #pragma omp for schedule(dynamic,1)
        for(size_t i=0;i<tasks.size();++i) {
            const auto &t=tasks[i];
            solver.nodes=0; solver.limit=budget;
            std::string v="?";
            try { v=outcome((t.white?-1:1)*solver.value(t.p)); }
            catch(const Limit &) {}
            #pragma omp critical(output)
            {
                std::cout<<mode<<" "<<H<<" "<<t.label<<" "<<v<<" "<<solver.nodes<<"\n";
                std::cout.flush();
            }
        }
    }
}
int main(int argc,char **argv) {
    if(argc<4) { std::cerr<<"probe A|B height output [node_limit [tt_log2 [prefix ...]]]\n"; return 2; }
    if(!std::freopen(argv[3],"w",stdout)) return 2;
    int h=std::atoi(argv[2]), power=argc>5?std::atoi(argv[5]):19;
    auto budget=argc>4?std::strtoull(argv[4],nullptr,10):0;
    std::vector<std::string> args(argv+std::min(argc,6),argv+argc);
    switch(h) {
    #define HEIGHT(N) case N: run<N>(argv[1],power,budget,args); break
        HEIGHT(2); HEIGHT(4); HEIGHT(6); HEIGHT(8); HEIGHT(10); HEIGHT(12);
    #undef HEIGHT
        default:return 2;
    }
}
