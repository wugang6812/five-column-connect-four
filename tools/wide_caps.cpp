#define C4W5_WIDE_CAPS
#include "solver.hpp"
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <omp.h>
using namespace game;
template<int H> int run(const std::string &file,const std::string &previous,unsigned long long limit){
    std::vector<std::array<int,4>> roots;
    std::set<std::array<int,4>> done;
    if(!previous.empty()){
        std::ifstream prior(previous);
        char group,value;int height;std::string key;unsigned long long nodes;
        while(prior>>group>>height>>key>>value>>nodes){
            std::array<int,4> tuple;
            if(std::sscanf(key.c_str(),"%d,%d,%d,%d",&tuple[0],&tuple[1],&tuple[2],&tuple[3])!=4)return 2;
            if(value!='?')done.insert(tuple);
        }
    }
    constexpr int m=H/2;
    for(int a=0;a<=m;++a)for(int b=0;b<=m;++b)
        for(int c=0;c<=m;++c)for(int d=0;d<=m;++d)
            if(std::pair(a,b)<=std::pair(d,c) && !done.count({a,b,c,d}))roots.push_back({a,b,c,d});
    std::stable_sort(roots.begin(),roots.end(),[](const auto &x,const auto &y){
        return x[0]+x[1]+x[2]+x[3]>y[0]+y[1]+y[2]+y[3];
    });
    std::ofstream out(file);
    #pragma omp parallel num_threads(16)
    {
        Solver<H> solver(21);solver.limit=limit;
        #pragma omp for schedule(dynamic,1)
        for(size_t i=0;i<roots.size();++i){
            auto [a,b,c,d]=roots[i];auto p=Board<H>::cap(a,b,c,d);solver.nodes=0;
            char v='?';
            try {v="WDB"[solver.value(p)+1];} catch(const Limit&) {}
            #pragma omp critical
            out<<"A "<<H<<" "<<a<<","<<b<<","<<c<<","<<d<<" "<<v<<" "<<solver.nodes<<std::endl;
        }
    }
    return out?0:2;
}
int main(int argc,char **argv){
    if(argc!=3 && argc!=5)return 2;
    std::string prior=argc==5?argv[3]:"";
    auto limit=argc==5?std::strtoull(argv[4],nullptr,10):0;
    switch(std::atoi(argv[1])){
        case 14:return run<14>(argv[2],prior,limit);
        case 16:return run<16>(argv[2],prior,limit);
        case 18:return run<18>(argv[2],prior,limit);
        default:return 2;
    }
}
