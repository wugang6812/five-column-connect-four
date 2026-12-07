// Fixed-colour low region. Caller supplies all available cells inside it.
#pragma once
template<class T> bool claimOrLongThreat(Bits white,Bits occupied,Bits region,Bits legal) {
    Bits black=(occupied&region)^white;
    if(white<<1 & white<<2 & white<<3 & legal)return false;
    Bits exceptional=(white|legal)&(T::bottom|(white<<1)),danger[3];
    int j=0;
    for(int s:{T::stride-1,T::stride,T::stride+1})
        danger[j++]=T::lines(region^black,s)&(exceptional|exceptional>>s|exceptional>>(2*s)|exceptional>>(3*s));
    if(!(danger[0]|danger[1]|danger[2]))return true;
    Bits open=region&~occupied;
    Bits evenHeight=0;
    for(int c=0;c<5;++c)if(!(T::col(c)&(legal&T::oddRows)))evenHeight |= T::col(c);
    Bits wins=T::template triples<T::stride-1>(black)|T::template triples<T::stride>(black)|
              T::template triples<T::stride+1>(black);
    for(int c=0;c<5;++c){
        if(!(T::col(c)&legal&T::oddRows))continue;
        Bits guard=T::col(c)&~T::oddRows;
        Bits target=T::col(c)&wins&open&~T::oddRows;
        if(target){
            Bits lowest=target&-target;
            guard|=(T::col(c)&-lowest)|(evenHeight&T::oddRows);
        }
        guard &= open;
        bool ok=true;j=0;
        for(int s:{T::stride-1,T::stride,T::stride+1})
            ok &= !(danger[j++]&~(guard|guard>>s|guard>>(2*s)|guard>>(3*s)));
        if(ok)return true;
    }
    return false;
}
