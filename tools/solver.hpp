#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

namespace game {
using Wide = __uint128_t;
#ifdef C4W5_WIDE_CAPS
using Bits = Wide;
constexpr int heightLimit=24;
inline int population(Bits v){
    return __builtin_popcountll(std::uint64_t(v))+__builtin_popcountll(std::uint64_t(v>>64));
}
#else
using Bits = std::uint64_t;
constexpr int heightLimit=12;
inline int population(Bits v){return __builtin_popcountll(v);}
#endif
struct Position { Bits us = 0, mask = 0; };
struct Limit {};

// A column has H playable bits followed by one zero separator. At H=12
// only the last separator is beyond bit 63. It is needed in the KEY, not
// in either stone set. The transposition entry explicitly stores bit 64.
template<int H> struct Board {
    static_assert(H >= 2 && H <= heightLimit);
    static constexpr int stride = H + 1;
    static constexpr Bits column = (Bits(1) << H) - 1;
    static constexpr Bits bottom = [] {
        Bits x = 0;
        for (int i = 0; i < 5; ++i) x |= Bits(1) << (i * stride);
        return x;
    }();
    static constexpr Bits area = bottom * column;
    static constexpr Bits oddRows = bottom * ((column / 3) * 2);
    static constexpr Bits col(int c) { return column << (c*stride); }
    static Bits legal(Position p) { return (p.mask + bottom) & area; }
    static Position play(Position p, Bits move) {
        return {p.us ^ p.mask, p.mask | move};
    }
    static Position drop(Position p, int c) {
        Bits m = legal(p) & col(c);
        if (!m) throw std::runtime_error("illegal drop");
        return play(p, m);
    }
    static bool four(Bits x) {
        for (int s : {1, stride-1, stride, stride+1}) {
            Bits pairs = x & (x >> s);
            if (pairs & (pairs >> (2*s))) return true;
        }
        return false;
    }
    template<int S> static Bits triples(Bits x) {
        Bits left = (x << S) & (x << (2*S));
        Bits right = (x >> S) & (x >> (2*S));
        return (left & ((x << (3*S)) | (x >> S))) |
               (right & ((x >> (3*S)) | (x << S)));
    }
    static Bits wins(Bits x) {
        return ((x << 1 & x << 2 & x << 3) |
            triples<stride-1>(x) | triples<stride>(x) | triples<stride+1>(x)) & area;
    }
    static Bits lines(Bits x, int step) {
        Bits pairs=x & (x >> step);
        return pairs & (pairs >> (2*step));
    }
    // At even remaining length, pair off the currently playable singleton
    // in each odd-length remainder with one in a different odd remainder.
    // Tile everything else with vertical pairs. The second mover gets
    // every future odd row apart from these immediately playable singles.
    // A guaranteed four directly below an attacker's potential four in
    // the same columns/direction completes before the attacking four.
    static int pairedDefense(Position p, Bits legalMoves) {
        Bits defend=(p.mask^p.us) | (oddRows & ~p.mask & ~legalMoves);
        Bits attack=area ^ defend;
        bool victory=false;
        for (int s : {1,stride,stride-1,stride+1}) {
            Bits a=lines(attack,s), d=lines(defend,s);
            Bits atOrAbove=(d | ((bottom << H)-d)) & area;
            if (a & ~atOrAbove) return 0;
            victory |= d!=0;
        }
        return victory ? 2 : 1;
    }
    // Under cover and a free reply after a cap, every future attacking
    // exception (floor or same-color support) lies in this fixed set.
    // In an odd-height column q the defender can reserve its empty even
    // rows. Check all three nonvertical directions at once per witness.
    static bool claimedDefense(Position p, Bits legalMoves) {
        Bits nextOrUs = p.us | legalMoves;
        Bits exc = nextOrUs & (bottom | (p.us << 1));
        Bits possible = area ^ (p.mask^p.us);
        Bits danger[3];
        int i=0;
        for(int s : {stride,stride-1,stride+1}) {
            Bits starts=lines(possible,s);
            danger[i++]=starts & (exc | (exc>>s) | (exc>>(2*s)) | (exc>>(3*s)));
        }
        if(!(danger[0]|danger[1]|danger[2])) return true;
        for(int q : {2,1,3,0,4}) {
            if (!(legalMoves & oddRows & col(q))) continue;
            Bits hold=col(q) & ~oddRows & ~p.mask;
            bool good=true;
            i=0;
            for(int s : {stride,stride-1,stride+1}) {
                if (danger[i++] & ~(hold | (hold>>s) | (hold>>(2*s)) | (hold>>(3*s)))) {
                    good=false; break;
                }
            }
            if(good) return true;
        }
        return false;
    }
    static Wide mirror(Wide key) {
        constexpr Wide digit = (Wide(1) << stride) - 1;
        return ((key & digit) << (4*stride)) |
               (((key >> stride) & digit) << (3*stride)) |
               (key & (digit << (2*stride))) |
               (((key >> (3*stride)) & digit) << stride) |
               ((key >> (4*stride)) & digit);
    }
    static Wide key(Position p) {
        // For a column of length n, us+(2^n-1) lies in the interval
        // [2^n-1,2^(n+1)-2], disjoint for distinct n.
        Wide k = Wide(p.mask) + p.us;
        return std::min(k,mirror(k));
    }
    static Position cap(int a,int b,int c,int d) {
        Position p{};
        std::array<int,5> height = {2*a,2*b,H,2*c,2*d};
        for (int i=0;i<5;++i) for(int r=0;r<height[i];++r) {
            Bits bit = Bits(1) << (i*stride+r);
            p.mask |= bit;
            if ((r%2 == 0) == (i == 2)) p.us |= bit;
        }
        return p;
    }
    static Position prefix(const std::string &s) {
        Position p{};
        for(char ch : s) {
            if (four(p.us ^ p.mask)) throw std::runtime_error("past terminal");
            if (ch<'0' || ch>'4') throw std::runtime_error("column");
            p=drop(p,ch-'0');
        }
        return p;
    }
};

struct Entry {
    Bits key = 0;
    std::uint8_t high = 0, values = 0;
};

template<int H> class Solver : public Board<H> {
    using B=Board<H>;
    std::vector<Entry> table;
    size_t index(Wide k) const {
        Bits x = Bits(k) ^ (Bits(k>>64)*0xc2b2ae3d27d4eb4fULL);
        x ^= x >> 31;
        x *= 0x9e3779b97f4a7c15ULL;
        x ^= x >> 32;
        return x & (table.size()-1);
    }
public:
    std::uint64_t nodes=0, limit=0;
    explicit Solver(int power) : table(size_t(1)<<power) {}

    // strict=true asks whether the mover can win. strict=false asks
    // whether the mover can avoid losing. Children reverse the threshold.
    bool succeeds(Position p, bool strict) {
        if (++nodes > limit && limit) throw Limit{};
        Bits legalMoves=B::legal(p);
        Bits moves=legalMoves;
        if (!moves) return !strict;
        if (B::wins(p.us)&moves) return true;
        Bits theirs=B::wins(p.mask ^ p.us);
        Bits forced=theirs & moves;
        if (forced & (forced-1)) return false;
        if (forced) moves=forced;
        moves &= ~(theirs >> 1);
        if (!moves) return false;
        Wide k=B::key(p);
        auto &e=table[index(k)];
        const unsigned shift=2*unsigned(strict);
        if (e.key==Bits(k) && e.high==std::uint8_t(k>>64)) {
            unsigned v=(e.values >> shift) & 3;
            if(v) return v==2;
        }
        if (moves & (moves-1)) {
            if (!(population(p.mask)&1)) {
                int guarantee=B::pairedDefense(p,legalMoves);
                if (guarantee==2 || (strict && guarantee==1)) return false;
            }
            // Single-claim fallback is needed only when the attacker has
            // odd remaining length. With an even remainder the final free
            // move in a different column may be unavailable.
            else if (strict && B::claimedDefense(p,legalMoves)) return false;
        }
        std::array<Bits,5> ordered{};
        std::array<int,5> score{};
        int n=0;
        for (int c : {2,1,3,0,4}) {
            Bits mv=moves & B::col(c);
            if (!mv) continue;
            int s=population(B::wins(p.us|mv)&~p.mask);
            int j=n++;
            while(j>0 && score[j-1]<s) {
                score[j]=score[j-1]; ordered[j]=ordered[j-1]; --j;
            }
            score[j]=s; ordered[j]=mv;
        }
        bool ok=false;
        for(int j=0;j<n;++j)
            if(!succeeds(B::play(p,ordered[j]), !strict)) { ok=true; break; }
        // Recursive calls may have replaced this exact slot.
        if (e.key!=Bits(k) || e.high!=std::uint8_t(k>>64)) {
            e.key=Bits(k); e.high=unsigned(k>>64); e.values=0;
        }
        e.values |= (ok ? 2 : 1) << shift;
        if(strict && ok) e.values |= 2;
        if(!strict && !ok) e.values |= 4;
        return ok;
    }
    int value(Position p) {
        if(B::four(p.us^p.mask)) return -1;
        if(B::four(p.us)) return 1;
        if(succeeds(p,true)) return 1;
        return succeeds(p,false) ? 0 : -1;
    }
};
}
