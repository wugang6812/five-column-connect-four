"""Finite forward closure from both roots. No solver and no stored position list."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import re

from sgz import PROGRAM, control


def append(s, i, colour):
    return s[:i] + (s[i]+colour,) + s[i+1:]


def lines(height):
    for x in (0, 1):
        for slope in (-1, 0, 1):
            for y in range(height):
                if 0 <= y+3*slope < height:
                    yield tuple((x+j, y+j*slope) for j in range(4))


def check(n, stretch):
    width = 19
    capacity = (6, 3, n, n, n)
    base = (0, n-3, 0, 0, 0)
    seam = (99, 99, 7, 8, 7) if stretch else (99,)*5
    root = ("", "", "BWB", "W", "")

    def cell(i,y):
        return 1 << (i*width+y)

    floor = sum(cell(i,0) for i in (0,2,3,4))
    first = sum(cell(i,seam[i]) for i in (2,3,4)) if stretch else 0
    band = tuple(sum(cell(i,y) for y in range(lo,lo+cap))
                 for i,(lo,cap) in enumerate(zip(base,capacity)))
    even = tuple(sum(cell(i,y) for y in range(base[i],base[i]+capacity[i]) if y%2==0)
                 for i in range(5))
    odd = tuple(a^b for a,b in zip(band,even))
    near_top = sum(cell(i,r) for i in range(5) for r in range(base[i],base[i]+capacity[i])
                   if r+4>n)

    def geometry(delta):
        Z = n+delta
        wall = "WB"*((Z-4)//2)+"B"
        white,black = set(),set()
        for line in lines(Z):
            m = 0
            may_w = may_b = True
            wall_exception = False
            for i,y in line:
                if i==1 and y<len(wall):
                    may_w &= wall[y]=="W"
                    may_b &= wall[y]=="B"
                    wall_exception |= y==0
                elif (i==0 and y>=6) or (i>=2 and seam[i]<=y<seam[i]+delta):
                    may_b = False
                else:
                    r = y-delta if i==1 or (i>=2 and y>=seam[i]+delta) else y
                    assert base[i]<=r<base[i]+capacity[i]
                    m |= cell(i,r)
            if may_w:
                assert m or not wall_exception
                if m:
                    white.add((m,wall_exception))
            if may_b:
                assert m
                black.add(m)
        return white,black

    geometries = [geometry(D) for D in (range(0,9,2) if stretch else (0,))]
    if stretch:
        assert all(geometry(D)==geometries[-1] for D in (10,12,18,64))
    whites = tuple(set.union(*(w for w,_ in geometries)))
    nonvertical = tuple(set.intersection(*(b for _,b in geometries)))
    blacks = set(nonvertical)
    for i in range(5):
        for r in range(base[i],base[i]+capacity[i]-3):
            if not r<seam[i]<=r+3:
                blacks.add(15*cell(i,r))
    blacks.add(3*cell(1,n-3))
    blacks = tuple(blacks)

    @lru_cache(None)
    def word_masks(i,word):
        w = sum(cell(i,base[i]+r) for r,c in enumerate(word) if c=="W")
        b = sum(cell(i,base[i]+r) for r,c in enumerate(word) if c=="B")
        nxt = cell(i,base[i]+len(word)) if len(word)<capacity[i] else 0
        return w,b,nxt

    def masks(s):
        a,b,c,d,e=(word_masks(i,x) for i,x in enumerate(s))
        return tuple(a[j]|b[j]|c[j]|d[j]|e[j] for j in range(3))

    @lru_cache(100000)
    def bad(s):
        if any("WWWW" in w for w in s):
            return True
        w,_,_ = masks(s)
        exc = w & (floor|(w<<1)) & ~first
        return any((anchored or m&exc) and m&w==m for m,anchored in whites)

    def levels(s,tags):
        return tuple(base[i]+len(a)+(tags>>i&1) for i,a in enumerate(s))

    @lru_cache(100000)
    def discipline(s):
        w,_,nxt=masks(s)
        top=(floor|(w<<1)) & ~first & near_top
        return not (w&top),not (nxt&top)

    def rank(s,tags):
        return 2*sum(map(len,s))-tags.bit_count()

    @lru_cache(180000)
    def stop(s,q,d,tags,fresh):
        w,b,nxt = masks(s)
        if any(m&b==m for m in blacks):
            return "B"
        if any(len(a)<capacity[i] and len(a)!=seam[i] and a.endswith("WWW")
               for i,a in enumerate(s)):
            return ""
        exc = (w|nxt) & (floor|(w<<1)) & ~first
        holes = [m&~(w|b) for m,wall in whites if not m&b and (wall or m&exc)]
        odds = [i for i,p in enumerate(levels(s,tags)) if (p+(q>>i&1))%2]
        assert len(odds) in (1,3,5)

        def covers(z):
            return all(m&z for m in holes)

        if any(covers(even[i]) for i in odds):
            return "C"
        guard = sum(odd[i] for i in range(5) if i not in odds)
        for m in nonvertical:
            u = m&~b
            if not u or u&(u-1) or u&w:
                continue
            t = (u.bit_length()-1)//width
            if t in odds and u&even[t] and covers(guard|even[t]|(band[t]&-u)):
                return "L"
        if stretch:
            for moving in (False,True):
                if (moving and not fresh) or (not moving and not (b&cell(3,7))):
                    continue
                for high in (2,4):
                    pending = []
                    for i in (2,4):
                        gap_possible = i==high or moving
                        v = cell(i,8) if i==high else (0 if moving else cell(i,6))
                        if v&w or (gap_possible and d>>i&1):
                            break
                        if v&~b or (gap_possible and len(s[i])<=7):
                            pending.append(i)
                    else:
                        if not pending:
                            return "D"
                        if len(pending)==1 and pending[0] in odds and covers(guard|even[pending[0]]):
                            return "D"
        return ""

    # Each four-column key holds a bit set of reachable wall modes.
    # A mode is uniquely encoded by suffix bits, a length marker, and the odd label.
    records = {}
    count = Counter()

    @lru_cache(None)
    def wall_mode(word,high):
        return (1<<len(word)) + sum((c=="B")<<r for r,c in enumerate(word)) + 16*high

    def visit(s,q,d,tags):
        key = (s[0],s[2],s[3],s[4],q,d,tags&~2)
        flag = 1<<wall_mode(s[1],tags>>1&1)
        old = records.get(key,0)
        if old&flag:
            return
        records[key] = old|flag
        count["valuations"]+=1
        assert not bad(s) and s[0]=="WB"*(len(s[0])//2)
        assert all(discipline(s))
        assert all(len(a)<=capacity[i] for i,a in enumerate(s))
        assert all(not (q>>i&1) or len(s[i])==seam[i] for i in range(5))
        assert all(not (q>>i&1) or d>>i&1 for i in (2,4))
        assert not tags&1 and all(not (tags>>i&1) or len(s[i])==capacity[i] for i in range(5))
        assert all(not a.endswith("WWW") or len(a) in (capacity[i],seam[i]) for i,a in enumerate(s))
        h = levels(s,tags)
        assert sum((x+(q>>i&1))%2 for i,x in enumerate(h)) in (1,3,5)
        for w,word in enumerate(s):
            if len(word)==capacity[w] and not (tags>>w&1):
                count["even_cover_or_full"]+=1
                continue
            if q>>w&1:
                count["gap_pair_stutter"]+=1
                u = (append(s,w,"B"),q^(1<<w),d,tags)
                assert all(discipline(u[0])) and rank(u[0],u[3])>rank(s,tags)
                leaf=stop(*u,False)
                count["gap_cross"]+=1
                if leaf: count[leaf]+=1
                else: visit(*u)
                continue
            cap = bool(tags>>w&1)
            if cap:
                count["odd_noncap_stutter"]+=1
                count["odd_cap"]+=1
                r,rt = s,tags^(1<<w)
            else:
                r,rt = append(s,w,"W"),tags
                assert not bad(r),(s,q,d,tags,w,"white four")
                assert discipline(r)[0]
                count["recorded_white"]+=1
                if w>=2 and len(word)==seam[w]:
                    count["gap_pair_stutter"]+=1

            def outcomes(j):
                if j==w and cap:
                    return []
                new_odd = bool(rt>>j&1)
                boundary = len(r[j])==capacity[j]
                if boundary and not new_odd and (j==0 or j!=w):
                    return []
                must = (j!=w and not cap and
                        (h[w]+5>n or (w>=2 and len(r[w])==seam[w])))
                choices=[]
                if boundary:
                    assert j>0
                    choices.append(((r,q,d,rt^(1<<j)),False,
                                    "black_odd_dead" if new_odd else "black_low_odd"))
                else:
                    if len(r[j])==seam[j]:
                        choices.append(((r,q^(1<<j),d|(1<<j if j!=3 else 0),rt),
                                        j==3 and bool(q&8),"black_gap"))
                    if not (q>>j&1):
                        choices.append(((append(r,j,"B"),q,d,rt),False,"black_recorded"))
                ans=[]
                for u,fresh,event in choices:
                    z=stop(*u,fresh)
                    if (must and z!="B") or (not z and j!=w and (j==0 or w==0)):
                        return []
                    ans.append((u,z,event))
                return ans

            for j in (3,2,4,1,0):
                a = outcomes(j)
                if a and all(z for _,z,_ in a):
                    break
            else:
                j=control(n,s,h,q,d,w)
                a=outcomes(j)
                assert a,(s,q,d,tags,w,j,"illegal or inadmissible reply")
                count["residual"]+=1
            for u,z,event in a:
                count[event]+=1
                assert rank(u[0],u[3])>rank(s,tags)
                assert discipline(u[0])[0]
                if z!="B":
                    assert (j==w or cap or h[w]+5<=n) and all(discipline(u[0]))
                if z: count[z]+=1
                else: visit(*u)

    visit(root,0,0,0)
    assert sum(x.bit_count() for x in records.values())==count["valuations"]
    assert count["odd_cap"] and count["black_odd_dead"] and count["black_low_odd"]
    assert count["even_cover_or_full"] and count["C"] and count["L"] and count["B"]
    if stretch:
        assert count["D"] and count["gap_cross"] and count["black_gap"]
    print(f"PASS n={n} stretch={stretch} records={len(records)}",dict(sorted(count.items())),flush=True)
    for f in (bad,word_masks,stop,wall_mode,discipline):
        f.cache_clear()
    return len(records),count


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    for pc,(f,t,a,b) in enumerate(PROGRAM,6):
        assert 0<=f<107 and 0<=t<=18 and 0<=a<pc and 0<=b<pc
    cpp = Path(__file__).with_name("replay.cpp").read_text(encoding="utf-8")
    block = cpp.split("constexpr Node program[] = {",1)[1].split("};",1)[0]
    assert tuple(tuple(map(int,row)) for row in re.findall(r"\{(\d+),(\d+),(\d+),(\d+)\}",block))==PROGRAM
    print(f"Decision nodes={len(PROGRAM)}, validated C++ operands and backward branches",flush=True)
    a,x=check(14,False)
    b,y=check(16,True)
    print(f"TOTAL records={a+b} wall_mode_valuations={x['valuations']+y['valuations']} counterexamples=0")
