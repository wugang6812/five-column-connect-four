"""Independent closure check. No solver, repository data, or example games are read."""
from functools import lru_cache
from collections import Counter
from sg5 import control, lines, TIGHT, MID, play
import re
from pathlib import Path
import sys

def verify(N,M,stretch):
    K = (8,0,7,8,7) if stretch else (8,0,N+1,N+1,N+1)
    size = (8,M,N,N,N)
    root = ('','','BWB','W','')
    def cell(i,r): return 1<<(17*i+r)
    low = [0,N-M,0,0,0]
    first = sum(cell(i,K[i]) for i in (2,3,4)) if stretch else 0
    floor = sum(cell(i,0) for i in (0,2,3,4))
    even = [sum(cell(i,r) for r in range(low[i],size[i]+low[i],2))
            if not low[i]%2 else sum(cell(i,r) for r in range(low[i]+1,N,2)) for i in range(5)]
    cells = [sum(cell(i,r) for r in range(low[i],low[i]+size[i])) for i in range(5)]
    odd = [cells[i]^even[i] for i in range(5)]
    W = set()
    B = None
    # Every retained cell is anchored either to the floor or to the ceiling.
    # For D >= 8 all length-four templates at these anchors are stable.
    for D in (range(0,9,2) if stretch else (0,)):
        H = N+D
        wall = 'WB'*((H-M-1)//2)+'B'
        black = set()
        for L in lines(H):
            m,mayW,mayB,e0 = 0,True,True,False
            for i,r in L:
                if i==1 and r<H-M:
                    mayW &= wall[r]=='W'
                    mayB &= wall[r]=='B'
                    e0 |= r==0
                elif i==0 and r>=8 or i>=2 and K[i]<=r<K[i]+D:
                    mayB=False
                else:
                    y = r-D if i==1 or (i>=2 and r>=K[i]+D) else r
                    m |= cell(i,y)
            if mayW and m: W.add((m,-1 if e0 else m))
            if mayB and m: black.add(m)
        B = black if B is None else B & black
    threat_lines = tuple(B)  # LongThreat uses only nonvertical lines.
    # Only credit vertical Black fours wholly in one recorded band.
    for i in range(5):
        for r in range(low[i],low[i]+size[i]-3):
            if i>=2 and r<K[i]<=r+3: continue
            B.add(15*cell(i,r))
    if M==3: B.add(cell(1,N-3)|cell(1,N-2))  # two fixed B immediately below
    W = tuple(W)
    B = tuple(B)
    @lru_cache(None)
    def masks(i,a):
        w = sum(cell(i,r+low[i]) for r,x in enumerate(a) if x=='W')
        b = sum(cell(i,r+low[i]) for r,x in enumerate(a) if x=='B')
        nxt = cell(i,len(a)+low[i]) if len(a)<size[i] else 0
        return w,b,nxt
    def mask(s):
        a,b,c,d,e = (masks(i,x) for i,x in enumerate(s))
        return tuple(a[k]|b[k]|c[k]|d[k]|e[k] for k in range(3))
    def bad(s):
        if any('WWWW' in x for x in s): return True
        w,_,_ = mask(s)
        ex = w & (floor|w<<1) & ~first
        return any(m&w==m and ex&e for m,e in W)
    def moves(r,q,d,j):
        if j>=2 and len(r[j])==K[j]:
            yield r, q^(1<<j), d|(1<<j if j!=3 else 0)
            if q>>j&1: return
        yield play(r,j,'B'),q,d
    @lru_cache(maxsize=120000)
    def stop(s,q,d,fresh):
        w,b,nexts=mask(s)
        if any(m&b==m for m in B): return 'B'
        if any(len(x)<size[i] and x.endswith('WWW') and len(x)!=K[i] for i,x in enumerate(s)): return ''
        ex=(w|nexts)&(floor|w<<1)&~first
        danger=[m for m,e in W if not m&b and ex&e]
        odds=[i for i in range(5) if (len(s[i])+low[i]+(q>>i&1))%2]
        assert len(odds)%2==1
        def covers(z): return all(m&z&~(b|w) for m in danger)
        if any(covers(even[i]) for i in odds):return 'C'
        guard=sum(odd[i] for i in range(5) if i not in odds)
        for m in threat_lines:
            u=m&~b
            if not u or u&w or u&(u-1):continue
            t=(u.bit_length()-1)//17
            if t in odds and u&even[t] and covers(guard|even[t]|(cells[t]&-u)):return 'L'
        # The two moving-diagonal cases. The symbol G stands for any even
        # row in the unrecorded interval, and 8 for the upper row 8+D.
        if stretch and (fresh or b&cell(3,7)):
            for pivot in ((7,9) if fresh else (7,)):
                if pivot==7 and not b&cell(3,7):continue
                for j in (2,4):
                    # j is the column at r+1, 6-j the column at r-1.
                    pending=[]
                    for i in (2,4):
                        use_gap=(j==i or pivot==9)
                        v=cell(i,8) if j==i else (0 if pivot==9 else cell(i,6))
                        if v&w or (use_gap and d>>i&1):break
                        if v&~b or use_gap and len(s[i])<=7:pending.append(i)
                    else:
                        if not pending:return 'D'
                        if len(pending)==1 and pending[0] in odds and covers(guard|even[pending[0]]):return 'D'
        return ''
    adj={}
    C=Counter()
    def visit(s,q=0,d=0):
        if (s,q,d) in adj: return
        adj[s,q,d]=A=[None]*5
        assert not bad(s) and s[0]=='WB'*(len(s[0])//2)
        assert all(not (q>>i&1) or len(s[i])==K[i] for i in range(5))
        assert all(not (q>>i&1) or d>>i&1 for i in (2,4))
        assert all(not x.endswith('WWW') or len(x) in (size[i],K[i]) for i,x in enumerate(s))
        count=sum((len(x)+low[i]+(q>>i&1))%2 for i,x in enumerate(s))
        assert count in (1,3)
        C['odd'+str(count)]+=1
        for i,x in enumerate(s):
            if len(x)==size[i]:continue
            C['events']+=1
            if q>>i&1:
                u=(play(s,i,'B'),q^(1<<i),d)
                z=stop(*u,False)
                if z:C[z]+=1
                else:
                    A[i]=(i,[u]);visit(*u)
                continue
            r=play(s,i,'W')
            assert not bad(r),(s,q,d,i,'white four')
            def outcomes(j):
                if len(r[j])>=size[j]:return []
                if j!=i and i>=2 and len(r[i])==K[i]:
                    if not all(any(m&mask(v)[1]==m for m in B) for v,_,_ in moves(r,q,d,j)):return []
                return [(u,stop(*u,j==3 and bool(q&8))) for u in moves(r,q,d,j)]
            for j in (3,2,4,1,0):
                a=outcomes(j)
                if a and all(z for _,z in a):break
            else:
                j=control(N,M,s,q,d,i)
                a=outcomes(j)
                assert a,(s,q,d,i,j,'illegal reply')
                C['controller']+=1
            A[i]=(j,[u for u,z in a if not z])
            for u,z in a:
                if z:C[z]+=1
                else:visit(*u)
    visit(root)
    # A state of the side game retains remaining visible cells and one
    # deterministic answer per active input. Unlabelled moves are either
    # impossible, stuttering covers, or locally certified terminations.
    def signature(v):
        return (sum(size)-sum(map(len,v[0])),
                tuple(e[0] if e and e[1] else -1 for e in adj[v]))
    state={v:signature(v) for v in adj}
    edges={(state[v],i,state[u]) for v,A in adj.items() for i,e in enumerate(A)
           if e for u in e[1]}
    assert all(a[0]>b[0] and 0<=a[1][i]<=4 for a,i,b in edges)
    shapes=set(state.values())
    init=state[root,0,0]
    assert init[1]==((0,3,2,3,4) if M==1 else (0,1,2,3,4))
    print('PASS N',N,'M',M,'variable',stretch,'root',init,'records',len(adj),
          'states',len(shapes),'edges',len(edges),dict(C),flush=True)
    stop.cache_clear()
    return shapes,edges

CASES=[(12,1,False),(14,1,True),(14,3,False),(16,3,True)]
if __name__=='__main__':
    if not __debug__: raise SystemExit("Run without -O: assertions are proof obligations")
    for prog in (TIGHT,MID):
        for pc,op in enumerate(prog,5):
            assert (op&511)<pc and (op>>9&511)<pc and op>>22<108
    source=Path(__file__).with_name('replay.cpp')
    if source.exists():
        text=source.read_text(encoding='utf8')
        for name,prog in (('tight',TIGHT),('mid',MID)):
            code=text.split('unsigned '+name+'[]={')[1].split('};')[0]
            assert tuple(int(x,16) for x in re.findall(r'0x[0-9a-f]+',code))==prog
    graphs={1:(set(),set()),3:(set(),set())}
    for i,case in enumerate(CASES):
        if len(sys.argv)>1 and str(i) not in sys.argv[1:]: continue
        a,b=verify(*case)
        states,arcs=graphs[case[1]]
        states.update(a)
        arcs.update(b)
    for m,(a,b) in graphs.items():
        if a:print('M',m,'states',len(a),'edges',len(b))
    print('Union',len(graphs[1][0]|graphs[3][0]),'states,',
          len(graphs[1][1]|graphs[3][1]),'edges')

