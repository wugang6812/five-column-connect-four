"""Exhaustively verify the fixed-zone and small-board certificates.

Uses an array of separate column words, with bit y at row y. NumPy batches
independent rows; all comparisons and key lookups are exact integers.
"""
import gzip
from pathlib import Path
import struct
import numpy as np

if not __debug__:
    raise RuntimeError("assertions required")


def read_bank(name,raw=False):
    data=gzip.decompress(Path("certs",name+".gz").read_bytes())
    assert data[:8]==b"C4GRND1\n"
    k,z,op,n=struct.unpack_from("<BBBQ",data,8)
    assert len(data)==19+10*n
    keys=np.cumsum(np.frombuffer(data,"<u8",n,19),dtype=np.uint64)
    reps=np.frombuffer(data,"<u2",n,19+8*n)
    assert np.all(keys[1:]>keys[:-1]) and np.all(reps<32768)
    if raw:
        Path(".build").mkdir(exist_ok=True)
        Path(".build",name+".bin").write_bytes(data[:19]+keys.tobytes()+reps.tobytes())
    return k,z,op,keys,reps


class Columns:
    def __init__(self,k,z):
        self.k,self.z=k,z
        self.bits=k+1+z
        self.low=(1<<k)-1
        self.cap=k+2*z
        digits=range(1<<self.bits)
        self.ht=np.array([min(k,d.bit_length()-1) if d else 0 for d in digits],dtype=np.uint32)
        self.level=np.array([self.ht[d] if d<2<<k else k+(d>>k)-1 for d in digits],dtype=np.uint32)
        self.stones=np.array([(d-(1<<int(self.ht[d])) if d<2<<k else d&self.low) if d else 0
                              for d in digits],dtype=np.uint32)
        self.even=sum(1<<r for r in range(0,k,2))
        self.groups=[(x,s, sum(1<<r for r in range(k) if 0<=r+3*s<k))
                     for x in (0,1) for s in (-1,0,1)]

    def decode(self,keys):
        dig=[((keys>>(i*self.bits))&((1<<self.bits)-1)).astype(np.uint32) for i in range(5)]
        assert all(np.all(d) for d in dig) and not np.any(keys>>(5*self.bits))
        t=[self.level[d] for d in dig]
        w=[self.stones[d] for d in dig]
        occ=[(np.uint32(1)<<self.ht[d])-1 for d in dig]
        return t,w,[x^y for x,y in zip(occ,w)]

    @staticmethod
    def align(word,step):
        return word>>step if step>=0 else word<<(-step)

    def victory_cells(self,words):
        """Vacant or occupied cells whose other three already have this color."""
        need=[a<<1 & a<<2 & a<<3 for a in words]
        for x,s,allowed in self.groups:
            terms=[self.align(words[x+j],s*j) for j in range(4)]
            for j in range(4):
                y=terms[(j+1)%4]&terms[(j+2)%4]&terms[(j+3)%4]&allowed
                need[x+j] |= self.align(y,-j*s)
        return need

    def leaf_mask(self,keys):
        t,w,b=self.decode(keys)
        h=[np.minimum(self.k,r) for r in t]
        open_=[(np.uint32(1)<<r)&self.low for r in h]
        top3=[a<<1 & a<<2 & a<<3 & nxt for a,nxt in zip(w,open_)]
        exc=[(a|nxt)&(1|a<<1) for a,nxt in zip(w,open_)]
        candidates=[(r%2)==1 for r in h]
        for x,s,allowed in self.groups:
            attacks=np.zeros(len(keys),dtype=np.uint32)
            occupied=np.zeros_like(attacks)
            for j in range(4):
                attacks |= self.align(exc[x+j],s*j)
                occupied |= self.align(b[x+j],s*j)
            danger=attacks & ~occupied & allowed
            for q in range(5):
                if x<=q<x+4:
                    claim=(self.even&~(w[q]|b[q]))
                    candidates[q] &= (danger&~self.align(claim,s*(q-x)))==0
                else:
                    candidates[q] &= danger==0
        return np.logical_or.reduce(candidates) & ~np.logical_or.reduce([a!=0 for a in top3])

    def check_leaves(self,keys):
        assert np.all(self.leaf_mask(keys)), "unproved claim leaf"

    def verify(self,keys,reps):
        edges=stutters=wins=full=0
        absent=[]
        for lo in range(0,len(keys),32768):
            key=keys[lo:lo+32768];rep=reps[lo:lo+32768]
            t,white,black=self.decode(key)
            assert np.all(sum(t)%2==1)
            wn=self.victory_cells(white);bn=self.victory_cells(black)
            assert not any(np.any(n&w) or np.any(m&b) for n,w,m,b in zip(wn,white,bn,black))
            def demands(child):
                if not len(child):return
                at=np.minimum(np.searchsorted(keys,child),len(keys)-1)
                missing=child[keys[at]!=child]
                if len(missing):absent.append(np.unique(missing))
            for w in range(5):
                action=(rep>>(3*w))&7
                legal=t[w]<self.cap
                edges+=int(legal.sum())
                nxt=np.uint32(1)<<t[w]
                assert not np.any((t[w]<self.k)&((wn[w]&nxt)!=0)), "legal White four"
                skip=legal & (t[w]==self.k) if self.z else np.zeros(len(key),dtype=bool)
                assert np.array_equal(action==6,skip)
                stutters+=int(skip.sum())
                demands(key[skip]+np.uint64((2<<self.k)<<(w*self.bits)))
                regular=legal&~skip
                ends=regular & (sum(t)+1==5*self.cap)
                full+=int(ends.sum())
                assert np.array_equal(action==5,(~legal)|ends)
                normal=regular&~ends
                heights=[a+int(i==w) for i,a in enumerate(t)]
                win=np.logical_or.reduce([(r<self.k)&((n&(np.uint32(1)<<r))!=0)
                                           for r,n in zip(heights,bn)])
                assert np.array_equal(action==7,normal&win)
                wins+=int((action==7).sum())
                wd=np.where(t[w]<self.k,nxt<<1,1<<self.k).astype(np.uint64)
                after=key+(wd<<(self.bits*w))
                for c in range(5):
                    selected=action==c
                    if not np.any(selected):continue
                    assert np.all(normal[selected]) and np.all(heights[c][selected]<self.cap)
                    if self.z and c!=w:
                        assert np.all((t[w][selected]>=self.k)|(t[w][selected]+5<=self.k))
                    delta=(np.uint64(1)<<np.minimum(heights[c][selected],self.k).astype(np.uint64))
                    demands(after[selected]+(delta<<(c*self.bits)))
        leaves=np.unique(np.concatenate(absent)) if absent else []
        for i in range(0,len(leaves),32768): self.check_leaves(leaves[i:i+32768])
        return edges,stutters,wins,full,len(leaves)


def verify_all():
    for name in ("h2","h4","h6","h8","h10","z10"):
        k,z,op,keys,reps=read_bank(name,raw=True)
        assert (k,z,op)==((10,1,0) if name=="z10" else (int(name[1:]),0,2))
        checker=Columns(k,z)
        root=sum((2 if c==op else 1)<<(checker.bits*c) for c in range(5))
        assert keys[np.searchsorted(keys,root)]==root
        edges,skip,win,full,leaves=checker.verify(keys,reps)
        print(f"PASS {name} rows={len(keys)} legal_events={edges} low_to_dead={skip} "
              f"win_events={win} full_events={full} distinct_claim_leaves={leaves}",flush=True)
    print("UNIFIED finite and fixed-zone closure: counterexamples=0",flush=True)

if __name__=="__main__": verify_all()
