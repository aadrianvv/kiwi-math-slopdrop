"""Directly verify the four-wing transfer against full row and column tables."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from itertools import accumulate
import argparse

mod=SourceFileLoader("cross",str(Path(__file__).with_name("check-r007-crossed-wings.py"))).load_module()
def shift(x,j,t):
    v=list(x);v[j-1]+=t
    assert min(v)>=0
    return tuple(v)
def run(n):
    codes={mod.code(p):p for p in mod.parts(n)}
    rows={p:tuple(accumulate(p+(0,)*(n-len(p)))) for p in codes.values()}
    cols={p:rows[mod.transpose(p)] for p in rows}
    guards=0; unequal=0; weak=0
    for (d,x,y),p in codes.items():
        for (e,z,w),q in codes.items():
            D=max(d,e)
            for j in range(1,min(d,e)+1):
                if not (y[j-1] and z[j-1]): continue
                pp=codes[d,shift(x,j,1),shift(y,j,-1)]
                qq=codes[e,shift(z,j,-1),shift(w,j,1)]
                for k in range(n):
                    assert rows[pp][k]>=rows[p][k] and cols[pp][k]<=cols[p][k]
                    assert rows[qq][k]<=rows[q][k] and cols[qq][k]>=cols[q][k]
                weak+=1
                shield=all(sum(a[j:])>=D-side for side,a in [(d,x),(d,y),(e,z),(e,w)])
                for k in range(1,(D if shield else min(d,e))+1):
                    gain=2*min(k,j)
                    assert (rows[pp][k-1]-rows[qq][k-1])-(rows[p][k-1]-rows[q][k-1])==gain
                    assert (cols[qq][k-1]-cols[pp][k-1])-(cols[q][k-1]-cols[p][k-1])==gain
                guards+=shield;unequal+=shield and d!=e
    return n,weak,guards,unequal

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--max-n",type=int,default=16)
    a=p.parse_args()
    print("n legal_transfers full_shielded unequal_shielded")
    for n in range(a.max_n+1):print(*run(n))
