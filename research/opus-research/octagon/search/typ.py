import sys
def word(w,S,n):
    # w signed ranks, sequence extended by -; arcs: index i side (+ if i even)
    q=lambda i: (w[i%n] if (i//n)%2==0 else -w[i%n])
    pin=[w[s] for s in S]; pts=sorted([0]+pin+[-x for x in pin])
    iv=lambda x: sum(p<x for p in pts)      # interval index
    out=[]
    idx=list(S)+[S[0]+n]
    for a,b in zip(idx,idx[1:]):
        x0,x1=q(a),q(b); i0,i1=pts.index(x0),pts.index(x1)
        cr=[iv(q(k)) for k in range(a+1,b)]; side=1 if a%2==0 else -1
        ch=True
        while ch:
            ch=False
            if cr and cr[0] in (i0,i0+1): cr.pop(0); side=-side; ch=True; continue
            if cr and cr[-1] in (i1,i1+1): cr.pop(); ch=True; continue
            for k in range(len(cr)-1):
                if cr[k]==cr[k+1]: del cr[k:k+2]; ch=True; break
        if not cr and abs(i0-i1)==1: side=0
        out.append((side,tuple(cr)))
    return tuple(out)
if __name__=="__main__":
    n=int(sys.argv[1]); from collections import Counter,defaultdict
    D=defaultdict(list)
    for l in open(f'pat{n}c.txt'):
        v=list(map(int,l.split())); D[word(v[:n],v[n:],n)].append(v)
    for k in sorted(D,key=lambda k:sum(len(x[1]) for x in k))[:8]: print(k,len(D[k]),D[k][:3])
    good=[v for k in D if k in (((-1,()),(0,()),(1,()),(1,())),((1,()),(0,()),(-1,()),(-1,()))) for v in D[k]]
    print('good',len(good)); open(f'pat{n}g.txt','w').write("\n".join(' '.join(map(str,v)) for v in good)+"\n")
