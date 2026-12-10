from collections import Counter
import itertools,random
def kernel(R,n,k,which):
    out=0
    for s in itertools.permutations(range(n)):
        U=0;r=0;B=[];D=[]
        for a in s:
            U|=1<<a
            t=R[U]
            (B if t>r else D).append(a);r=t
        if which=='right' and s and s[-1] in D:D.remove(s[-1])
        w0=(-1)**sum(a<b for a,b in zip(s,s[1:]))
        for z in itertools.combinations(B,k):
            for d in itertools.combinations(D,k):
                w=0 if which=='left' else -1
                for a,b in zip(s,s[1:]):
                    w+=(a in d)-(a in z)
                    if (w>=0)!=(a>b):break
                else:out+=w0
    return out
if __name__=='__main__':
    for n in range(1,8):
        for r in range(n+1):
            R=[min(x.bit_count(),r) for x in range(1<<n)]
            print(n,r,'L',[kernel(R,n,k,'left') for k in range(min(r,n-r)+1)],'R',[kernel(R,n,k,'right') for k in range(min(r,n-r)+1)])
