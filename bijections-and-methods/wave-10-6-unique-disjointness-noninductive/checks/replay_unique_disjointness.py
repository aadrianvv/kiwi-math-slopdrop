"""Enumerate maximal compatible subcube families; verify independence mod 101."""
from itertools import product

def bitset(x):
    while x:
        b=x&-x; x^=b
        yield b.bit_length()-1

def checks(n):
    w=list(product(range(3),repeat=n)) # 0 free, 1 means binary 0, 2 means binary 1
    N=len(w)
    nbr=[sum(1<<j for j,y in enumerate(w) if j!=i and
             sum(a!=b and a!=0 and b!=0 for a,b in zip(x,y))!=1) for i,x in enumerate(w)]
    V=[[int(all(a==0 or a==b+1 for a,b in zip(x,y)))
             for y in product(range(2),repeat=n)] for x in w]
    cnt=mx=0
    def search(R,P,X):
        nonlocal cnt,mx
        if not (P|X):
            bas={}
            for i in bitset(R):
                row=V[i][:]
                for j in range(len(row)):
                    y=row[j]
                    if y==0: continue
                    if j not in bas:
                        inv=pow(y,-1,101);bas[j]=[(inv*b)%101 for b in row]
                        break
                    row=[(a-y*b)%101 for a,b in zip(row,bas[j])]
                else: assert False,(n,R,i)
            cnt+=1;mx=max(mx,R.bit_count());return
        p=max(bitset(P|X),key=lambda i:(P&nbr[i]).bit_count())
        for i in bitset(P&~nbr[p]):
            b=1<<i
            search(R|b,P&nbr[i],X&nbr[i])
            P^=b;X|=b
    search(0,(1<<N)-1,0)
    print(n,cnt,mx,flush=True)
if __name__=="__main__":
    for n in range(1,5): checks(n)
