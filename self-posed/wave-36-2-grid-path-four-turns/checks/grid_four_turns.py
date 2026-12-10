from itertools import groupby, product

A="EEESSESSWNWNNWWSESWSSENESEEENNNNWNE"
B="EEESSESWWNNWWSESWSSENESENESENNNNWNE"
T="EESENESSWSESWWNNWNWSSESWSEEEE"
D="ESWN"; DX=(1,0,-1,0); DY=(0,1,0,-1)
def turns(s):
    f=lambda i: (D.index(s[i])-D.index(s[i-1]))%4
    a=[f(i) for i in range(1,len(s))]
    assert 2 not in a
    return ''.join('R' if u==1 else 'L' for u in a if u)
def check(s,w,h,end):
    x=y=0; seen={(x,y)}
    for d in s:
        i=D.index(d); x+=DX[i]; y+=DY[i]
        assert 0<=x<w and 0<=y<h and (x,y) not in seen
        seen.add((x,y))
    assert len(seen)==w*h and (x,y)==end
    assert all(len(list(group))<4 for _,group in groupby(turns(s)))
for s in (A,B,T):
    w=5 if s==T else 6
    check(s,w,6,(w-1,5 if s==T else 0))
    assert s[0]==s[-1]=='E' and turns(s).startswith('RL')
    assert turns(s).endswith('LL' if s==T else 'RR')
    print(w,turns(s))
mirror=lambda s:s.translate(str.maketrans('EW','WE'))
cases=0
for j,t in [(1,1),(3,1),(1,3),(2,3),(1,5)]:
    for bits in product((A,B),repeat=j*t):
        strips=['E'.join((*bits[q*j:(q+1)*j],T)) for q in range(t)]
        s='S'.join(mirror(u) if i%2 else u for i,u in enumerate(strips))
        check(s,6*j+5,6*t,(6*j+4,6*t-1))
        cases+=1
print(cases,'assembled paths checked')
