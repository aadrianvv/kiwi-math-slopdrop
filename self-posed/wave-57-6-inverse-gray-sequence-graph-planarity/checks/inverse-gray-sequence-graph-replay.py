from itertools import combinations
def inverse_gray(j):
    x=0
    while j:
        x^=j
        j>>=1
    return x
def e(u,v):return tuple(sorted((u,v)))
def literal(n, close=True):
    order=sorted(range(n),key=inverse_gray)
    edges={e(i,i+1) for i in range(n-1)}|{e(x,y) for x,y in zip(order,order[1:])}
    if close and n>=2:edges|={e(0,n-1),e(0,order[-1])}
    return edges
def recurse(start,n, bags, T):
    if n==1:
        bags.append({start})
        return (start,start,start),len(bags)-1,set()
    L=1<<((n-1).bit_length()-1)
    (a,b,c),u,E=recurse(start,L,bags,T)
    (d,s,f),v,F=recurse(start+L,n-L,bags,T)
    i=len(bags)
    bags.extend([{a,d,s,f},{a,d,s,b},{a,d,b,c}])
    T.extend([(i,i+1),(i+1,i+2),(i+2,u),(i,v)])
    return (a,d,f),i,E|F|{e(c,d),e(b,s)}
def connected(S, edges):
    seen={next(iter(S))}
    while True:
        t=seen|{b for a,b in edges if a in seen and b in S}|{a for a,b in edges if b in seen and a in S}
        if t==seen:return seen==S
        seen=t
for n in range(1,301):
    B=[];T=[]
    (a,b,c),root,E=recurse(0,n,B,T)
    assert E==literal(n,False)
    if n>1:E|={e(a,b),e(a,c)}
    assert E==literal(n)
    assert max(map(len,B))<=4
    assert len(T)==len(B)-1 and connected(set(range(len(B))),T)
    covered={e(a,b) for bag in B for a,b in combinations(bag,2)}
    assert E<=covered
    for x in range(n):
        S={i for i,Bi in enumerate(B) if x in Bi}
        assert connected(S,T)
K4={4:[{0},{1},{2},{3}],5:[{0,1},{2},{3},{4}],6:[{0,1},{2,3},{4},{5}],
    7:[{0,1},{2,3},{4,5},{6}],8:[{0,1,2,3,4},{5},{6},{7}],9:[{0,1,2,3,4,8},{5},{6},{7}]}
for n,sets in K4.items():
    E=literal(n,n!=9)
    assert len(set.union(*sets))==sum(map(len,sets))
    assert all(connected(S,E) for S in sets)
    assert all(any(e(a,b) in E for a in A for b in B) for A,B in combinations(sets,2))
print('All 300 exact graph and width certificates plus six K4 minor certificates passed.')
