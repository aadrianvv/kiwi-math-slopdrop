from itertools import combinations_with_replacement
w={1:2,2:2,3:2,4:2,5:1,6:2,7:2,8:2,9:1,10:1,
   11:1,12:2,13:1,14:2,15:1,16:1,18:1,19:1,21:2}
E=set()
for a,b,c in combinations_with_replacement(w,3):
    U={a,b,c,a+b,a+c,b+c,a+b+c}
    if U<=w.keys(): E.add(sum(1<<(t-1) for t in U))
E=sorted(E,key=int.bit_count)
def max_weight(i,S):
    if i==0: return 0
    best=max_weight(i-1,S)
    T=S | (1<<(i-1))
    if i in w and not any(T&e==e for e in E):
        best=max(best,w[i]+max_weight(i-1,T))
    return best
result=(len(E),[sum(w[t] for t in w if (t&-t)==1<<j) for j in range(5)],max_weight(21,0))
assert result==(179,[14,8,4,2,1],18),result
print(*result)
