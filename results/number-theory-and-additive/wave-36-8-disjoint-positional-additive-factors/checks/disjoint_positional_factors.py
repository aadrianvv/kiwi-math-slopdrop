from itertools import product
tested=0
for b in range(2,7):
    for k in range(1,7):
        for signs in product([-1,1],repeat=k):
            vals=[0];lo=0;hi=0
            for i,t in enumerate(signs):
                vals=[x+t*y*b**i for y in range(b) for x in vals]
                lo+=min(0,t*(b-1)*b**i)
                hi+=max(0,t*(b-1)*b**i)
            assert len(vals)==b**k and sorted(vals)==list(range(lo,hi+1))
            tested+=1
print(tested,'exact signed finite-prefix interval tests')
