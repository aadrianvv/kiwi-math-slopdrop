"""Finite construction checks for exact.md and sharp.md. No external dependencies."""
from math import isqrt

def ceilroot(b):
    return isqrt(b-1)+1

def check(k):
    x=ceilroot(2*(k-1))
    j=x-1
    t=x+2
    v=k+t
    p=2+(2*(k-1)+x-1)//x
    sizes=[1,1,x//2+1]+[(x+1-i%2)//2 for i in range(p-1)]
    excess=sum(sizes)-v
    assert excess>=0
    for i in range(2,len(sizes)):
        remove=min(excess,sizes[i]-1)
        sizes[i]-=remove
        excess-=remove
    assert sum(sizes)==v
    links=[(0,1,2)]+[(i%2,3+i,4+i) for i in range(p-2)]
    assert v-len(sizes)+len(links)==k+j
    copies=2*(v-len(sizes))+3*len(links)
    assert copies==2*k+j+ceilroot(8*(k-1))
    masks=[sum(1<<j for j in edge) for edge in links]
    for subset in range(1<<len(sizes)):
        if subset.bit_count()-sum(subset&mask==mask for mask in masks)>=3:
            continue
        assert sum(size for i,size in enumerate(sizes) if subset>>i&1)<t
    return 1<<len(sizes)


def cycle_bounds(s):
    """Enumerate the path count inequalities in sharp.md before rounding."""
    cases = 0
    for i in range(s):
        for a in range(i + 1):
            b = i - a
            for d in range(s - i):
                for left in range(d + 1):
                    right = d - left
                    for x in range(left, (a + 1) * left + 1):
                        for y in range(right, (b + 1) * right + 1):
                            bulk = s - 1 - i - d + x * y
                            if s == 4:
                                assert x + y + 3 * bulk <= 9
                            else:
                                assert i + x + y <= 8 and bulk <= 4
                            cases += 1
    return cases

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this check.")
    print('Contracted subsets checked:',sum(check(k) for k in range(8,65)))
    print('Cycle cases checked:', cycle_bounds(4) + cycle_bounds(5))
