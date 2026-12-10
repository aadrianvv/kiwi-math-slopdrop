"""Exact ranks for the paving-deletion novelty witness."""
from itertools import combinations
E = frozenset(range(8))
H = [frozenset(x) for x in ((0,1,2,3),(0,1,4,5),(0,1,6,7),(2,3,4,5),(2,3,6,7))]
A = frozenset((0,1))
e = 8
def rank_D(S):
    S = frozenset(S)
    return 3 if S in H else min(4,len(S))
def rank_M(S):
    S = frozenset(S)
    if e not in S: return rank_D(S)
    S = S-{e}
    return min(rank_D(S)+1,rank_D(S|A))
def rank_K(S):
    return rank_M(frozenset(S)|{e})-1
def all_subsets(S):
    for k in range(len(S)+1):
        for X in combinations(sorted(S),k): yield frozenset(X)
def connected(S,r):
    return all(r(X)+r(S-X)>r(S) for X in all_subsets(S) if X and X!=S)
def cyclic_flat(S):
    return all(rank_M(S|{i})>rank_M(S) for i in E|{e} if i not in S) and all(rank_M(S-{i})==rank_M(S) for i in S)
assert connected(E,rank_D) and connected(E,rank_K)
assert all(rank_D(S)==len(S) for S in all_subsets(E) if len(S)<=3)
assert cyclic_flat(A|{e}) and cyclic_flat(H[0]|{e}) and (A|{e}) < (H[0]|{e}) < (E|{e})
assert connected(E|{e}, rank_M)
print('Vámos principal extension: paving deletion; connected contraction; nested proper cyclic flats.')
E9=E|{e}
def rank_dual(S):
    return len(S)-rank_M(E9)+rank_M(E9-frozenset(S))
def first_bad_flat(rank):
    for F in all_subsets(E9):
        if not F or F==E9: continue
        if not all(rank(F|{i})>rank(F) for i in E9-F): continue
        if not connected(E9-F,lambda S:rank(S|F)-rank(F)): return tuple(sorted(F))
    return None
print('Disconnected proper-flat contraction witnesses, primal and dual:', first_bad_flat(rank_M),first_bad_flat(rank_dual))
