"""Direct certificates: sum(dims)+1 points at pairwise distance 1 in E^{d_1}+...+E^{d_k} (l_1 sum).
usage: python certify_direct.py planes      -> the list needed for Theorem C   (E^2 + E^a + E^b and E^1 + E^1 + E^a + E^b)
       python certify_direct.py line        -> E^1 + E^a + E^a, 3 <= a <= 7
       python certify_direct.py triples S   -> all 3 <= a <= b <= c with a+b+c <= S (extra information)
       python certify_direct.py extras      -> sets with more than d+1 points (section 9)
       python certify_direct.py list "[(..),(..)]" [extra]     (extra = points beyond sum+1)"""
import sys
from kraw import *
def run(dims, extra=0, seeds=3, tries=8):
    N = sum(dims) + 1 + extra
    for s in range(seeds):
        X = search(dims, N, [None] * len(dims), seed=s, tries=tries)
        if X is None: continue
        if certify(X, dims, [None] * len(dims))[0]:
            print(dims, 'N', N, 'certified', flush=True); return True
    print(dims, 'N', N, 'NOT CERTIFIED', flush=True); return False
if __name__ == '__main__':
    mode = sys.argv[1]; extra = 0
    if mode == 'planes':
        L = [(2, a, b) for a in range(2, 12) for b in (a, a + 1)] + [(1, 1, a, b) for a in range(3, 12) for b in (a, a + 1)]
    elif mode == 'line': L = [(1, a, a) for a in range(3, 8)]                  # needed for E^1 + E^a + E^a
    elif mode == 'triples':
        S = int(sys.argv[2]); L = sorted([(a, b, c) for a in range(3, S) for b in range(a, S) for c in range(b, S) if a + b + c <= S], key=sum)
    elif mode == 'extras':                                                         # more than sum+1 points, section 9
        L = [((1, b), 1) for b in (2, 3, 4)] + [((2, b), 1) for b in (2, 3, 4)] + [((a, a), 1) for a in (3, 4, 5, 6, 8)] + \
            [((2, 2, 2), 3), ((3, 3, 3), 3), ((4, 4, 4), 3), ((5, 5, 5), 4)]
        r = [run(x, e, seeds=6, tries=10) for x, e in L]; print('ALL CERTIFIED' if all(r) else 'FAILURE'); sys.exit()
    else: L = eval(sys.argv[2]); extra = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    r = [run(x, extra) for x in L]; print(len(r), 'cases;', 'ALL CERTIFIED' if all(r) else 'FAILURES: %s' % [x for x, q in zip(L, r) if not q])
