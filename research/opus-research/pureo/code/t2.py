import sys, random, time
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from spaces import *
from dprime import *
rng = random.Random(2)
cnt = 0; t0 = time.time()
tests = []
for p in (2, 3, 5, 7):
    n, L = pg2(p); check_space(n, L); tests.append(('PG', p, n, L))
    # affine plane: delete a line
    line = sorted(L[0]); rest = [x for x in range(n) if x not in line]
    tests.append(('AG', p) + restrict(n, L, rest))
for p in (3, 5, 7):
    n, L = pg2(p)
    for r in range(60 if p < 7 else 25):
        k = rng.randint(4, n)
        sub = rng.sample(range(n), k)
        nn, LL = restrict(n, L, sub)
        if is_rank3(nn, LL):
            tests.append(('sub', p, nn, LL))
for r in range(400):
    m = rng.randint(4, 40)
    tests.append(('rand', m) + random_space(m, rng, tries=rng.randint(5, 80), maxlen=rng.randint(3, max(3, m // 2))))
for t in tests:
    n, LL = t[-2], t[-1]
    check_space(n, LL)
    full_check(n, [len(x) for x in LL]); cnt += 1
print("D' + Gamma verified on", cnt, "linear spaces", time.time() - t0)
