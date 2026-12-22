#!/usr/bin/env python3
"""Compares verify.cpp with exactcheck.py on a damaged certificate.
usage: mutate.py CERT GEOMS VERIFY_ALL   (VERIFY_ALL = verify.cpp compiled with the limit on printed
failures removed).  3000 lines are damaged.  verify must reject every damaged line for which
exactcheck finds an error or a different geometry; also checks the factorisations used."""
import random, subprocess, sys, collections
from flint import fmpz_poly
from exactcheck import parse, analyse, quartic, Bad, PAIRS
L = open(sys.argv[1]).read().split('\n')[:-1]; G = [int(x) for x in open(sys.argv[2])]
random.seed(11); S = random.sample(range(len(L)), 3000); kind = {}
nf = 0
for k in S[:1500]:
    q = [quartic(c) for c in parse(L[k])[1]]
    for i, j in PAIRS:
        d = fmpz_poly([x-y for x, y in zip(q[i], q[j])]); u, fs = d.factor()
        r = fmpz_poly([u])
        for p, e in fs: r *= p**e
        assert r == d; nf += 1
print('factorisations multiplied back correctly:', nf)
for n, k in enumerate(S):
    v = [int(x) for x in L[k].split()]; i = random.randrange(25); a, b = random.sample(range(5), 2)
    t = ['+-1', '+-20', 'sign', 'swap', 'zero', 'copy'][n % 6]; kind[k] = t
    if t == '+-1': v[i] += random.choice([-1, 1])
    if t == '+-20': v[i] += random.choice([-20, 20])
    if t == 'sign': v[i] = -v[i] or 1
    if t == 'swap': v[5*a:5*a+5], v[5*b:5*b+5] = v[5*b:5*b+5], v[5*a:5*a+5]
    if t == 'zero': v[5*a:5*a+5] = [0]*5
    if t == 'copy': v[5*a:5*a+5] = v[5*b:5*b+5]
    L[k] = ' '.join(map(str, v))
out = subprocess.run([sys.argv[3]], input='\n'.join(L)+'\n', capture_output=True, text=True).stdout
rej = {int(l.split()[1]) for l in out.split('\n') if l.startswith('FAILED')}
print(out.split('\n')[-3])
undamaged = rej - {G[k] for k in S}
tab = collections.Counter()
for k in S:
    try: ok = analyse(parse(L[k])[1]) == G[k]
    except Bad: ok = False
    tab[kind[k], 'exactcheck '+('ok' if ok else 'reject'), 'verify '+('reject' if G[k] in rej else 'ok')] += 1
for x in sorted(tab): print(*x, tab[x])
print('undamaged lines rejected by verify:', len(undamaged))
print('WRONGLY ACCEPTED by verify:', sum(c for x, c in tab.items() if x[1].endswith('reject') and x[2].endswith('ok')))
