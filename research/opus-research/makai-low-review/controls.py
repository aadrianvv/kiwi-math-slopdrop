#!/usr/bin/env python3
"""Negative controls: the construction must fail if (1) members are ordered by increasing a(I), (2) the bending vectors w_i are 0, (3) one table entry is changed."""
import build as b, traceback, sys
src = open(b.__file__, encoding='utf-8').read()
def attempt(name, edit, args=(1, 0, 2, 0)):
    s = src
    for x, y in edit: assert s.count(x) >= 1; s = s.replace(x, y)
    ns = {'__name__': 'ctl', '__file__': b.__file__}; exec(compile(s, 'ctl', 'exec'), ns)
    try: ns['run'](ns['Seven'](), *args); print(name, ': NOT DETECTED')
    except AssertionError: print(name, ': fails as it should at:', s.split('\n')[traceback.extract_tb(sys.exc_info()[2])[-1].lineno-1].strip()[:110])
attempt('increasing order', [('key=lambda z: -z[0]', 'key=lambda z: z[0]'), ('; assert len(x) >= len(y)', ''), ('ε', 'ε')] if 'ε' in src else [('key=lambda z: -z[0]', 'key=lambda z: z[0]'), ('; assert len(x) >= len(y)', '')])
attempt('no bending', [('t*t*Q(w[i][c])/2', '0'), ('v[i][c]+t*w[i][c]', 'v[i][c]')])
attempt('one entry of f_56', [("def dot(a, b)", "F[5, 6] = (-63, -61, 123, -123)\ndef dot(a, b)")])
