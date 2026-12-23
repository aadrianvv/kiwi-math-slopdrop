#!/usr/bin/env python3
"""Variant and negative controls.  Variant: members ordered by INCREASING a(I) must also work, and then every pair with D nonempty has no tie at the later member
(REPORT.md, simplification).  Controls: no bending, one changed table entry, and g without its cube part must all fail."""
import build as b, traceback, sys
src = open(b.__file__, encoding='utf-8').read()
def attempt(name, edit, args=(1, 0, 2, 0)):
    s = src
    for x, y in edit: assert s.count(x) >= 1; s = s.replace(x, y)
    ns = {'__name__': 'ctl', '__file__': b.__file__}; exec(compile(s, 'ctl', 'exec'), ns)
    try: ns['run'](ns['Seven'](), *args); print(name, ': PASSED')
    except AssertionError: print(name, ': fails at:', s.split('\n')[traceback.extract_tb(sys.exc_info()[2])[-1].lineno-1].strip()[:110])
attempt('control, no bending', [('t*t*Q(w[i][c])/2', '0'), ('v[i][c]+t*w[i][c]', 'v[i][c]')])
attempt('control, one entry of f_56', [("def dot(a, b)", "F[5, 6] = (-63, -61, 123, -123)\ndef dot(a, b)")])
attempt('control, g without cube part', [("h[N*r+e] = Q(1 if y[e] == 0 else -1)", "pass")])
inc = [('key=lambda z: -z[0]', 'key=lambda z: z[0]'), ('; assert len(x) >= len(y)', ''),
       ('ties += len(T)', 'ties += len(T); assert not (T and fr[i][0] != fr[j][0])')]
attempt('variant, increasing order, r=1', inc); attempt('variant, increasing order, r=2', inc, (2, 2, 3, 0))
