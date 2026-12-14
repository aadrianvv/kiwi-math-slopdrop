#!/usr/bin/env python3
"""Compare original first-stage starts before/after unit subdivision."""
from check import Network, convert, simulate
from check_empty import Compiler

nominal = Compiler([('dec', 0, 1, 0), ('halt',)], 1)
old = convert(nominal)
load = old.check()
new = Network()
for _ in old.stations:
    new.server()
head = []
for c in old.jobs:
    head.append(new.cls(c.station, c.priority))
    v = new.jobs[head[-1]]
    v.period, v.delay = c.period, c.delay
tail = []
rank = [-1] * len(new.stations)
for c, h in zip(old.jobs, head):
    p = h
    for _ in range(c.service - 1):
        q = new.cls(c.station, rank[c.station])
        rank[c.station] -= 1
        new.route(p, q)
        p = q
    tail.append(p)
for c, p in zip(old.jobs, tail):
    if c.dest >= 0:
        new.route(p, head[c.dest])
assert new.check() == load
head_map = {h: i for i, h in enumerate(head)}
until = 4 * 37 * nominal.T
old_starts = iter(simulate(old, until))
n_matched = 0
for t, i in simulate(new, until):
    if i in head_map:
        assert next(old_starts) == (t, head_map[i])
        n_matched += 1
assert next(old_starts, None) is None
print(f'{n_matched} original class starts match all-unit subdivision exactly; '
      f'{len(new.jobs)} unit classes; strict load {load}')
