#!/usr/bin/env python3
"""Replay the FIFO proof's crossed memory under randomized simultaneous-event order.

The externally selected deposits are specified from the abstract phase law.
This independently replays the memory, not the finite Boolean controller.
"""
from collections import Counter, deque
from heapq import heappop, heappush
from random import Random

FRAME = 64
A, B = 0, 1
# Each event stores a data kind and the ultimate side of a deposit.
# first -> delay -> second -> high -> exit.
def replay(seed, phases=70):
    rng = Random(seed)
    plan = []
    time = 0
    sizes = [4, 4]
    prior = [{A: 4, B: 4}]
    last_changed = False
    for k in range(phases):
        side = k % 2
        span = sizes[-1]
        delta = 0
        if not last_changed and span == sizes[-2]:
            delta = rng.choice([0, 1] + ([-1] if span > 4 else []))
        deposits = {A: set(range(time, time+span)), B: set(range(time, time+span))}
        optional = {A: set(), B: set()}
        for i in [A, B]:
            change = delta * (1 if i == side else 2)
            if change > 0:
                optional[i].update([j for j in range(time,time+span) if not j % 2][:change])
            if change < 0:
                deposits[i].difference_update(range(time,time-change))
        d = {i: len(deposits[i])+len(optional[i]) for i in [A,B]}
        next_size, remainder = divmod(prior[-1][1-side]+d[1-side], 2)
        assert not remainder and next_size >= 4
        plan.append((time, side, span, deposits, optional))
        time += span
        sizes.append(next_size)
        prior.append(d)
        last_changed = bool(delta)

    q = [deque() for _ in range(5)]
    # Delay for each side at stations 2 and 3, starter at station 4.
    durations = {'first':0,'delay':1,'second':0,'high':32,'starter':4}
    owner = {'first':lambda i:i,'delay':lambda i:2+i,'second':lambda i:1-i,
             'high':lambda i:i,'starter':lambda i:4}
    nxt = {'first':'delay','delay':'second','second':'high','high':None,
           'starter':'second'}
    agenda = []
    occupied = [False]*5
    def add(t, kind, i, complete):
        station = owner[kind](i)
        heappush(agenda,(t,rng.random(),station,kind,i,complete))
    def start(t, j):
        if q[j] and not occupied[j]:
            kind,i = q[j].popleft()
            if kind=='high':
                starts.append((t,i))
            occupied[j] = True
            add(t+durations[kind],kind,i,True)
    starts = []
    q[0].extend([('high', A)]*8)
    q[4].extend([('starter', B)]*4)
    for j in [0,4]:
        start(0,j)
    for _, _, _, deposits, optional in plan:
        for i in [A,B]:
            for n in deposits[i]:
                add(FRAME*n+32,'first',i,False)
            for n in optional[i]:
                add(FRAME*n+48,'first',i,False)
    while agenda and agenda[0][0] < FRAME*time:
        t, _, j, kind, i, complete = heappop(agenda)
        if complete:
            occupied[j]=False
            if nxt[kind] is not None:
                add(t,nxt[kind],i,False)
            start(t,j)
        else:
            q[j].append((kind,i))
            start(t,j)
    expected = [(FRAME*n+32*h, i) for n,i,B_k,_,_ in plan for h in range(2*B_k)]
    assert starts == expected
    return len(starts)

if __name__ == '__main__':
    runs=100
    print(sum(map(replay,range(runs))), 'half-frame high starts matched across', runs, 'randomized event orders')
