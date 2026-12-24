"""Finite diagnostic for POSITIVE.md.  Run with python3 -B check_positive.py.

Independent FIFO queues in integer ticks (128 per frame), including all 127
stages of each delay. The finite control's logical decisions are evaluated
directly, not via a simulation of the NOR implementation. No phase recurrence
is used by the network or the admission rule. A separate expected-event oracle
compares every train arrival and service start and every indicator reading.
"""
from collections import defaultdict, deque
from heapq import heappop, heappush
from itertools import count

T = 128


def oracle(word):
    exp = defaultdict(list)
    ref = 0
    R = 16
    assert word[0] == word[-1] == 0
    for k, delta in enumerate(word):
        assert delta in (-1, 0, 1) and (not delta or word[k - 1] == 0)
        assert R >= 16
        side = k % 2
        for tag, (offset, length) in enumerate(((0, 2*T), (1, 5*T//2), (3-T, T//2))):
            for j in range(2*R if k or tag != 2 else 2*R-2):
                start = ref*T + offset if k else 0
                exp['in', side, tag].append(start + (3*j if k else 0))
                exp['out', side, tag].append(start + j*length)
        for frame in range(max(0, ref-1), ref+R-1):
            exp['pulse', side].append(frame)
        ref += 4*R + 1
        R += delta
    # The last slower station is still working at this horizon.
    for key in exp:
        if key[0] == 'out':
            exp[key] = [t for t in exp[key] if t < (ref-1)*T]
    return ref-1, exp


def network(word, end):
    # A job is a nonempty tuple of visits. A visit is (station, service).
    # The three high station types are main, slower and indicator, in order.
    lengths = [2*T, 5*T//2, T//2]
    obs = defaultdict(list)
    serial = count()
    events = []
    queues = defaultdict(deque)
    busy = set()
    lost = set()
    starts = 0
    markers = []
    previous = None
    pending = [0, 0]

    def tail(side, tag):
        pipe = tuple((('pipe', side, tag, j), 1) for j in range(127)) if tag < 2 else ()
        return pipe + (((tag, side), lengths[tag]),)

    def second(side, tag):
        return (((0, 1-side), 1),) + tail(side, tag)

    def push(t, action, data):
        heappush(events, (t, action, next(serial), data))

    def send(t, route):
        push(t, 1, route)

    def dispatch(t, station):
        nonlocal starts
        if station in busy or not queues[station]:
            return
        route = queues[station].popleft()
        (_, length), *later = route
        busy.add(station)
        starts += 1
        if not later and length > 1 and station[0] in (0, 1, 2):
            tag, side = station
            obs['out', side, tag].append(t)
        push(t + length, 0, (station, later))

    for tag in range(3):
        for _ in range(32 if tag < 2 else 30):
            send(0, (((tag, 0), lengths[tag]),))
        for _ in range(16):
            lead = ((('lead', tag), 2*tag),) if tag else ()
            send(0, ((('starter', tag), T//4),) + lead + second(1, tag))
    for frame in range(end):
        push(frame*T+8, 2, frame)
    while events:
        t, action, _, data = heappop(events)
        if t >= end*T:
            break
        if action == 0:
            station, later = data
            busy.remove(station)
            dispatch(t, station)
            if later:
                send(t, later)
        elif action == 1:
            station, length = data[0]
            if len(data) == 1 and length > 1 and station[0] in (0, 1, 2):
                tag, side = station
                obs['in', side, tag].append(t)
            queues[station].append(data)
            dispatch(t, station)
        else:
            frame = data
            lost.clear()
            for side in range(2):
                station = (2, side)
                if station in busy:
                    lost.add(side)
                    obs['pulse', side].append(frame)
                else:
                    send(t, ((station, 1),))
            assert len(lost) <= 1
            active = next(iter(lost), None)
            if active is not None and previous is None:
                assert pending == [0, 0]
                delta = word[len(markers)]
                markers.append((frame, active))
                pending[active] = delta
                pending[1-active] = 2*delta
            if active is None and previous is None:
                for side in range(2):
                    if frame % 3 == 0:
                        if pending[side] < 0:
                            pending[side] += 1
                            continue
                    elif frame % 24 == 1 and pending[side] > 0:
                        pending[side] -= 1
                    else:
                        continue
                    for tag in range(3):
                        send(frame*T + T//2 + 2*tag, (((1, side), 1),) + second(side, tag))
            previous = active
    assert len(markers) == len(word)
    return obs, starts


def run(word):
    end, exp = oracle(word)
    obs, starts = network(word, end)
    assert obs == exp
    print(len(word), 'phases;', end, 'frames;', starts, 'FIFO starts checked')


if __name__ == '__main__':
    run([0]*9)
    run([0] + [1, 0, -1, 0]*6)
    run([0, 1, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0]*3)
    run([0] + [1, 0]*20 + [-1, 0]*20)

