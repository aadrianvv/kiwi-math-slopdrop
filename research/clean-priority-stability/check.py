#!/usr/bin/env python3
"""Finite diagnostics for the clean-priority construction. Not a proof by simulation.

Run: python3 check.py
Builds genuine static networks for a halting and a looping counter program, checks
the nominal loads and routes with exact rational arithmetic, simulates their
integer-time queue events, and compares every frame with an independent command
schedule based on the turn lemma. Also tests the clock conversion on a prefix.
No queues are sampled to control the event simulator.
"""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from heapq import heapify, heappop, heappush


@dataclass
class JobClass:
    station: int
    priority: int
    service: int
    dest: int = -1
    period: int = 0
    delay: int = 0
    initial: int = 0


class Network:
    def __init__(self):
        self.jobs = []
        self.stations = []

    def server(self):
        self.stations.append([])
        return len(self.stations) - 1

    def cls(self, station, priority=0, service=1, initial=0):
        i = len(self.jobs)
        self.jobs.append(JobClass(station, priority, service, initial=initial))
        self.stations[station].append(i)
        return i

    def route(self, src, dst):
        assert self.jobs[src].dest == -1
        self.jobs[src].dest = dst

    def check(self):
        n = len(self.jobs)
        indeg = [0] * n
        for i in self.jobs:
            assert i.service > 0 and i.initial >= 0
            if i.period:
                assert i.period > 0 and i.delay > 0
            if i.dest >= 0:
                indeg[i.dest] += 1
        ready = [i for i in range(n) if not indeg[i]]
        load = [Fraction(0)] * len(self.stations)
        rates = [Fraction(1, i.period) if i.period else Fraction(0) for i in self.jobs]
        for i in ready:
            c = self.jobs[i]
            load[c.station] += c.service * rates[i]
            if c.dest >= 0:
                rates[c.dest] += rates[i]
                indeg[c.dest] -= 1
                if not indeg[c.dest]:
                    ready.append(c.dest)
        assert len(ready) == n and max(load) < 1
        for queue in self.stations:
            queue.sort(key=lambda i: self.jobs[i].priority)
            assert len(queue) == len(set(self.jobs[i].priority for i in queue))
        return max(load)


@dataclass
class Wire:
    src: int
    base: int


class Compiler(Network):
    def __init__(self, program):
        super().__init__()
        self.sources = []
        self.feedback = []
        self.local = {}
        self.high = {}
        self.station = {}
        self.guard = {}
        self.barrier = {}
        self.program = program
        self.build()

    def periodic(self, s, phase, pri=1, first=0, stride=1):
        i = self.cls(s, pri)
        self.sources.append((i, first, stride, phase))
        return i

    def wait(self, x, phase):
        if x.base == phase:
            return x
        assert x.base < phase
        # A private, one-job-per-frame wire; duration < T-1. Data streams
        # carrying multiple locals per frame use unit stages instead.
        i = self.cls(self.server(), service=phase - x.base)
        self.route(x.src, i)
        return Wire(i, phase)

    def neg(self, x):
        s = self.server()
        i = self.cls(s)
        self.route(x.src, i)
        out = self.periodic(s, x.base)
        x.src, x.base = i, x.base + 1   # original signal still available
        return Wire(out, x.base)

    def copy(self, x):
        return self.neg(self.neg(x))

    def pair_or(self, a, b):
        # Inputs must be disposable copies, not reused after this call.
        t = max(a.base, b.base)
        s = self.server()
        for pri, x in enumerate((a, b)):
            self.route(self.wait(x, t).src, self.cls(s, pri))
        p = self.periodic(s, t, 2)
        s2 = self.server()
        self.route(p, self.cls(s2))
        return Wire(self.periodic(s2, t + 1), t + 2)

    def both(self, a, b):
        return self.neg(self.pair_or(self.neg(a), self.neg(b)))

    def some(self, terms):
        if not terms:
            return Wire(self.periodic(self.server(), 5), 5)  # false at base 5
        result = self.copy(terms[0])
        for x in terms[1:]:
            result = self.pair_or(result, self.copy(x))
        return result

    def register(self):
        s = self.server()
        recv = self.cls(s)
        p = self.periodic(s, 3)
        bit = self.neg(Wire(p, 4))
        self.feedback.append(recv)
        return bit

    def build(self):
        hit = []
        for i in range(3):
            sense = []
            for j in (0, 1):
                side = i, j
                s = self.server()
                self.station[side] = s
                self.barrier[side] = self.cls(s, 0)  # patched once W,T known
                g = self.periodic(s, 1, 1)
                self.guard[side] = g
                self.high[side] = self.cls(s, 2)
                self.local[side] = self.cls(s, 3, initial=(1, 5)[j])
                tap = self.server()
                self.route(g, self.cls(tap))
                sense.append(Wire(self.periodic(tap, 2), 3))
            hit.append(self.neg(self.pair_or(*sense)))

        # One-hot transducer. Zero bits encode the single boot step.
        labels = []
        for pc, ins in enumerate(self.program):
            labels.append(('C', pc))
            if ins[0] != 'halt':
                labels.append(('A', pc))
            if ins[0] == 'dec':
                labels.append(('Z', pc))
        state = {k: self.register() for k in labels}
        orient = [self.register() for _ in hit]
        timer = [self.register() for _ in range(10)]
        boot = self.neg(self.some(list(state.values())))
        incoming = defaultdict(list)
        incoming['C', 0].append(boot)
        inc, dec = [[] for _ in hit], [[] for _ in hit]
        start_test = []
        for pc, ins in enumerate(self.program):
            c = state['C', pc]
            if ins[0] == 'halt':
                incoming['C', pc].append(c)
                continue
            active = state['A', pc]
            i = ins[1]
            tick = self.both(c, hit[2])
            inc[2].append(tick)
            incoming['C', pc].append(self.both(c, self.neg(hit[2])))
            incoming['A', pc].append(tick)
            incoming['A', pc].append(self.both(active, self.neg(hit[i])))
            act = self.both(active, hit[i])
            if ins[0] == 'inc':
                inc[i].append(act)
                incoming['C', ins[2]].append(act)
            else:
                start_test.append(act)
                z = state['Z', pc]
                incoming['Z', pc].extend((act, self.both(z, self.neg(hit[i]))))
                probe = self.both(z, hit[i])
                down = self.both(probe, self.neg(timer[-1]))
                dec[i].append(down)
                incoming['C', ins[2]].append(self.both(probe, timer[-1]))
                incoming['C', ins[3]].append(down)
        next_state = [self.some(incoming[k]) for k in labels]
        for o, turn in zip(orient, hit):
            next_state.append(self.some([self.both(o, self.neg(turn)),
                                         self.both(self.neg(o), turn)]))
        next_state += [self.some(start_test)] + [self.copy(t) for t in timer[:-1]]
        samplers = []
        for i in range(3):
            up, down = self.some(inc[i]), self.some(dec[i])
            for j in (0, 1):
                small = orient[i] if j else self.neg(orient[i])
                for d in (0, 2):
                    mod = self.server()
                    early = self.cls(mod, 0)
                    late = self.cls(mod, 1)
                    packet = self.periodic(mod, 0, 2, d, 4)
                    self.route(packet, self.local[i, j])
                    samplers.append((d, self.both(down, small), early, 2))
                    samplers.append((d+2, self.neg(self.both(up, small)), late, 1))
        self.K = max([10] + [x.base for x in next_state]
                     + [x.base + 1 for _, x, _, _ in samplers])
        self.W = self.K + 10
        self.T = 3 * self.W + 10
        assert len(next_state) == len(self.feedback)
        for x, recv in zip(next_state, self.feedback):
            assert 5 <= x.base <= self.K
            self.route(self.wait(x, self.T + 3).src, recv)
        for d, x, blocker, length in samplers:
            s = self.server()
            self.route(self.wait(x, self.K - 1).src, self.cls(s))
            self.route(self.periodic(s, self.K - 1, 1, d, 4), blocker)
            self.jobs[blocker].service = length * self.T
        for side in self.local:
            b = self.barrier[side]
            self.jobs[b].service = self.T - self.W - 1
            self.sources.append((b, 0, 1, self.W + 1))
            self.jobs[self.high[side]].service = self.W
            src = self.local[side]
            for _ in range(self.W + 1):
                new = self.cls(self.server())
                self.route(src, new)
                src = new
            self.route(src, self.high[side[0], 1 - side[1]])
        for i, first, stride, phase in self.sources:
            self.jobs[i].period = stride * self.T
            self.jobs[i].delay = first * self.T + (phase or self.K)


def convert(net):
    """Section 8. Retain old class indices for comparing every data start."""
    new = Network()
    for _ in net.stations:
        new.server()
    for c in net.jobs:
        i = new.cls(c.station, c.priority + 1, 2 * c.service, c.initial)
        if c.period:
            new.jobs[i].period = 4 * c.period
            new.jobs[i].delay = 4 * c.delay - 1
    for i, c in enumerate(net.jobs):
        if c.dest >= 0:
            w = new.cls(new.server(), service=2 * c.service - 1)
            new.route(i, w)
            new.route(w, c.dest)
    for s in range(len(net.stations)):
        c = new.jobs[new.cls(s, 0, 2)]
        c.period, c.delay = 4, 2
    return new


def simulate(net, until, observe=None, scaled_prefix=None):
    """No active control: all arrivals, durations, destinations and priorities fixed."""
    jobs, stations = net.jobs, net.stations
    q = [j.initial for j in jobs]
    busy = [-1] * len(stations)
    events = [(j.delay, 1, i) for i, j in enumerate(jobs) if j.period]
    events.append((0, 2, -1))
    heapify(events)
    cnt = 0
    while events and events[0][0] < until:
        now = events[0][0]
        dispatch = set()
        arriving = defaultdict(int)
        while events and events[0][0] == now:
            _, kind, i = heappop(events)
            if kind == 2:
                dispatch.update(jobs[a].station for a, n in enumerate(q) if n)
                continue
            c = jobs[i]
            if kind == 0:
                assert busy[c.station] == i
                busy[c.station] = -1
                dispatch.add(c.station)
                i = c.dest
            else:
                heappush(events, (now + c.period, 1, i))
            if i >= 0:
                q[i] += 1
                arriving[jobs[i].station] += 1
                dispatch.add(jobs[i].station)
        if scaled_prefix is not None:
            # No simultaneous arrivals can awaken an idle server.
            for s, amount in arriving.items():
                if busy[s] == -1:
                    assert amount == 1
        if observe is not None:
            observe(now, q, busy)
        for s in sorted(dispatch):
            if busy[s] == -1:
                for i in stations[s]:
                    if q[i]:
                        q[i] -= 1
                        busy[s] = i
                        heappush(events, (now + jobs[i].service, 0, i))
                        cnt += 1
                        yield now, i
                        break
    assert cnt


def reference(program, frames):
    """Controller on logical values, not implementing station recursion (1)."""
    turn, value, side = [0]*3, [0]*3, [0]*3
    mode, pc, probe = 'boot', 0, -1
    snapshots, log = {}, []
    for n in range(frames):
        request = [0]*3
        hit = [t == n for t in turn]
        ins = program[pc]
        if mode == 'boot':
            mode = 'C'
        elif ins[0] != 'halt':
            i = ins[1]
            if mode == 'C' and hit[2]:
                request[2] = 1
                mode = 'A'
            elif mode == 'A' and hit[i]:
                if ins[0] == 'inc':
                    request[i] = 1
                    mode, pc = 'C', ins[2]
                else:
                    probe, mode = n, 'Z'
            elif mode == 'Z' and hit[i]:
                assert (n-probe == 10) == (value[i] == 0)
                if value[i] == 0:
                    pc = ins[2]
                else:
                    request[i] = -1
                    pc = ins[3]
                mode = 'C'
        for i in range(3):
            if hit[i]:
                snapshots[n, i] = value[i] + 5, side[i]
                if request[i]:
                    log.append((n, i, side[i], request[i]))
                turn[i] = n + 2 * (5 + value[i])
                value[i] += request[i]
                assert value[i] >= 0
                side[i] ^= 1
    return snapshots, log, value, program[pc][0] == 'halt'


def replay(loop):
    # inc A; if A>0 dec A else error; inc B; if A=0 continue;
    # if B>0 dec B else error; if B=0 halt or repeat. Error loops.
    program = [('inc', 0, 1), ('dec', 0, 5, 2), ('inc', 1, 3),
               ('dec', 0, 4, 5), ('dec', 1, 5, 6), ('inc', 0, 5),
               ('dec', 1, 0 if loop else 7, 5), ('halt',)]
    net = Compiler(program)
    rho = net.check()
    frames = 700
    turns, actions, values, halted = reference(program, frames)
    assert halted != loop and (loop or values == [0, 0, 6])
    deposits = {(n, i, j): int(n > 0 and n % 2 == 0)
                for n in range(frames+2) for i in range(3) for j in (0, 1)}
    for n, i, j, change in actions:
        deposits[n, i, j] -= change
        deposits[n + (1 if change > 0 else 2), i, j] += change
    data = {i: (a, b) for (a, b), i in net.local.items()}
    prev, actual = {}, defaultdict(int)
    checked = 0

    def observe(now, q, busy):
        nonlocal checked
        n, phase = divmod(now, net.T)
        if phase:
            return
        assert n == checked
        checked += 1
        for i in range(3):
            h = tuple(q[net.high[i,j]] for j in (0,1))
            l = tuple(q[net.local[i,j]] for j in (0,1))
            assert all(busy[net.station[i,j]] == -1 for j in (0,1))
            assert (h == (0,0)) == ((n,i) in turns), (n, i, h, l)
            if (n,i) in turns:
                b, s = turns[n,i]
                assert (l[s], l[1-s]) == ((1,b) if n == 0 else (0,b-1))
            if i in prev:
                assert prev[i] == (h,l), (n, i, prev[i], h, l)
            x = [0 if h[j] else min(net.W,l[j]+deposits[n,i,j]) for j in (0,1)]
            prev[i] = (tuple(max(h[j]-1,0)+x[1-j] for j in (0,1)),
                       tuple(l[j]+deposits[n,i,j]-x[j] for j in (0,1)))

    # Count actual modulator completions directly from their service starts.
    packets = {idx: data[job.dest] for idx, job in enumerate(net.jobs) if job.dest in data}
    prefix = 12 * net.T
    starts = []
    for t, i in simulate(net, frames * net.T, observe):
        if t < prefix:
            starts.append((4*t, i))
        if i in packets:
            n, phase = divmod(t+1, net.T)
            assert phase == net.K + 1
            a, b = packets[i]
            actual[n,a,b] += 1
    assert checked == frames
    assert all(actual[k] == count for k, count in deposits.items() if k[0] < frames)
    if not loop:
        phys = convert(net)
        rho2 = phys.check()
        observed = [(t,i) for t,i in simulate(phys, 4*prefix, scaled_prefix=True)
                    if i < len(net.jobs)]
        assert observed == starts
        print('Converted network:', len(phys.stations), 'stations;', len(starts),
              'matched scaled data starts; max load', rho2)
    print('Loop' if loop else 'Halt', 'frames', frames, 'stations', len(net.stations),
          'classes', len(net.jobs), 'max load', rho, 'K,W,T', (net.K,net.W,net.T),
          'turns', len(turns), 'nonzero commands', len(actions), 'logical registers', values)


if __name__ == '__main__':
    replay(False)
    replay(True)

