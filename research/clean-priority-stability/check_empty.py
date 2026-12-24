#!/usr/bin/env python3
"""Finite diagnostics for EMPTY-START.md. Run python3 check_empty.py next to check.py.

Uses the same class-level queue event engine as check.py, including its clock
conversion. Rebuilds the controller to start with three genuinely empty pairs
and to load an input from one periodic stream. For three different inputs the
halting test network must be identical except for that period. This is not a
proof by simulation and the small programs are not universal machines.
"""
from collections import defaultdict
from dataclasses import replace
from check import Compiler as BaseCompiler, Wire, convert, simulate


class Compiler(BaseCompiler):
    def __init__(self, program, load_input):
        self.load_input = load_input
        self.empty = True
        super().__init__(program)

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
                self.local[side] = self.cls(s, 3, initial=0 if self.empty else (1, 5)[j])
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
        if self.empty:
            # These bits become 1 at frames 1, ..., 22 and stay 1.
            elapsed = [self.register() for _ in range(22)]
            # A single extra periodic competitor, at frame 0 and then tau_N.
            src = self.server()
            m = self.load_input
            self.marker = self.periodic(src, 3, 0, 0, 22 + m*m + 9*m)
            marker = self.neg(Wire(self.periodic(src, 3), 4))
            release = self.both(marker, elapsed[21])
            incoming['C', 0].append(self.both(boot, release))
        else:
            incoming['C', 0].append(boot)
        inc, dec = [[] for _ in hit], [[] for _ in hit]
        if self.empty:
            for i in range(3):
                # Ignore frames 0,1; all three increment through frame 14.
                # Only the first keeps loading thereafter until marker.
                cutoff = marker if i == 0 else elapsed[21]
                permit = self.both(self.both(boot, elapsed[1]), self.neg(cutoff))
                inc[i].append(self.both(permit, hit[i]))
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
        if self.empty:
            one = Wire(self.periodic(self.server(), 4), 5)
            next_state += [one] + [self.copy(t) for t in elapsed[:-1]]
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
                    samplers.append(((d+2)%4 if self.empty else d+2, self.neg(self.both(up, small)), late, 1))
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

def reference(program, frames, load_input=None):
    """Controller on logical values, not implementing station recursion (1)."""
    turn, value, side = [0]*3, [0]*3, [0]*3
    if load_input is not None:
        turn, value = [2]*3, [-4]*3
        release = 22 + load_input**2 + 9 * load_input
    mode, pc, probe = 'boot', 0, -1
    snapshots, log = {}, []
    for n in range(frames):
        request = [0]*3
        hit = [t == n for t in turn]
        ins = program[pc]
        if mode == 'boot':
            if load_input is None or n == release:
                if load_input is not None:
                    assert value == [load_input,0,0] and hit[0]
                mode = 'C'
            else:
                for i in range(3):
                    if hit[i] and (i == 0 or n < 22):
                        request[i] = 1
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
                assert value[i] >= (-4 if n < 22 and load_input is not None else 0)
                side[i] ^= 1
    return snapshots, log, value, program[pc][0] == 'halt'


def replay(loop, load_input=None):
    # inc A; if A>0 dec A else error; inc B; if A=0 continue;
    # if B>0 dec B else error; if B=0 halt or repeat. Error loops.
    program = [('inc', 0, 1), ('dec', 0, 5, 2), ('inc', 1, 3),
               ('dec', 0, 4, 5), ('dec', 1, 5, 6), ('inc', 0, 5),
               ('dec', 1, 0 if loop else 7, 5), ('halt',)]
    if load_input is not None:
        # Clear the loaded value before running the test program.
        program = [('dec',0,1,0)] + [
            (op[0],op[1],*(x+1 for x in op[2:])) if len(op)>1 else op
            for op in program]
    net = Compiler(program, load_input)
    if load_input is not None:
        assert all(not c.initial and (not c.period or 0<c.delay<c.period) for c in net.jobs)
    rho = net.check()
    frames = 700
    turns, actions, values, halted = reference(program, frames, load_input)
    ticks = 6 if load_input is None else 7 + load_input
    assert halted != loop and (loop or values == [0, 0, ticks])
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
            if load_input is not None and n < 2:
                assert h == l == (0,0)
            else:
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
    prefix = (12 if load_input is None else 36) * net.T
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
    if not loop and load_input == 1:
        phys = convert(net)
        rho2 = phys.check()
        observed = [(t,i) for t,i in simulate(phys, 4*prefix, scaled_prefix=True)
                    if i < len(net.jobs)]
        assert observed == starts
        print('Converted network:', len(phys.stations), 'stations;', len(starts),
              'matched scaled data starts; max load', rho2)
    print('Loop' if loop else 'Halt', 'empty input', load_input, 'frames', frames, 'stations', len(net.stations),
          'classes', len(net.jobs), 'max load', rho, 'K,W,T', (net.K,net.W,net.T),
          'turns', len(turns), 'nonzero commands', len(actions), 'logical registers', values)

    fixed = [replace(c) for c in net.jobs]
    period = fixed[net.marker].period
    assert period == net.T * (22 + load_input**2 + 9*load_input)
    fixed[net.marker].period = 0
    return fixed


if __name__ == '__main__':
    baseline = replay(False, 0)
    for n in (1, 4):
        other = replay(False, n)
        assert other == baseline
    replay(True, 1)

