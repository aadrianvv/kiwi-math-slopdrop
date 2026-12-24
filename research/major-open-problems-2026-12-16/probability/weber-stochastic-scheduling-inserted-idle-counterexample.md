# Inserted idle time strictly improves Weber’s static stochastic flowtime problem

## 1. Scope and statement

Richard Weber’s [*Unsolved Problems in OR*, “The unimportance of inserted idle time in non-preemptive stochastic scheduling to minimize flow time on parallel machines”](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html), with dated commentary of October 23, 2011, asks whether immediately filling every free machine is optimal for the expected sum of completion times of a static batch on identical parallel machines. He specifically contemplates letting a just-freed machine wait for a completion on a different machine. His parenthetical uncertainty about whether a remembered earlier problem concerned exponential jobs is important: the result below answers the **displayed general-distribution statement**, not an exponential-only or stochastically ordered variant. [Weber–Varaiya–Walrand, J. Appl. Prob. 23 (1986), 841–847](https://www.statslab.cam.ac.uk/~rrw1/publications/Weber%20Varaiya%20Walrand%201986%20Scheduling%20jobs%20with%20stochastically%20ordered%20processing%20requirements%20to%20minimize%20expected%20flowtime.pdf) already established the positive shortest-expected-time result for stochastically ordered processing requirements. The distributions here are not stochastically ordered. No release-time, due-date, preemption or known-realization effect is used.

**Theorem.** There are eight independent, strictly positive, at-most-two-point processing times on three identical machines, all jobs ready at time zero, for which a nonpreemptive admissible policy strictly beats **every** work-conserving policy. It starts all three machines at time zero, inserts idle time only when its first job completes, then waits only until the next job completion. The policy uses only elapsed time and completion observations. Randomization does not improve the work-conserving lower bound.

Denote a job’s start time by \(S_j\) and duration by \(X_j\). It suffices to compare expected total start times, since every policy incurs the same additive term \(\sum_j\mathbb E X_j\) in expected total completion time. Write “work-conserving” for starting as many remaining jobs as possible immediately whenever one or more machines are free. We condition on an independent policy random seed when needed.

## 2. Five integer-duration jobs and their exact tables

There are five ordinary jobs, indexed \(0,\ldots,4\). Their independent \((\mathrm{low},\mathrm{high},\mathbb P(\mathrm{low}))\) data are
\[
 (16,500,66/100),\quad (24,5000,90/100),\quad
 (24,500,20/100),\quad (24,300,80/100),\quad (16,1000,80/100).
\]
Let \(F_m(A)\) be the optimal expected total start time for just these five jobs with \(m\) empty machines, forced to start the subset \(A\) of size \(m\) simultaneously at time zero, with work-conserving continuation. For a pair \(A\), put
\[
 C(A)=\tfrac1{10}F_2(A)+\tfrac9{10}\min_{T\supset A,\ |T|=3}F_3(T).
\]
This is the ideal cost of fixing a pair before learning whether a third machine is effectively available at the start, with probabilities \(1/10\) and \(9/10\), respectively. For a triple \(T\), let \(L(T)=\mathbb E\min_{i\in T}X_i\). The tables below contain exact terminating decimals and are reproduced by the rational recurrence and code in §6.

| Pair \(A\) | \(F_2(A)\) | \(C(A)\) | Triple \(T\) | \(F_3(T)\) | \(L(T)\) |
|---|---:|---:|---|---:|---:|
| 01 | 244.06912 | 70.357024 | 012 | 92.30048 | 31.6672 |
| 02 | 587.95872 | 141.866304 | 013 | 54.74496 | 20.5968 |
| 03 | 241.73216 | 70.569152 | 014 | 51.05568 | 19.7808 |
| 04 | 272.74976 | 73.225088 | 023 | 95.17408 | 33.7344 |
| 12 | 405.69440 | 107.509280 | 024 | 109.08832 | 42.4384 |
| 13 | 226.39904 | 70.127072 | 034 | 51.55104 | 20.2976 |
| 14 | 242.82176 | 70.232288 | 123 | 74.65280 | 28.4160 |
| 23 | 399.68608 | 107.156128 | 124 | 74.37760 | 25.2160 |
| 24 | 474.01920 | 114.341760 | 134 | 52.76352 | 18.7040 |
| 34 | 231.65504 | 69.561440 | 234 | 75.22240 | 26.4320 |

The unique optimizers of \(F_2,C,F_3\) are \(13,34,014\), respectively; their triple intersection is empty. Define
\[
 V=\tfrac12\min C+\tfrac1{20}\min F_2+\tfrac9{20}\min F_3
   =69.075728 .
\]
If one named ordinary job \(j\) must already have been committed, write
\[
 G(j)=\tfrac12\bigl[\min_{A\ni j}C(A)-\min C\bigr]
      +\tfrac1{20}\bigl[\min_{A\ni j}F_2(A)-\min F_2\bigr]
      +\tfrac9{20}\bigl[\min_{T\ni j}F_3(T)-\min F_3\bigr].
\]
The five exact \(G(j)\) are \(1.164448,\ 0.282816,\ 37.95656,\ 0.222912,\ 0.2628\). We also use \(\min_T(F_3(T)+L(T))=70.83648\).

Here is one elementary fact about the triple table that will be used after deleting nuisance jobs: **\(F_3(T)\) remains a lower bound even if arbitrary idling is allowed once \(T\) has started.** At the first ordinary completion, at most two jobs are still waiting. If two machines are free, start both. If one machine is free, let \(Y\) be the time until the next completion of another active ordinary job. Fix the history and a policy random seed, including any independent auxiliary randomness. Before that completion, a policy that would postpone starting a remaining job has a planned first start time \(s\) and identity \(J\) on the no-completion path. Start \(J\) immediately instead and start the other job after \(\min(X_J,Y)\). If \(Y\le s\), the original two starts both wait at least \(Y\). If \(Y>s\), the original job \(J\) waits \(s\), and the second waits at least \(\min(s+X_J,Y)\). In both cases the immediate policy has no larger sum of starts. The \(s=\infty\) case follows by any choice of \(J\). Thus the synchronous three-machine problem after a committed triple has work-conserving optimal continuation.

## 3. The three additional jobs and the policy that waits

Take \(\epsilon=10^{-4}\). Independently of everything else, add a deterministic job \(D=\epsilon/10\) and jobs \(R,S\) with durations
\[
 R=\begin{cases}2\epsilon&\text{with probability }9/10,\\ 10000&\text{with probability }1/10,\end{cases}
 \qquad
 S=\begin{cases}\epsilon&\text{with probability }1/2,\\ 3\epsilon&\text{with probability }1/2.\end{cases}
\]
These numbers are service times, not externally revealed timers: the scheduler sees their usual completion events only. The long \(R\) exceeds the sum of the largest five ordinary durations, \(7300\), plus all small durations. Whenever it occupies one machine from the initial short period, no later work-conserving continuation on the other two machines can last until it finishes.

Start \(D,R,S\) at zero. When \(D\) completes, leave its machine idle until the first of \(R,S\) completes. Then use the following branch policy.

* If \(S\) finishes at \(\epsilon\), start pair \(34\). At this instant the duration of \(R\) is not yet known; its probability of early completion is still \(9/10\). If \(R\) finishes at \(2\epsilon\), start job 0 (completing the initial triple \(034\)). Otherwise continue as on two machines, with pair \(34\).
* If \(R\) finishes at \(2\epsilon\) with \(S\) still running, start pair \(01\), then start job 4 when \(S\) finishes at \(3\epsilon\). This uses the optimal triple \(014\).
* If \(S\) finishes at \(3\epsilon\) with \(R\) still running, \(R\) is long. Start pair \(13\).

There is no scheduling action at a timeout. For the first branch, while the pair runs after the early finish of \(S\), if there is an early completion of \(R\) it precedes all ordinary completions. Otherwise the first later action is at an ordinary completion; the rule then knows \(R\) is long. In all branches all further choices occur at job completions and use the pertinent optimal continuation from §2 with the following tie convention.

In a two-machine branch the pair starts simultaneously, so the table policy is used exactly with a common shift of at most \(3\epsilon\). In a three-machine branch the initial triple starts with offsets in \([0,3\epsilon]\) rather than simultaneously. At its first physical completion, if two or more machines are free, start both waiting jobs. Otherwise let \(i\) be the completed job and \(t\) the integer part of the completion time. Choose the synchronous table action for the history in which \(i\) uniquely attains the first integer duration \(t\); if this history has probability zero, choose arbitrarily. If the underlying integer minimum is unique, this is exactly the table choice; every relevant next completion is shifted from the synchronous time by at most \(3\epsilon\), so the last waiting job’s start is also delayed by at most \(3\epsilon\). If the underlying minimum is tied, then physically at least two slots free by \(t+3\epsilon\) and both remaining jobs start by then, regardless of this first choice. The same upper bound relative to the synchronous policy follows. The three extra jobs start at zero. Thus this admissible policy has expected total start time at most
\[
 V+15\epsilon=69.077228. \tag{1}
\]

## 4. Rounding every work-conserving policy: information and capacity

We now prove the lower bound without imposing any restriction on the way a work-conserving policy uses the observed history. Fix a policy seed. A start occurs at zero or at the completion of some earlier job. Tracing the triggering completions backward expresses every such start as a sum of durations on a causal chain with no repeated job. All ordinary durations and the possible long \(R\) are integers. The total of all noninteger durations available on any such chain is at most \(5.1\epsilon<1\). Therefore small \(D,S\), and short \(R\) occupy zero time after flooring starts and completions to the integer epochs; every ordinary duration is unchanged. A long \(R\), if started in epoch zero, becomes a fixed blockage of one machine throughout the ordinary work. Flooring keeps nonoverlap of ordinary work on each machine and can only lower the objective.

**Information in the rounded comparison.** Condition on the relevant realization of the extra job times. At an integer epoch \(t\), reveal the ordinary completions in that epoch of jobs started in earlier epochs, as in the synchronous model. Knowing their previously simulated real start times and their integer completion epochs determines their physical completion times in this epoch. Jobs not completing in the epoch have no completion to announce within it. An ordinary job newly started within the epoch cannot finish within it. Thus the rounded process can simulate the original event and survival history inside each epoch, with information available no later than the synchronous decisions. The independent extra durations can be treated as fixed auxiliary data for this simulation. In particular the rounded choices are nonanticipative in the ordinary durations. When a pair is committed before \(R\)'s early-or-long status is known, we separately preserve that constraint in §5; conditioning for the simulation does not let the original choice learn the future.

If the short jobs are the only occupations to be deleted, the rounded process is work-conserving on the ordinary jobs: by the end of any epoch that freed an ordinary slot, any short job started there also finished there, and any still usable slot was filled immediately while ordinary jobs waited. The initial epoch likewise fills the usable ordinary slots. The same applies on the two usable machines if a long \(R\) is put in from the initial epoch, in the cases below. If a long \(R\) is started **after** the first ordinary completion, we use only feasibility of the rounded schedule on three machines and the arbitrary-idling lower bound for \(F_3\) after a committed triple. Thus neither artificial foresight at a split tie nor an assumed work-conservation after deleting a later long job enters the argument.

## 5. Exhaustion of initial work-conserving histories

The first three jobs other than \(D\) are started by time \(\epsilon/10\), before any completion of \(R,S\), or an ordinary job: if \(D\) starts initially it is immediately replaced on completion, otherwise all three non-\(D\) jobs start at zero. These first three choices use no random service information. If \(D\) is used later during the initial timer decisions, its duration is too small to reveal any extra timer outcome before the following commitment. Indeed, if both \(R,S\) were in these first three jobs, their starting offsets differ by at most \(\epsilon/10\), and their possible short completion times are separated by at least \(\epsilon-\epsilon/10>\epsilon/10\); if just one of them was started initially, the missing timer has not yet started when \(D\) is used instead of it at the first completion. No ordinary job completes during any of these short slots.

**Both \(R,S\) are among the first three non-\(D\) starts.** Some ordinary job \(j\) has already been committed. With probability \(1/2\), \(S\) is early and completes before the early-or-long information about \(R\). The policy commits a second ordinary job before this information, so in that branch the rounded cost is at least \(\min_{A\ni j}C(A)\); conditionally on \(S\) being early, the early probability for \(R\) is exactly \(9/10\). With probability \(9/20\), \(S\) is late and \(R\) short, giving a triple containing \(j\) and lower bound \(\min_{T\ni j}F_3(T)\). With probability \(1/20\), \(S\) is late and \(R\) long, giving a pair containing \(j\) and lower bound \(\min_{A\ni j}F_2(A)\). Thus its expected total starts are at least \(V+G(j)\ge V+0.222912\).

**\(R\) but not \(S\) is among the first three.** The other two jobs are an ordinary pair \(A\) committed independently of \(R\). If \(R\) is short, the rounded process works with three machines and an initial triple containing \(A\); if \(R\) is long, with two machines and initial pair \(A\). When \(S\) or \(D\) is started later its occupation is zero in the rounded process and cannot reduce these lower bounds. Thus the ordinary cost is at least \(C(A)\ge69.56144\), ignoring any waiting of the extra jobs.

**\(S\) but not \(R\) is among the first three.** Again an ordinary pair \(A\) is committed. The completion of \(S\), before any ordinary completion, is followed by starting \(R\) or a third ordinary job (possibly after completing \(D\) in that slot). If it starts \(R\), the decision is independent of its as-yet-unseen duration. The lower bound is \(C(A)\) by the same rounded availability calculation; if \(R\) is long it occupies the slot just vacated by \(S\), possibly after the very short \(D\), all in epoch zero. If it starts an ordinary job instead, an ordinary triple \(T\) is committed before \(R\); this commits all slots until a first ordinary completion. Hence \(R\)'s start time is at least the minimum of the three durations in \(T\), and the rounded ordinary cost is at least \(F_3(T)\), even if a later start of \(R\) makes a machine unavailable. The resulting conditional expected total cost is at least \(F_3(T)+L(T)\ge70.83648\). Both alternatives exceed the needed lower bound.

**Neither \(R\) nor \(S\) is among the first three.** All three non-\(D\) starts are ordinary jobs. The same triple-plus-delay lower bound applies to \(R\), whether \(D\) was initially used or not.

These bounds also hold after averaging over an independent random seed and over randomized decisions at each observed history. In every case the expected work-conserving cost is at least \(V+0.222912=69.29864\), strictly greater than (1). Since the processing-time contribution to the flowtime objective cancels, the theorem follows.

## 6. Exact replay of the ordinary-job calculations

At an ordinary decision time record the unstarted set \(U\) and the active jobs together with their integer ages \(a_i\). Given this state, durations of active jobs are conditionally independent with their original laws truncated to \(X_i>a_i\). To advance to the next event, take the minimum \(\Delta\) of the residual durations and remove **all** its ties. The advance adds \(|U|\Delta\) to the remaining total starts measured relative to the current clock. Then choose a subset of the unstarted jobs of the appropriate size to fill free slots. The recurrence branches over finitely many rational outcomes and strictly decreases either the number of unstarted jobs or the number of active jobs. The executable Python below computes the full table with standard-library rational arithmetic, including the gaps.

~~~python
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import prod

data = ((16, 500, 66), (24, 5000, 90), (24, 500, 20),
        (24, 300, 80), (16, 1000, 80))
jobs = tuple(range(5))

def residual(i, age):
    lo, hi, p = data[i]
    if age < lo:
        return ((lo-age, Q(p, 100)), (hi-age, Q(100-p, 100)))
    assert age < hi
    return ((hi-age, Q(1)),)

def table(m):
    @lru_cache(None)
    def value(unstarted, running):
        if not unstarted:
            return Q(0)
        fill = min(m-len(running), len(unstarted))
        if fill > 0:
            return min(value(tuple(i for i in unstarted if i not in new),
                             tuple(sorted(running + tuple((i, 0) for i in new))))
                       for new in combinations(unstarted, fill))
        total = Q(0)
        for outcome in product(*(residual(i, a) for i, a in running)):
            delta = min(length for length, pr in outcome)
            survive = tuple((i, a+delta)
                            for (i, a), (length, pr) in zip(running, outcome)
                            if length > delta)
            probability = prod(pr for length, pr in outcome)
            total += probability * (len(unstarted)*delta + value(unstarted, survive))
        return total
    return {a: value(tuple(i for i in jobs if i not in a),
                     tuple((i, 0) for i in a))
            for a in combinations(jobs, m)}

def first_completion(t):
    return sum(min(length for length, pr in outcome)*prod(pr for length, pr in outcome)
               for outcome in product(*(residual(i, 0) for i in t)))

f2, f3 = table(2), table(3)
c = {a: f2[a]/10 + Q(9, 10)*min(v for t, v in f3.items() if set(a) <= set(t))
     for a in f2}
u2, u3, uc = min(f2.values()), min(f3.values()), min(c.values())
v = uc/2 + u2/20 + 9*u3/20
gap = tuple((min(w for a, w in c.items() if j in a)-uc)/2
            + (min(w for a, w in f2.items() if j in a)-u2)/20
            + 9*(min(w for t, w in f3.items() if j in t)-u3)/20
            for j in jobs)
late = min(w+first_completion(t) for t, w in f3.items())
assert [a for a in f2 if f2[a] == u2] == [(1, 3)]
assert [t for t in f3 if f3[t] == u3] == [(0, 1, 4)]
assert [a for a in c if c[a] == uc] == [(3, 4)]
assert (u2, u3, uc, v, late) == tuple(map(Q, (
    '226.39904', '51.05568', '69.56144', '69.075728', '70.83648')))
assert gap == tuple(map(Q, ('1.164448', '0.282816', '37.95656', '0.222912', '0.2628')))
assert v + Q(15, 10000) < min(v+min(gap), uc, late)
for a, x in f2.items():
    print('pair', a, x, c[a])
for t, x in f3.items():
    print('triple', t, x, first_completion(t))
~~~
