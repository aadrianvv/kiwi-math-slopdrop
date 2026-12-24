# Lossless FIFO stability is undecidable

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

This addresses the FIFO question in [Gamarnik and Katz, §6, p.29](https://arxiv.org/pdf/0708.1034) under the additional restriction that **all waiting rooms are infinite**. Service times may be zero. The separate [positive-time construction](POSITIVE.md) has losses; the two restrictions are not combined here.

**Theorem.** In deterministic multiclass networks with infinite buffers, station-wide nonpreemptive FIFO, rational periodic external inputs, nonnegative rational service times, finite deterministic acyclic class routes, and strictly subunit nominal load at every station, it is undecidable whether a given initial configuration has bounded total job population.

This is Definition 1 and Theorem 1's given-initial-state decision problem with FIFO in place of priority. A zero-service job waits its FIFO turn. Work is non-idling, and service completions route immediately. No loss, external command, or policy change is permitted. The construction does not require any particular tie-breaking between simultaneous arrivals. At each station having initial jobs they all belong to one class.

The proof has three parts. First, an oscillator can store a positive integer and can **increase but need never decrease** its period. Second, four such clocks can simulate one reversible-in-value counter with zero testing, although all actual periods only grow. Finally, timed pulses and fixed periodic jobs implement the control and observation with no losses. Throughout a slot is a unit time interval $[j,j+1)$, with $j$ a nonnegative integer.

## 1. Storage and the intended timing

Put $P=512$, $D_*=16P$, $\delta=1/64$. An oscillator has two main stations $U,V$. Side $U$ has one new job at $j+1/4$ for every even slot $j$, and side $V$ one for every odd slot. A job of side $i$ follows this route:

1. through a common **shutter**, then service $\delta$ at a dedicated station $A_i$;
2. a zero-time first gate at $i$, then through the shutter, then service $\delta$ at another dedicated station $B_i$;
3. a zero-time second gate at $\bar i$ (the opposite main station), then through the shutter, then service 1 at $i$, then departure.

Call the last services *high jobs*. This describes duration only, never priority. The shutter consists of $P$ stations in series with zero work for traversing jobs. Each also serves a periodic nonzero-duration job, timed by a fixed route to be described below. Use different classes for the three traversals. All main stations also handle zero-time observation jobs which do not affect the count calculations.

Initially $U$ has $D_*$ high jobs; a dedicated starter has $D_*/2$ jobs with service $1/2$ routed to the second gate at $U$ as side-$V$ jobs. These are the $V$-jobs from a fictitious previous phase. Other queues start empty. The first phase is at $U$.

A phase at $i$ consists of an integer interval $[n,t)$ of continuous high work at $i$, with $D=t-n$ high jobs arriving together at $n$, while the other side has no high jobs. Its end $t$ is called a marker. Phases alternate. The next phase starts at $t+g$, where $g$ is normally zero but can be six at selected markers. The **accounting window** of a phase includes the gap preceding it, i.e. slots from the preceding marker (or zero initially) through $t-1$. Write $C_{i,k}$ for the number of new jobs of side $i$ in the window of phase $k$, indexed from zero. If $s_k$ denotes the active side, the intended recursion is
$$
  D_{k+1}=C_{s_{k+1},k-1}+C_{s_{k+1},k},\qquad C_{V,-1}=D_*/2. \tag{1}
$$

In an ordinary run the phases have a common duration $D$ divisible by four, and each window supplies $D/2$ per side. At a selected ordinary marker $t$ put in a gap of six. Select only a marker for which the **next** active side $i$ gets its jobs at odd offsets from $t$ (also odd from $t+6$). Exactly one of each two successive ordinary markers is eligible, since $D$ is even and the sides alternate. Make no other change until a new ordinary run has begun.

By (1) the first phase after this marker has duration $D$, and its window supplies $D/2+3$ per side. The next phase, at $\bar i$, has duration $D+3$; its window starts with the same parity as $t$, so supplies $D/2+1$ for $i$ and $D/2+2$ for $\bar i$. Consequently the following phase at $i$ has duration $D+4$, and its window supplies $D/2+2$ to each. The next duration is also $D+4$, and this persists. Thus a gap increments the normalized period $D/4$ by one. Permit another gap only after this transition. Throughout, durations are at least $D_*$ and adjacent durations differ by at most three.

## 2. Sufficient shutter properties and the FIFO calculation

We require the following properties of the shutter:

* A traversal waits at most 13 time units in total.
* For every actual marker $t$ the shutter is clear throughout $(t-57,t+57)$, except that at a six-slot gap **one** of its stations serves a blocking job from $t-1/4$ to $t+6$. No other blocker is present in the indicated neighborhood.

These are local conditions about the service of blocking jobs. An instantaneous traversal delayed by a blocker finishes on its release if all other stations are clear. At any simultaneous release, all zero work completes at the same time even if the order of zero jobs varies.

We show that the proposed timing and (1) hold under these conditions. One can prescribe an intended sequence of gaps and markers first and verify the resulting trajectory. The finite controller later observes just the prescribed markers and implements its choices causally.

**Raw inputs.** For each side the first shutter traversal preserves the order of its periodic stream, up to ties. A raw job in slot $j$ therefore finishes $A_i$ no later than
$$
                           j+1/4+13+\delta.
$$
Indeed, each earlier job is separated at input by at least two time units, and the FIFO bound for the $m$th completion with arrivals $a_l$ and constant work $d$ to a previously empty server is $\max_{l\le m}(a_l+(m-l+1)d)$. Tied identical jobs can be labeled in original order. For $t-40\le j<t$ the completion is exactly $j+1/4+\delta$: the shutter is open on these arrivals and back to slot $t-57$, while earlier arrivals cannot leave a backlog by $t-40$ by the same bound. In particular all raw jobs from a window reach their first gates before its ending marker. The six slots of a gap do not send any job to a first gate during the gap: each such job is held on its first traversal until $t+6$ and still needs $\delta$ service.

**Accumulation.** In a phase $[n,t)$ at $i$, every arriving gate job at $i$ waits until $t$. All first-gate arrivals at $\bar i$ pass immediately. The $\bar i$-jobs accumulated at their first gate during the preceding $\bar i$-phase are released through the shutter to $B_{\bar i}$ at $n$, including when there was a gap. They cannot reach the second gate at $i$ until strictly after $n$. In the first phase the starter instead supplies the prescribed second-gate jobs by time $D_*/4$.

Every new $\bar i$-job of this window finishes $B_{\bar i}$ strictly before $t$. To check this, the prior batch plus all these jobs number at most $2D+20$ by the duration and gap bounds, and there is no older backlog, inductively. If continuously busy from $n$, the station finishes by $n+(2D+20)\delta<t$. More generally use the FIFO maximum formula above. A term due to a new job of slot $j$ is at most
$$
                     j+1/4+26+\delta+(t-j)\delta
$$
since at most $t-j$ new jobs of that side remain including itself. This is less than $t$ for $j<t-40$. For $j\ge t-40$ use the exact first-gate input time and a clear second traversal, so omit the 26; this is again less than $t$, even for $j=t-1$. The streams retain their order up to ties. The $B_i$ station of the active side has no work before the switch, having cleared in the preceding phase. Thus all the asserted clearances hold by induction.

**Switch.** At $t$ all the waiting gate jobs at $i$ pass in FIFO order at zero elapsed time. Second-gate jobs immediately enter the shutter on their last visit and first-gate jobs on their middle visit. Without a gap the former all become high jobs at $\bar i$ at $t$, and the latter enter $B_i$ then. With a gap both sets are held until $t+6$, when exactly the same rule applies. The new raw jobs caught in the gap still require positive service at an $A$ station. Every released first-gate job likewise still needs service at a $B$ station. Therefore the new high batch is in place before any new gate job can reach its station. Its size is just the two terms of (1). This proves the FIFO timing assertion.

## 3. Computation with increasing periods

For an oscillator in an ordinary run, divide slots into blocks of four, recording a mark in block $\lfloor t/4\rfloor$ for each marker $t$. This is an arithmetic progression of exact period $D/4$, regardless of its offset. After any increment, ignore the transient and resume using marks at a later complete block in the new ordinary run. Waiting for a fixed number of markers suffices by §1. No counter-dependent timing register is needed to issue an increment: once a request has been made, at some subsequent ordinary marker the controller can select the *following* marker for a gap according to the parity rule. Only finite residues, the phase side, and the fixed number of transition stages need to be tracked.

Four oscillators, in two duplicate pairs $(X,Y),(X',Y')$, store a counter by periods $(a,b),(a,b)$ with value $a-b\ge0$. All four initially have period $D_*/4$. To increase this value, increment both $X$ clocks; to decrease a known positive value, increment both $Y$ clocks. Wait until all affected clocks are back in ordinary operation before relying on their periods. Their offsets need not agree.

Here is a finite-state zero test. First increment $X'$ only. In stable operation we now have $(a,b)$ and $(a+1,b)$. Start two detectors on full future blocks.

1. Count $Y$ marks in each successive half-open interval between $X$ marks, starting at the first observed $X$ mark. At a simultaneous mark count $Y$ in the new interval. A count other than one certifies $a\ne b$. If $a\ne b$, such an interval must occur, since otherwise the asymptotic frequencies would be equal. Saturating at two suffices.
2. Look for a simultaneous $X',Y'$ mark and then check if the next $X'$ mark is exactly one block after the next $Y'$ mark. This certifies $a+1=b+1$. If $a=b$, the periods $a+1,b$ are coprime, so a simultaneous mark must occur by the Chinese remainder theorem, and the next marks pass this check.

The second check only tracks which next marks occurred and one successor block, not their distances. Exactly one detector can certify, and it does so after finite time. Save its answer and increment $X,Y,Y'$ once each. Both pairs now have periods $(a+1,b+1)$, with the value unchanged.

Use two sets of four oscillators to simulate the standard deterministic two-counter halting problem, as in [Gamarnik–Katz §3](https://arxiv.org/pdf/0708.1034): start at zero, with instructions increment-and-branch, or test-for-zero-and-otherwise-decrement-and-branch, and halt. Fixed inputs can be compiled into initial increments. Every nonhalt instruction completes in finite time and increases at least one actual period, including a zero branch. Thus if the program runs forever some oscillator has unbounded periods. If the program halts, there are only finitely many changes and all eventual periods are fixed. Until all clocks have reported their first marker, run them ordinarily.

## 4. Causal choice of blockers

We specify job start times and later give the FIFO circuit that realizes them. Label the shutter stations $r=0,\ldots,P-1$. At each of them, for every cycle $c\ge2$, one blocker of duration $6+1/4$ starts at
$$
                       cP+x-1/4.
$$
For station $r$ there are at most three allowed offsets $x$: the target $r$ itself and two parking locations. For $r<P/2$ the parking locations are $64,192$; for $r\ge P/2$ they are $320,448$. Within each cycle we choose one common parking location per half and park every blocker there, except possibly a single targeted blocker.

At the anchor slot $(c-1)P$, use the finite controller's latest prediction for the next marker after its last observed marker. The prediction consists of its residue $r_0$ modulo $P$ and whether a gap should occur. Both are exact: the initial duration is known, additions to it are fixed and tracked modulo $P$, and after each marker the interval to the next is the new phase duration plus the gap at the present marker. A decision about the following marker is fixed at the current marker, not left open for last-moment changes. If a new instruction request arrives later it can always wait. The anchor can use the information strictly before its slot.

In each half choose a parking location of circular distance at least 64 from $r_0$, possible since the locations are 128 apart. If the prediction specifies a gap, use the target $r_0$ at station $r_0$ instead of parking its blocker. Before observations are available use the initial ordinary prediction.

A prediction may be used in many cycles that contain no actual marker. This is harmless:

* In each cycle there are at most three distinct blocking intervals, with starts at least 64 apart. Across consecutive cycles, parking locations stay at least 64 from any location in the other cycle. Only two targeted intervals on opposite sides of a cycle boundary can be close. Thus a connected stretch of blocking times, including touching endpoints, has length at most $2(6+1/4)<13$. Traversals have zero service, so they finish by the end of such a stretch at the latest. At each station its own blockers cannot overlap, since its choices lie in just one half of the cycle.
* If a blocking interval can meet $(t-57,t+57)$ for a true marker $t$, its cycle satisfies $|cP+x-t|\le63$. Its anchor is strictly before $t$ and less than $3P$ before $t$. As consecutive markers are at least $16P$ apart, that anchor used exactly the prediction for $t$. No parking interval can then meet this neighborhood. A targeted interval there must have $cP+x=t$, and this occurs precisely for a requested gap. The cycle for a true marker is always beyond initial startup. This proves the second shutter property as well.

In particular neither an unbounded countdown nor foreknowledge of the actual cycle of a marker is needed.

## 5. Lossless observation

At each main station a periodic probe of service zero arrives in every slot $j$ at $j+1/2$. It passes immediately on an idle side and joins the waiting jobs on an active side; thus a phase at that side releases exactly $D$ such probes at its marker $t$. They are unaffected by the shutter. To read this burst without dropping any jobs, put $e=1/128$, $b=e/4$. The probes continue through a dedicated smoothing server of service $e$, then a station $G$ at service $b$, then depart. At $G$ there is also a clock candidate every slot at $j+e+b/2$ with service $b/4$, to be used as an outgoing signal.

Every smoothed probe reaches $G$ at an integer multiple of $e$; they are spaced at least $e$ apart. Their service therefore starts immediately: even the delayed clock candidate finishes before the next grid point. The clock is late by exactly $b/2$ if there is a smoothed arrival at $j+e$, and otherwise is on time. Isolated idle probes finish smoothing at $j+1/2+e$, not at the clock sample point.

At the marker $t$ of this side the smoother is empty just before the burst. It begins a continuous train of completions $t+e,t+2e,\ldots$ until it next idles, possibly also incorporating idle-side arrivals. Thus the late bits include slot $t$ and form a single run until they cease. After an idle gap only isolated half-slot probes remain until the next burst. To see the asserted clearance inductively, the train cannot continue through the next phase on the other side: that phase has length $D'\ge D-3$, and over its duration and the possible gap of six, there are at most $D+D'+7$ probes to smooth including the burst, with total work $(D+D'+7)e<D'-2$. After an idle gap the runs of isolated arrivals cannot create backlog. Initially the smoothers are empty. Each side therefore gives exactly one rising edge per marker of that side, at the correct slot, with zeros separating successive runs. A single remembered bit per side recovers the markers.

## 6. Lossless pulse logic

We give details of the physical implementation because neither a change of schedule nor any signal duplication by routing is permitted. A regular Boolean wire carries one job per slot, arriving at its assigned early time or exactly $w$ later, where $w>0$ is rational and will be chosen small. Use lateness for true. A wire of fixed positive delay between ports can use a chain of private servers. For pulses of period $p$ and possible lateness $W<p$, split the delay into positive durations below $p-W$; each stage then transmits the delay exactly, since the spacing is at least $p-W$. Zero delay means immediate routing.

**Two primitives.** Each port is a fresh FIFO station. A pulse serving as a blocker can be used at several ports in succession by following its own route with fixed delays. At each port its start time is unaffected by the tested candidate.

* For OR, the incoming candidate may arrive at $u$ or $u+w$. A blocker arrives at $u-2w$ or $u-w$ according to its bit and works for $2w$. It finishes at $u$ or $u+w$. Giving the candidate service $w/4$ transmits the OR of the two lateness bits relative to early completion $u+w/4$. In particular the blocker always arrives before the candidate. Start with a periodic candidate of fixed timing and use one port per input in series.
* For inversion, a fresh fixed candidate arrives at $u$ and has work $w/4$. The blocking pulse arrives at $u-w/2$ or $u+w/2$ and has work $3w/2$. If early it delays the candidate by $w$; if late it arrives after the candidate has left. This implements NOT. More generally a blocker with arrival spread $v$ can be used at $u-v/2$ or $u+v/2$, with work $W+v/2$ and candidate service less than $v/2$, to produce inverted spread $W$, provided successive periods do not overlap. In particular reduce the clock spread $b/2$ of §5 to $w$ this way, negating again if needed.

These are full logic primitives. A blocker never becomes the candidate at a tested gate. Put ports in topological order, with gate inputs ordered within a gate. Route a pulse physically through its uses as a blocker in that order. It experiences its prescribed service at each port independent of the candidate, preserving its original early/late separation. Thus one pulse suffices for any finite fan-out, and every job route is finite. Compute each next-state bit by a dedicated final output gate, adding two inversions for a copy if needed. It goes to input ports of the next slot, not back as a candidate of its generating gate. There is no cycle of classes.

For clarity on timing, the observed clock jobs are ready before phase $1/16$; their initial spread converters may be given disjoint ports in parallel near phase $1/8$. Place regular ports in topological order strictly between $1/4$ and $3/4$, separated by more than $10w$ and using positive wire delays. Include the sampling ports below near the end of the order; choose $w$ sufficiently small for the finite list. The state pulses for the following slot can cross the boundary using the same wires with positive delays. All logical state, including parity, residues, detector memory and simulated instruction, is finite. Use the all-zero code for the desired initial state, first using old state bits only as blockers of OR ports. Missing blockers at slot zero have exactly the effect of early blockers there. Inverters of input bits can be fed by one-input OR copies. Every fixed candidate has its own periodic external input with appropriate rational initial phase, or a dedicated initial delay. To start the first slot without negative times, all combinational and sensing port uses are at positive phases; no previous-slot job is needed.

**Cycle sampling.** To produce a programmable pulse once per $P$ slots rather than once per slot, use the inversion port with the regular state-derived control as blocker each slot, but its candidate only at anchor slots $(c-1)P$, $c\ge2$. This produces one early/late pulse of spread $w$ per cycle; compute either polarity as needed. The first such pulse is generated in slot $P$. This sampling does not change the blocker schedule in other slots.

## 7. Physical programming of a shutter job

For fixed $r$ and cycle $c$, sort the three allowed start times from §4 as $a\le d\le f$, allowing duplicates. Their differences are independent of $c$. We have
$$
          f-a<P/2,\qquad d-a\le 3P/8 .
$$
Indeed the two fixed park positions in the half are 64 and 192 slots from its left boundary. We give a route from one periodic source of period $P$ whose job reaches station $r$ at any selected one of these times. Put $q=w/4$, and use two fresh ports of service $q$ for the job before it goes to $r$ for work $6+1/4$ and departs.

At the first port the job arrives at $u=a-2q$. A programmed blocker starts at $u-w/2$ or $u+w/2$ and works for $d-a+w/2$. The job therefore reaches the second port at $v=a-q$ or at $v+d-a$. To see this, an early blocker holds it until $u+d-a$, and a late blocker arrives strictly after the unheld job has left.

At the second port a programmed blocker starts either at $v-w/2$ or at $v+(d-a)+w/2$, and works for $f-a+w/2$. In the former case the job is held to $v+f-a$ regardless of the first port, and in the latter it leaves before the blocker. Hence the second completion can be $a,d$ or $f$ as required. Equal times just give redundant options. Each blocker at both ports is unaffected by the tested job. There is no interference across cycles: at the second port the span needed is bounded by $(d-a)+(f-a)+2w<P$, and the first port is even shorter.

These two blocking pulses come from the anchor decision of §4. The first uses spread $w$ directly. For the second take another sampled pulse and use the generalized inverter of §6 with input spread $w$, output spread $d-a+w$ and period $P$. Its fresh candidate is scheduled, for instance, two slots after the anchor. The spread is less than $P/2$, so there is ample separation at this port. Choose the polarity of the sampled bit so either start can be selected. Adjust the early arrival at each programming port by a dedicated positive wire delay split as in §6; even the earliest possible target has almost $P$ slots of lead time from its anchor. All port candidates, including the long-period ones, follow fixed routes from periodic inputs with nonnegative initial delays. The only input needed to this timing selection is the finite-state choice already made at the anchor.

This realizes §4 without loss. In particular, for each $r$ the programming job enters the shutter station exactly at the selected time: no earlier blocker is present and all other work there is instantaneous. Nonzero blocking jobs start a quarter-slot before integer times; the traversals used in §§1–2 do not rely on which zero jobs a station processes first.

## 8. Closing the construction

One can first run the abstract clock and controller rules and prescribe all resulting timings. The shutter schedule satisfies §2 by §4. Hence the main trajectories and markers are exactly those assumed. The probes, pulse logic and programming ports deliver the prescribed decisions by §§5–7. This verifies a trajectory of the fixed network, not a prescription for external intervention. With rational times the events lie on a common time lattice. All routes are finite, and instantaneous services cannot cause an infinite cascade at a fixed time. The described outputs are insensitive to the order of simultaneous identical or zero-time jobs. In particular there is no competing FIFO decision between a short and a long class on which the simulation relies.

Each main station has nominal load $1/2$ and each $A_i,B_i$ has load $\delta/2$. The starter has no external arrivals. A shutter station has load $(6+1/4)/P$; all three data visits there have zero work. Each smoother and clock-reading port has load $e$ and $b+b/4$ respectively. Regular logic ports have loads bounded by a constant times $w$ (the input converters use the fixed small spread $b/2$), and each delay stage has work below the period of its stream. The cycle amplifiers and programming ports have load strictly less than one by their displayed span bounds. These computations use nominal route rates, which here also involve no losses. All timing data are rational and computable from the finite program; if desired scale to integer times.

For a halting program all oscillator periods are uniformly bounded, including their finite transients. The batch and delay calculations then bound populations in the main and smoothing networks. The shutter passages have bounded delays and the finite circuitry and its wires have uniformly bounded occupancy. Thus total population is bounded. For a nonhalting program at least one period becomes arbitrarily large. Its main high batches contain unboundedly many jobs even just after their simultaneous release. So bounded population would decide halting, as claimed.


## Replay

Run `python3 check_lossless.py` from this directory. The diagnostic checks 4,608 programming pairs, 13,396 finite clock comparisons, and 1,008,905 shutter traversals across 41 markers. The unbounded-period argument and the reduction are analytic; this is not an exhaustive search.
