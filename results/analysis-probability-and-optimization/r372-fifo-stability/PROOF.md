# The FIFO decision problem for deterministic multiclass networks

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

[Gamarnik & Katz (2007 preprint; 2009 journal article)](https://arxiv.org/pdf/0708.1034) prove Theorem 1 for static buffer priorities. Their §6, p. 29, separately asks whether the undecidability holds for FIFO. Here we answer that FIFO question in the model of §§2.1–2.2, including its permission for zero service times and for zero waiting capacity. This is not a claim for lossless FIFO networks. Earlier instability constructions such as [Bramson (1994)](https://doi.org/10.1214/aoap/1177005066) do not by themselves prove undecidability; the [clean priority result](../r224-clean-priority-stability/PROOF.md) is a different discipline. The method of storing a counter in two crossed stations was motivated by their reduction, but the accumulation and releasing mechanism below does not bypass waiting jobs by priority.

**Theorem.** There is no algorithm deciding, given a network and its initial queues, whether
$$
                      \sup_{t\ge0}\sum_i Q_i(t)<\infty
$$
under work-conserving station-wide FIFO. This holds even when all nominal station loads are strictly below one.

We use the triplet decision problem, **not** stability for every possible initial state of a fixed network. Each job has a deterministic finite route in an acyclic graph of classes, allowing repeat visits to stations. Service times, external initial delays and external periods are rational; all periods are positive and each source emits one job per period. Other classes have no external arrivals. Each station is a single nonpreemptive server. A class of capacity zero accepts a routed arrival only if it can start service immediately, and otherwise discards it, as in the source model. All other classes have infinite waiting capacity. Queue lengths include jobs in service. A zero-time job in an infinite class still waits its FIFO turn behind earlier jobs. The only initial queues at any one station are in one class; ties between simultaneous arrivals will not be used to enforce a priority.

## 1. A train of jobs as memory

One component has two main stations $U,V$. Write $i$ for either side and $\bar i$ for its opposite. Time is divided into unit frames indexed by $n=0,1,\ldots$. A deposit on side $i$ follows this fixed route:

1. zero-time first gate at $i$;
2. a private-to-that-side delay station with service $1/64$ per job;
3. zero-time second gate at $\bar i$;
4. high-duration service $1/2$ at $i$, then departure.

These are ordinary infinite-buffer classes; “high” refers only to duration, not priority. Each side normally receives one deposit at $n+1/2$. This can be suppressed. Additionally one optional deposit can be accepted at $n+3/4$ on even frames only. The upstream admission mechanism below realizes these choices with fixed periodic external arrivals, not adjustable sources.

A phase at $i$ starts at integer $n$ with $2B$ high jobs at $i$, where $B\ge4$. This batch occupies $i$ for $B$ frames. A phase is followed by one at the opposite side. Initially $U$ has eight high jobs, so $B_0=4$. A dedicated starter station has four initial jobs, each requiring $1/16$ service, routed to the second gate at $U$ as deposits of side $V$. These stand for the $V$-deposits of a fictitious previous phase with $B_{-1}=4$. All other initial queues are empty.

Let $B_k$ be the phase lengths, $D_{i,k}$ the number of $i$-deposits during phase $k$, and $s_k$ the active side. The rule we will maintain is
$$
          2B_{k+1}=D_{s_{k+1},k-1}+D_{s_{k+1},k}.                 \tag{1}
$$
Here and below the fictitious count for phase $-1$ is four.

**Control rule.** Ordinarily use $D_{i,k}=B_k$. An update may be made at a phase start where the preceding phase was ordinary and $B_{k-1}=B_k=B$, including initialization. For $\Delta=\pm1$ with $B+\Delta\ge4$, set
$$
 D_{s_k,k}=B+\Delta,\qquad D_{s_{k+1},k}=B+2\Delta.
$$
Realize the positive adjustments by accepting the first one or two even-frame optional deposits in the phase and the negative adjustments by suppressing the first one or two ordinary deposits. These decisions fit in its first four frames, even at an odd start. Follow an update by an ordinary phase before allowing another update. By (1) the next two lengths are both $B+\Delta$. With no updates the common length persists. In particular consecutive lengths differ by at most one. This will encode a nonnegative integer $B-4$.

**FIFO verification of (1).** Consider the schedule prescribed by (1) and the rule. We prove that the actual chronology realizes it. During an $i$-phase at $[n,n+B)$, all incoming gate jobs at $i$ wait behind its high batch. The opposite main station $\bar i$ is otherwise idle, so the $\bar i$-deposits go through its first gate as soon as they arrive. At the just preceding switch, the first-gate $\bar i$-jobs accumulated during the preceding $\bar i$-phase were all released to their delay station at $n$. They cannot reach the second gate at $i$ until strictly after $n$, and hence cannot interfere with formation of the current high batch. For the initial phase the starter serves instead; it finishes at $1/4$.

The delay station therefore starts with at most $B+3$ jobs from the preceding phase and receives at most $B+2$ more during this one. There is no older backlog, inductively. It clears all these jobs strictly before $n+B$: if continuously busy from $n$, the total service is at most $(2B+5)/64<B$; after any idle gap the arrivals are spaced at least $1/4$ apart and the last arrives no later than $n+B-1/4$. Thus the second gate at $i$ has received exactly the two terms on the right of (1).

At $n+B$ all the waiting gate jobs at $i$ run through in FIFO order at zero elapsed time. The second-gate jobs go immediately to high service at $\bar i$, producing the entire new high batch there. The first-gate jobs go to their positive delay station. Even if the first high job starts during the release, no high job finishes before the release is complete. The order among gate jobs does not change any count, and no new gate job can reach $\bar i$ during this instant. This gives exactly the claimed situation with the two sides reversed. It also proves the simultaneous induction on delay clearances and phase lengths. At any time, including an instantaneous release, only finitely many jobs need processing.

## 2. Reading and controlling the components

At each main station, a probe is routed into a zero-capacity, zero-time class at time $n+1/16$ every frame. It continues as a pulse precisely on the idle side. Indeed, on the active side a high job is strictly in progress then, and on the other side the ordinary and optional arrivals occur at different fractions of the frame. Even a simultaneous arrival from the starter on the active side cannot change this. The probes neither join the waiting queues nor delay any service. They are fed by separate periodic sources with positive dedicated delays.

Three independent components store two program counters and a step counter. A finite-state controller reads their side bits at the start of each frame. By comparing with the previous bits it recognizes all phase starts, treating frame zero as a start. It can also remember frame parity. For an update it suffices to issue the indicated per-frame suppression and acceptance bits for the next four frames including the current one, and respect the intervening ordinary phase. Different components need not have aligned phases.

Reduce from halting of a deterministic two-counter machine with increment and branch, test-for-zero and otherwise decrement and branch, and halt, started at zero. Initial constants can be compiled into increments; this is the classical undecidable problem, equivalently the machine formulation of the source §3 with zero tests and register operations simulated by a finite program. For each nonhalt instruction first wait for an eligible start of the step component and increment it. Then do the following.

* For a program increment, wait for an eligible start on its component and increment.
* For a conditional instruction, wait for an eligible start and leave the phase ordinary. At its next start, the elapsed length was four exactly in the zero case. Take that branch without changing the component; otherwise decrement at this new start and take the positive branch.

After issuing an update the controller can wait until the second subsequent start on that component before moving to its next task, leaving both the intervening phase and any unattended phases ordinary. In a halt state do nothing forever. To count the tested length one needs only a clock capped at five, and all waits finish because each current phase has finite length. Thus this is a fixed finite-state procedure for the input program, with no external counter-dependent schedule.

## 3. A FIFO implementation of finite control

Here are timing details to ensure that the finite-state description does not assume feedback routing, copying jobs or an additional scheduling rule. Encode a bit by the presence of a pulse at an assigned time. A finite acyclic Boolean circuit of NOR gates computes the control outputs and next state from the probes and the old state. Use an all-zero initial state code (including a flag distinguishing the first frame), so no old pulses are needed at frame zero. A missing bit is false; constants are available by absence and a periodic pulse.

A NOR gate has its own periodic candidate from an infinite-buffer source, sent through separate **ports** in series, one for each input. A port is a fresh FIFO station. At its scheduled time $u$ in the frame a true input sends a blocker there for duration $3\eta$. A surviving candidate arrives at $u+\eta$, with service $\eta$ and capacity zero. Thus it is lost for a true input and survives otherwise. The blocker has infinite capacity and always starts on time. At the last port a surviving candidate is the output pulse. A one-input port also serves as a deposit selector: the circuit supplies the bit meaning “suppress this candidate.” Provide one candidate each frame for the ordinary deposit and one every other frame starting at frame zero for the optional deposit. A surviving candidate moves by dedicated delay to the first gate at its prescribed time. All arrivals to zero-capacity classes here and at the probes are internal routings, not external arrivals requiring a convention about loss.

Order all ports, including selectors, by topological gate order and within-gate order. Pick rational $0<\eta<1/8$ small enough for disjoint slots $[u,u+4\eta]$ strictly between phases $1/8$ and $3/8$, with positive gaps. A pulse used at several ports goes through their blocker classes **in that order**, with positive delays between uses. Its fate is unaffected by the candidates, so this is genuine fan-out of information with just one job. A next-state bit is carried to input ports in the following frame; it may be computed by its own final gate (using two negations for a copy) so its first subsequent use is less than one frame after production. Use an output gate even for direct copies of probes or old state bits. Dedicated wires between specified times use a fresh station with service equal to the delay, which can always be taken strictly between zero and one frame for the schedules just described. In particular a next-state output is later in the frame than its input uses in the circuit. Sources of candidates and probes can begin at an earlier positive phase of the same frame on their own dedicated delay stations. A given wire carries at most one job per frame at a fixed phase, so these exact delays are respected.

This construction has no infinite job path. A pulse that blocks a port does **not** become the candidate of that gate. Each circuit job traverses a fixed finite list of candidate ports and then blocker ports, or a deposit route, possibly being lost earlier. Use separate classes for the visits. Logical feedback is thus not a routing cycle. Times at ports are separated even if both jobs are present. At the main stations only the already verified, order-insensitive batch releases and gate arrivals require any tie convention; no idle-server competition between different actions is needed.

## 4. Loads and stability

Even **before** allowing for losses the nominal offered deposit rate per side is $1+1/2$. Thus each main station has load $3/4$, each deposit delay station $(3/2)/64$, and each starter zero. Every port sees nominal rates at most one each for its blocker and candidate classes, so its load is at most $4\eta<1$. Each dedicated wire or source delay has rate at most one and service less than one. These are the loads using the no-loss traffic equation of the source, not reduced empirical rates.

If the machine halts then all phase lengths are uniformly bounded, including the finite prehalt part. The batches, two gate queues and delay queues are bounded by the phase calculation. Every other station has bounded occupancy by its schedule. Hence the total population is bounded. If it does not halt, the step component undergoes infinitely many increments. Its high batches are unbounded, also at strictly positive times just after their release. The triplet is stable exactly in the halting case, proving the theorem.

The [positive-service companion](POSITIVE.md) removes zero service times. It retains zero-capacity loss gates. The [lossless companion](LOSSLESS.md) instead uses infinite buffers but allows zero service times.

## Finite memory replay

Run `python3 check_batch.py` to replay the crossed FIFO memory under 100 random choices of admissible deposit commands and simultaneous-event order. It checked 94,276 high starts against (1). The replay supplies the requested deposits to the memory; the circuit realization of those commands is the analytic proof in Section 3, not part of this finite test.
