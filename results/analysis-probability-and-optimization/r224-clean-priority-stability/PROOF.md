# Undecidable stability with infinite buffers and strictly positive service times

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r224.md)

Proposed proof. The review is internal, not peer review or formal verification.

We address the clean-model conjecture in [Gamarnik and Katz, *On deciding stability of multiclass queueing networks under buffer priority scheduling policies* (2007 preprint, 2009 journal article)](https://arxiv.org/pdf/0708.1034), abstract, §§1–2 and Theorem 1; see also [ORdős #176](https://ordos-problems.github.io/problems/queueing-network-stability-clean-undecidability.html). They prove undecidability allowing zero-capacity buffers that can discard jobs and zero service times. Their [§5.2](https://arxiv.org/pdf/0708.1034#page=27) already addresses strict loads for the model with those allowances. The use of crossed priority stations for counter storage is inspired by the Rybko–Stolyar subnetwork in their construction. Here **every** job is retained until it completes its fixed finite route. We encode control by changes in arrival times rather than by discarding jobs. Their separate [undecidability result for the deterministic Skorokhod problem, Queueing Systems 79 (2015)](https://doi.org/10.1007/s11134-014-9424-8) concerns a reflected continuous-state evolution, not the discrete jobs and fixed nonpreemptive priorities here.

## 1. Result and conventions

**Theorem.** It is undecidable, given a deterministic multiclass network, static nonpreemptive buffer priorities and an initial vector of queue lengths, whether
$$
                         \sup_{t\ge0}\sum_i Q_i(t)<\infty.
$$
This holds even with all buffers infinite, strictly positive integer service times, periodic deterministic external streams with integer periods and positive integer initial delays strictly below their respective periods (or no stream), finite deterministic routes with nilpotent class routing matrix, and nominal load **strictly below one** at every station.

This is the *triplet* decision problem of [Definition 1 and Theorem 1](https://arxiv.org/pdf/0708.1034#page=6), not the problem of checking all initial conditions of one fixed network. A class count includes any job in service. For a stream of period $a$ and initial delay $b$, the external times are $b+ja$ for $j=0,1,\ldots$, with $0<b<a$. [Section 2.1 of the source](https://arxiv.org/pdf/0708.1034#page=5) permits a class-dependent initial delay. We do not impose simultaneous first arrivals or a common zero phase.

There is no randomization or run-time choice of policy. For our nominal construction a completion immediately sends its job to its prescribed successor class, or out if there is none. At each integer time take all completions and external arrivals into account before selecting at each free server the highest-priority nonempty class. Every queue is FIFO, service is nonpreemptive and a free server never idles if work is present. No service starts or ends between integer times. The source (§2.1, p.6) uses the current counts $Q_i(t)$ when a completion frees a server, with external arrivals through time $t$ included. If simultaneous arrivals waking an idle server are regarded as unspecified, the conversion in §8 eliminates that case altogether. In a construction below a dedicated station means a fresh single server and fresh classes, not a mechanism for withholding service. A wire of delay $d\ge1$ can be a chain of $d$ dedicated unit-service stations: for input jobs spaced at least one time unit apart it realizes the exact delay. A connection with no stated delay is just immediate routing, not a zero service time.

We reduce the classical halting problem for a deterministic two-counter program, with instructions increment and branch, or test for zero and otherwise decrement and branch, plus halt. The targets of the branches are arbitrary specified program labels. In particular an unconditional jump is available by incrementing and immediately decrementing a register, with the positive branch going to the desired label. See [Minsky, §14.1, especially p. 256](https://cba.mit.edu/events/03.11.ASE/docs/Minsky.pdf#page=4) for the instruction set with jumps. We may start with both counters zero, compiling any fixed initial values into a finite prefix of increments. Equivalently one can use the two-counter halting problem in §3, Theorem 2 of the source: either zero test can be performed without changing the counter by restoring the unit in the positive case; tests for any fixed halt-configuration values can be done by finitely many such decrements and restoration. The control can thus test both zero flags before performing an update. We add a **third** counter to count simulated instructions. Nonhalting alone would not imply unboundedness of the two program registers.

## 2. Abstract frames and one counter

We first give a discrete recursion, then realize every part with the stated queueing primitives. A frame is indexed by $n=0,1,\ldots$. One counter has two sides. Each side $i$ has high and local counts $H_i,L_i$ at the start of the frame, before a possible deposit of $A_i\in\{0,1,2\}$ local jobs. For a fixed integer $W\ge5$ let
$$
 Y_i=\mathbf1_{\{H_i>0\}},\qquad
 X_i=(1-Y_i)\min(W,L_i+A_i).
$$
The update, writing $\bar i$ for the opposite side, is
$$
      L_i'=L_i+A_i-X_i,\qquad H_i'=H_i-Y_i+X_{\bar i}.            \tag{1}
$$
Normally there is a deposit of one on each side in each **positive even** frame and zero otherwise. In frame 0 we use initial local counts instead of any deposits.

A **turn** occurs when both high counts are zero at frame start. In an ordinary turn one side $U$ has local count zero and the other $V$ has local count $B-1$, with $B\ge5$. The represented value is $B-5$ before the turn command. At a turn $n>0$ one may issue one command $\Delta\in\{-1,0,+1\}$ on the small side $U$, keeping $B+\Delta\ge5$:

* $+1$: postpone $U$'s deposit due at $n$ to $n+1$.
* $-1$: advance $U$'s deposit due at $n+2$ to $n$, so that $U$ receives two now and none at $n+2$.
* $0$: leave the schedule unchanged.

At initialization both high counts are zero, the small and large local counts are 1 and 5, and frame 0 has no command. This represents $B=5$ already including the deposits for that frame.

**Turn lemma.** From a turn at an even $n$ with parameter $B$, the next turn is exactly $n+2B$. Its small side is $V$ and its new parameter is $B+\Delta$. The same conclusion holds for frame 0 with $\Delta=0$.

**Proof.** Use offsets $j$ from $n$. At offset zero $U$ emits $r=1-\Delta\in\{0,1,2\}$, while $V$ emits $\min(W,B)\ge5$. Thus at offset 1 the high count at $U$ is at least 5 and the high count at $V$ is $r$. Until $U$'s high count first vanishes, $U$ emits no further locals and $V$'s high count drains in $r$ frames. Throughout this interval, including the start of the first frame with $U$ high-empty, the total
$$
 J_j=H_U(j)+L_V(j)+A_V(j)=B+\lfloor j/2\rfloor-(j-1)
 \quad(1\le j\le 2B-1)                                            \tag{2}
$$
uses the ordinary deposits on $V$. This follows because emissions from $V$ merely move jobs into $H_U$, which consumes one per frame starting at offset 1. Before the next turn no new command is used; equivalently, compute the first subsequent high-empty time without further commands, since a command cannot affect the high counts at its own frame start.

If $H_U$ first vanished at some $j\le2B-1$, then at $j-1$ it must have been one with $X_V(j-1)=0$. This cannot happen in the first $r$ busy frames of $V$ since the high count at $U$ starts at least 5. Later, $V$ has no high jobs, so zero emission implies $L_V(j-1)+A_V(j-1)=0$. But (2) gives $J_{j-1}\ge2$ for $j-1\le2B-2$, a contradiction. At $j=2B-1$ we have $J_j=1$, so all that remains is a single $U$ high job. It clears, leaving both high counts zero and $L_V=0$ at $2B$. Side $U$ emptied its locals at offset zero and, while high-busy, received $B-1$ ordinary deposits plus the net correction $\Delta$ over offsets $1,\ldots,2B-1$. This gives $L_U=B-1+\Delta$ before the next deposit. This proves the lemma.

In particular turns are separated by at least ten frames and are always even. A command's disturbance of the regular deposit schedule is entirely over before the next turn. The current turn is recognizable by two bits, the two high-nonempty indicators. A finite register toggled at each turn identifies the small side, including frame 0.

## 3. The finite controller

Use three pairs running (1), one pair per counter. The controller takes the six high indicators once per frame. It updates the three orientation bits at **every** turn of the respective pair, including unattended turns, and uses the pre-toggle orientation for any command. All commands are zero except those explicitly requested. Start in a special state that processes frame 0 without any command and then enters the initial program state.

To simulate each nonhalt instruction, first wait for a turn of the third pair and issue $+1$ there. Then:

* For an increment, wait for the designated pair's next turn, issue $+1$ and proceed to the prescribed state.
* For a zero-test/decrement, wait for a turn of the designated pair, leave the command zero and measure the time until its following turn. Precisely ten frames means zero and a longer interval means positive. This comparison requires only a finite counter capped at eleven. At that following turn take the zero branch without a command, or issue $-1$ and take the positive branch, respectively.

An action can leave the controller in the new state starting with the next frame. Simultaneous unattended turns simply have command zero. At halt send no more nonzero commands. All this is a finite deterministic transducer. We encode its initial state by the all-zero bit string. No unbounded timer is used. Each wait terminates by the lemma, and a commanded change is reflected in the value at the next turn, before any subsequent read or modification of that counter. The deliberately unchanged turn before a test prevents confusion between the pre-command and post-command intervals.

The rest of the proof compiles this transducer and (1) into fixed routes, arrival streams and static priorities. In particular the words “issue” and “wait” do not confer any scheduling discretion.

## 4. Timing logic with strictly positive services

Let one frame occupy $T$ integer time units; phase $s$ in frame $n$ means time $nT+s$. A periodic job at phase $s$ is an ordinary external stream of period $T$ and delay $s$ unless a subprogression of frames is specified. We will choose $T$ large after the following finite circuit has been laid out.

A Boolean signal with base phase $s$ is **one job per frame**, arriving at phase $s$ for true or $s+1$ for false. Both polarities use an actual job. All logic servers below are dedicated, with service time one in every class. Distinct incoming signals can use distinct classes; priority orders not specified within a group can be fixed arbitrarily.

* **Inversion and copying.** At phase $s$ a periodic probe job competes with the input signal at a station where the input has higher priority. If the input is early it goes first; if late the probe has already started. Thus the probe completes at $s+2$ for true input or $s+1$ for false input: the negation at base $s+1$. The input itself completes at $s+1$ or $s+2$, respectively, carrying the original bit at that same base. Either job can be forwarded to a fixed successor or exit. Inverting a complementary copy once more yields two copies of the original with unit delays added for alignment. Repeating gives any finite fan-out, without ever duplicating an arriving job.
* **OR.** Two inputs at base $s$ have priority over a periodic probe at $s$. If either input is early then by the first completion at $s+1$ both inputs have arrived, and both are served before the probe. The probe therefore completes at $s+3$ if either input is true and at $s+1$ otherwise. Send this probe to a fresh station as the high-priority competitor of a new unit probe at $s+1$. The new probe completes at $s+2$ if either input is true, or at $s+3$ otherwise. This is their OR at base $s+2$. The other jobs can exit.
* **Sampling.** In the inversion gate the probe can instead arrive once per four frames on a fixed progression. In those frames its output has exactly the same timing as above; in the other frames the input is simply served and exits. This gives a periodic stream of probe outputs carrying the inverted bit on the desired progression. No input is dropped.
* **Delay and memory.** Unit-delay chains align phases. To return a state bit from base $s$ to base $3$ of the next frame, use a dedicated chain of length $T+3-s$. At its receiving end use an inversion gate consuming the arriving job, followed by a second inverter to restore the bit. In frame 0 there is no returning job; the first probe then completes as for a false input, which initializes each state bit to false. Both inverters' probes recur every frame. This construction breaks all feedback routes at the consuming gate: the next output is a fresh probe, not a job recirculating through the device.

Use finite truth tables, inversion, OR and copies to compute the controller's Boolean outputs and next-state bits. Constants if needed are fixed periodic pulses. The six sensor inputs will arrive at base phase 3. The combinational circuit and the two receiving inverters can be laid out in finitely many phases independently of $W,T$; a feed-forward topological order with delay chains suffices. For each side prepare copies of the predicates “decrement on this side” and “not increment on this side,” with commands referring to the frame **now** being sensed. Align all their copies to one base phase $K-1$, with $K\ge10$ large enough for this circuit; arrange all next-state output bases between 5 and $K$ as well. Feed these latter outputs to the memory chains above. Choose
$$
                             W=K+10,\qquad T=3W+10 .
$$
All ordinary gate work for a frame clears well before the next frame. Distinct periodic wire jobs on any one signal are at least $T-1$ apart, so the delay chains supply the declared delays also at frame boundaries. The consuming inverters at the start and the fixed finite combinational circuit make the registered logic inductive in the frame number.

## 5. Deposit modulators

For every side make two dedicated modulator servers, with respective starting frame offsets $d=0$ and $d=2$. At a server with offset $d$, for each $j\ge0$ put $u=d+4j$. One external packet, service time 1, arrives in frame $u$ at phase $K$. Its nominal delivery is in frame $u+2$ at phase $K+1$. This server has two further classes of higher priority than the packet (put the first above the second):

1. A blocker of duration $2T$ arrives in frame $u$ at phase $K$ unless the decrement predicate is true there, in which case it arrives at phase $K+1$.
2. A blocker of duration $T$ arrives in frame $u+2$ at phase $K$ if the increment predicate is true there, and at phase $K+1$ otherwise.

These arrivals are routed probe outputs from the final sampling gates of §4, using respectively the decrement bit and the negated increment bit at base $K-1$. Their external **probe** arrivals have period $4T$ and initial delays $dT+K-1$ and $((d+2)\bmod 4)T+K-1$, respectively. The remainder lies in $\{0,2\}$. Thus for $d=2$ only, the second-blocker progression has one extra probe in frame 0 before its first use in frame 4. With no increment in frame 0 this blocker reaches the empty modulator at $K+1$, runs for $T$, and exits at phase $K+1$ in frame 1, strictly before the first packet and first blocker on this lane in frame 2. No packet is produced by this extra probe. All blocker jobs exit after service. Every packet goes to the side's local class on completion.

If the first blocker is early it holds the packet exactly until phase $K$ of frame $u+2$. The second blocker then either precedes the packet (postponement to $u+3$), or arrives just as the packet finishes (ordinary delivery at $u+2$). If the first blocker is late, the packet has already been served at phase $K$ of frame $u$ (advancement by two frames); the first blocker then starts at $K+1$ and the second runs after it. In all cases both blockers and the packet are gone by phase $K+1$ of frame $u+3$, well before the next packet at this server. Thus each actual delivery is at phase $K+1$ of the stated frame.

The two lanes together cover **every positive even** nominal delivery exactly once, starting at 2 and 4. At a turn $n>0$, the lane with $u=n$ can advance the packet due at $n+2$, and the other lane, with $u=n-2$, can postpone the packet due now. The latter packet has not already been advanced because consecutive turns are at least ten frames apart. The two commands are mutually exclusive. At frame 0 no advancement is requested. This accounts for both the default deposits and precisely the changes in §2, with at most two local deliveries to a side in any frame. The direct deposit schedule is a consequence of packet service order, not an external stream whose intensity is chosen on line.

## 6. Counter stations and the sensor outputs

For each side use one dedicated station with four classes in the following descending priority order. Initially only the local classes have jobs, in the quantities of §2.

| Class | Service time | Arrivals | Next class |
|---|---:|---|---|
| Barrier | $T-W-1$ | periodic at phase $W+1$ | exit |
| Guard | $1$ | periodic at phase $1$ | sensor station |
| High | $W$ | routed from opposite local via delay | exit |
| Local | $1$ | the two modulator outputs | delay to opposite high |

The local output passes through a dedicated chain of $W+1$ unit delays, then enters the opposite high class. Consecutive local completions are at least one time unit apart. We verify the frame behavior, assuming no old guard or barrier is waiting and all high jobs for this frame are ready at phase 0.

If $H_i>0$, a high job starts at phase 0. Its nonpreemptive service lasts to phase $W$. The guard that arrived at phase 1 then has priority over **all** remaining high jobs and finishes at $W+1$. No locals are served. If $H_i=0$, a local can be served at phase 0 if available, the guard runs from phase 1 to 2, and the remaining $W-1$ local slots are $[2,W+1)$. All frame deposits arrive at phase $K+1$. There are $K$ possible local starts before that phase, and $W-K\ge2$ thereafter. If $L_i\ge K$, all the first $K$ slots are filled and the total number served is $\min(W,L_i+A_i)$. If $L_i<K$, all old jobs have been served by the deposit phase and every new one fits. These are exactly the local outputs in (1).

In either case the barrier starts at $W+1$ and occupies the rest of the frame. All local completions are at phases in $[1,W+1]$, so the routed high inputs reach the opposite side in $[W+2,2W+2]$, **strictly inside** that barrier, before $T$. They neither disturb the current schedule nor miss the next frame. This proves (1) and the claimed readiness inductively: there are no routed jobs initially; the barrier ends precisely at the next boundary and all guards have completed. There is no circular assumption on the first high arrival in a frame, since even the earliest possible local completion cannot generate a high arrival before phase $W+2$.

At a dedicated sensor station the outgoing guard is a unit job of higher priority than a periodic unit probe at phase 2. If $H_i=0$ the guard arrives at 2 and the probe finishes at 4. If $H_i>0$ the guard arrives only at $W+1$ and the probe finishes at 3. The guard exits and the probe carries the high-nonempty bit at base phase 3 as required in §4; even a late guard has departed by $W+2$. In particular the control is computed from the **start** of the frame, not from the local work it will modify in that frame.

To spell out causality, from the initial counts the six high tests determine the logic inputs before the sampling phases. The sampled probes determine the blocker arrivals; those and the blockers already running from earlier frames determine the packet deliveries. The counter stations then have precisely the frame law (1). Before the next joint high-empty time there is no further nonzero command on that pair, so the turn lemma inductively guarantees the claimed spacing used by the two lanes. Abstractly one may first generate the legal command history by (1) and the turn lemma and then induct on frames to show that the deterministic physical execution realizes this history. None of these arguments asks for a signal from a future frame.

## 7. Legality, loads and both directions

All external streams are periodic with positive integer period and strictly interior integer first delay. There are no external arrivals at frame 0 phase 0, so the specified initial jobs do not require a convention on simultaneous initial arrivals. All other classes start empty. Every competition uses ordinary static priorities, with positive integer services throughout; every otherwise idle server works when it has a job. The logic's feedback is feedback of **timing**, not of class routes:

* a local packet follows one modulator, one local class, a delay chain and one high class, and exits;
* a barrier exits, and a guard goes to its sensor and exits;
* logic jobs originate in periodic probes or fixed inputs. Inside the frame their routes run along a finite feed-forward circuit. A job entering a state chain exits at the receiving inverter. A sampled blocker job exits at its modulator. A station may use an input job to affect a probe's timing, but they are different jobs with independent fixed routes.

Dedicated fresh classes at each step therefore give a finite acyclic class graph, so the deterministic zero–one routing matrix is nilpotent. Each station's traffic intensity is computed by summing, over its classes, the nominal route arrival rate times the service duration, not by assuming that actual long-run throughput equals offered load. On each counter side the two lanes offer one local job per two frames in total, and the opposite lanes give the same rate of high work. Its load is
$$
 \frac{(T-W-1)+1+(W+1)/2}{T}
                  =1-\frac{W-1}{2T}<1.
$$
A modulator has load $(3T+1)/(4T)<1$. Each ordinary gate, sampling gate or sensor has at most three unit visits offered per frame on average, and a dedicated delay stage at most one. These stations are strictly subcritical as well. In particular the construction does not insert any overloaded dummy stream.

If the program halts, finitely many commands have been issued. Every $B$ remains bounded thereafter. By the turn lemma each interval of frames between successive turns has bounded length and starts from bounded counts. Formula (1) then bounds all counter counts, also inside frames since there are at most two deposits and $W$ new high arrivals per frame. The delay stages carry at most boundedly many jobs by their spacing, the modulators clear before their next packets, and the gates have the frame bounds of §§4–6, regardless of the commands. The network is finite, so the total job count is bounded over all time, including the finite prefix.

If the program never halts, every simulated instruction finishes in finitely many frames because the turn intervals are finite. Hence the third register is incremented infinitely often and never decremented. Its parameter $B$ tends to infinity along turns, each of which exhibits $B-1$ jobs in a local class before its new deposit. The network is unstable. This uses an explicit growing register, not the false implication that every nonhalting two-counter computation has unbounded registers.

The compiler uses a finite truth table and explicit integer choices of all phases, routes and services. It is effective. A decision algorithm for the stated clean-network problem would therefore decide the two-counter halting problem, proving the theorem.

## 8. Removing any convention on simultaneous arrivals to an idle server

The nominal construction takes the highest priority among all simultaneous arrivals even if they wake an idle server. To avoid needing a wake-up convention, one can always apply the following effective final conversion. It uses only the source's explicit rule at **service completions**, namely the highest priority among the classes with $Q_i(t)>0$ at that time. It does not rely on ordering several same-time arrivals to an idle station.

Represent nominal time $k$ by physical time $4k$. At each old station replace each nominal service duration $d$ by $2d$, and add a highest-priority clock class with arrivals at $4k-2$ for $k=1,2,\ldots$, service time 2 and no successor. Keep the original initial vector with clocks and new classes empty. Every nominal external data arrival at $k\ge1$ is placed at $4k-1$, still an ordinary periodic stream. After each physical data service of class $i$ with original duration $d$ and a successor, insert a dedicated station for this class taking $2d-1$ before routing to the old successor. The new station never queues a second job: consecutive class-$i$ completions at the original station are spaced at least $2d$ apart. A service begun at $4n$ thus forwards its job to its old successor exactly at $4(n+d)-1$.

If a nominal job starts at $n$ and has length $d$, its physical data service runs from $4n$ to $4n+2d$. The $d$ clocks released at $4(n+j)-2$, $1\le j\le d$, then run consecutively, their start times being
$$
               4n+2d+2(j-1)\ \ge\ 4(n+j)-2 .
$$
At equality the unique arriving clock is present at the completion by the stated rule; there is no data arrival at such a time. The last clock ends at $4(n+d)$. If instead the nominal station idles over $[n,n+1)$, the physical station idles until the single clock at $4n+2$, which runs to $4(n+1)$. In both cases each data arrival at $4k-1$ finds the station already busy. The added delay stations have single input classes with no simultaneous arrivals. This proves by induction that physical data starts occur at the scaled nominal start times with exactly the intended class choices.

At times $4k$, waiting data not yet started agree with the nominal waiting data, and the difference due to service already started is bounded by one per old station. Between these samples only boundedly many events can occur per station, because times are integral and the network is finite. The extra clock backlogs are bounded by the largest nominal duration, and the delay stations have at most one job each. Thus boundedness is unchanged. Routes remain finite and nilpotent. A nominal load $\rho<1$ becomes $(1+\rho)/2<1$ at an old server, while each added delay station has load at most half the old station's nominal load. The conversion keeps service times positive integers. Each original first delay $b$ and period $a$ become $4b-1$ and $4a$, preserving the strict inequalities, and the new clocks have delay $2$ and period $4$. In particular neither system has external arrivals at time zero.

## Strengthening

The [empty-start companion](EMPTY-START.md) shows that the initial state can be empty, every service can be unit length, and only one external period needs to vary.

## Finite replay

From this directory, run `python3 -B check.py` (standard library only). The replay executes a halting and a looping program in explicit event networks, checks exact loads and acyclic routes, compares frame counts against the recurrence, and compares a prefix of the converted network’s starts against the scaled schedule (26,157 data starts in the 12-frame comparison). It is a cross-check of the construction, not an exhaustive decision procedure or a premise of the proof.
