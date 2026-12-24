# Empty start, with only one external period variable

Proposed proof. See the [internal review](../../../review/reports/r224.md); this is not external peer review or formal verification.

Companion to [the clean-priority construction](PROOF.md). Section references below are to that proof. We can further impose unit service times and retain only infinite buffers, nilpotent fixed routing, nonpreemptive static priority, periodic external arrivals and strictly subcritical nominal loads.

**Strengthening.** Undecidability still holds with every initial queue empty. Indeed there is a fixed finite network and controller, with all numerical data fixed **except the period of one external stream**, on which stability from the empty state is undecidable as this integer period varies. Every external stream has its first arrival strictly between time zero and its own period. Empty means no initial jobs at time zero; the fixed first delays are part of the primitive network data, not additional initially queued jobs. We are not claiming undecidability on a single instance with *every* parameter fixed, or resolving the separate universal-quantifier problem over all initial states.

## 1. Four turns build the ordinary zero encoding

Keep the two deposit lanes of §5. In frames 0 and 1 issue no commands and ignore the apparent joint high-empty tests. In particular the first packet on lane $d=0$ is held by its first blocker, not sent early; it is available for the normal or postponed delivery in frame 2. The packet on lane $d=2$ first reaches its modulator in frame 2 for nominal delivery in frame 4. Use exactly the first delays in §5. In particular the $d=2$ **second-blocker** probe runs in frames $0,4,8,\ldots$. Its initial blocker finds no packet and clears by phase $K+1$ of frame 1, before the first packet or first blocker on that lane. Thus no local packets have been delivered by the start of frame 2. Logic and wire classes are initialized empty as in §§4–6.

At frame 2 each pair has both high and both local counts zero. Designate the first side as small $U$ and the second as large $V$. This fits the turn convention with $B=1$, since $B-1=0$. Temporarily use the encoding below 5 only for initialization, **always commanding $+1$**. Under $+1$ the turn lemma holds for every $B\ge1$: the small side emits zero, so the opposite high count stays zero until the reversal, and the small side starts offset 1 with $\min(W,B)\ge1$ high jobs. The early obstruction in §2 involving $r$ busy frames is absent because $r=0$. For $B>1$ the same $J_{j-1}\ge2$ contradiction excludes premature clearing; for $B=1$ at offset 1 the single high job clears and the postponed local deposit waits there. In either case the next turn is at offset $2B$, with value parameter $B+1$ and sides exchanged.

Apply these commands to all three pairs together:

| Frame | $B$ before command | Small side | Command |
|---:|---:|---|---|
| 2 | 1 | first | $+1$ |
| 4 | 2 | second | $+1$ |
| 8 | 3 | first | $+1$ |
| 14 | 4 | second | $+1$ |
| 22 | 5 | first | ready |

There was no advancement in the short initial intervals, and every postponement is paid in the next odd frame, so even the two-frame spacing causes no interference. At frame 22 all three pairs have high counts zero and local counts 0 and 4 in the stated order, **before** the frame's deposits. Four reversals return every orientation to its starting value. Equivalently, orientation bits may also toggle on the two ignored empty frames 0 and 1 since those two extra toggles cancel. A constant-length boot phase in the transducer suffices; it is implemented by ordinary timing logic, for example a shift register initially zero into which ones are shifted each frame.

Giving all pairs a no-op at frame 22 and starting §3's instruction loop at frame 23 already proves undecidability from empty queues with the program included in the input.

## 2. A single variable period supplies the program input

Fix one two-counter program for which the set of inputs $N$ on which it halts starting at $(N,0)$ is undecidable. This is the standard universality of two-register machines; see [Minsky, *Computation: Finite and Infinite Machines*, §14.1, pp. 255–257](https://cba.mit.edu/events/03.11.ASE/docs/Minsky.pdf#page=4). Here all successor labels in the control are freely specified, as in §1 of the main proof. Only a computable encoding into $N$ is required: for example, encode the registers of a fixed universal multi-register program in prime exponents of the first counter and keep the second as temporary storage. Multiplication by a fixed prime is repeated unit transfer with that many output units per input unit, then transfer back. To test and decrement an exponent, divide by the prime with remainder in finite control and quotient in the temporary counter. With zero remainder transfer back the quotient; otherwise reconstruct the original number and take the zero-exponent branch. These are fixed finite subroutines. The integer encoding may be large.

Use the same initialization, but at and after frame 22 issue $+1$ on the first pair at each turn until a trigger. All other pairs continue to turn with unchanged values. Keep updating all orientation bits. Starting at frame 22 the successive first-pair turns before and including the trigger are
$$
              \tau_j=22+\sum_{k=0}^{j-1}2(5+k)=22+j^2+9j ,
$$
with parameter $5+j$ at $\tau_j$. Put **one** additional external competitor at a dedicated inversion station, first arriving at nominal time 3 and with integer period $\tau_N T$. It has priority over a fresh unit probe at phase 3 in *every* frame, and has unit service before exiting. As in §4 two inversions report presence vs absence to the finite controller. This input circuit can be laid out before choosing $K,W,T$: it depends only on the pulse phase within a frame, not on $\tau_N$.

Ignore the first pulse in frame 0. The first later pulse is in frame $\tau_N$, including frame 22 when $N=0$. Give all pairs a no-op on that pulse frame and enter the fixed instruction loop at the next frame. The first pair is then encoding $N$ and the other two encode zero. Alignment of later turns is unnecessary because the controller waits for a turn of whichever pair it addresses. The trigger stream continues **forever**; all subsequent pulses are served but have no effect on the instruction loop. There is no external input after time zero other than the preassigned periodic streams.

The added station has load $(1+1/\tau_N)/T<1$; all its outputs used by the logic are periodic probes with one job per frame. All classes, service times, priorities, routes, other periods and all first delays are independent of $N$. Apply §8: the trigger now has first arrival $11$ and variable period $4\tau_NT$, all initial queues are still empty, and every first delay is strictly between zero and its period. It suffices to restrict the one varying period to this computable subsequence; no correctness assertion about the controller on other integer periods is needed. By §7 the resulting network is bounded exactly when the fixed program halts on its input, using the third pair to count simulated instructions. A stability decider on this one-parameter family would therefore decide the undecidable halting set.

## 3. Unit service times

After the §8 conversion just specified, replace each resulting class of service duration $d$ by $d$ **unit-service classes at that same station**, traversed in order. Send the old arrivals to the first stage; after the last stage use the old successor's first stage, or exit. At the station keep the old priority order among first stages and place every continuation stage (stages 2 through $d$) above **all** first stages. Order the continuations arbitrarily.

Inductively, at most one continuation is present at a station. If a service finishes at a nonfinal stage, its next stage is immediately present at that service completion and wins the priority comparison, even against a newly arriving clock or a waiting first stage. Thus each started job runs for its full original $d$ time units without interruption. At a final-stage completion there is no such continuation, so the old priority decision among first stages applies. In particular the §8 clock release inequalities remain valid, as does the order of data starts. Data arrivals at times $4k-1$ that now coincide with a unit-stage completion encounter a continuing job on the old stations: the original data and clock intervals have even start and end times. They do not wake an idle server. The separate delay stations have single input streams with the spacing from §8.

The job count of an old class is exactly the sum over its split classes at all times after the instantaneous updates; the extra internal stage information for a job in service is bounded and is not asserted to be the same state variable. Subdivision preserves nilpotence and total offered loads and changes no external period, delay or initial count in the empty system. This argument allows consecutive visits to the **same station** in distinct classes, as permitted by the model.

## 4. Finite replay

Run `python3 -B check_empty.py` next to [check.py](check.py). The [companion replay](check_empty.py) checks a small halting program on loaded inputs 0, 1 and 4, and a looping one on input 1, for 700 frames each. The first three networks are checked identical class by class after suppressing the marker period. For the halting program on input 1 it also checks all 102,052 corresponding scaled starts in the first 36 frames of the §8 clock-converted network, including boot through frame 22 and the input trigger in frame 32. This uses the positive-integer-duration implementation before unit subdivision. The examples are not universal programs and the finite diagnostics are not premises of the proof.

A [separate short replay](check_unit.py), run with `python3 -B check_unit.py`, checks subdivision itself on a 37-frame input-1 prefix. It compares all 6,126,122 old class starts (including clock and delay classes) against the corresponding first-stage starts among 48,130 unit-service classes, and verifies that the strict maximum load remains 165/166.
