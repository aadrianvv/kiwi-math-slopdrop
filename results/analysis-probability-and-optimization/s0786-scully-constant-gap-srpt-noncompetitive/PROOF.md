# No competitive constant preemption gap for SRPT

Research draft, 18 December 2026, independently checked within the project and not externally refereed. [Scully (2019), “Known Job Sizes,” printed p. 311](https://pubsonline.informs.org/doi/pdf/10.1287/stsy.2019.0047#page=1) asks whether the constant-preemption-gap modification of SRPT is competitive with optimal mean response. It is not: even the best gap for the given law has an unbounded ratio at fixed arrival rate, fixed nonzero interruption delay, and fixed nominal load. This addresses competition among these policies, not identification of the optimal scheduling rule.

## 1. Setting and witness

Jobs arrive as a rate-one Poisson process, with known iid sizes and preempt-resume service at rate one. Interrupting an unfinished job costs one unit of uninterruptible time, with no charge on ordinary completion. For a gap \(p\ge0\), standard gap-SRPT interrupts the active job if an available job has strictly more than \(p\) less remaining work, and does not interrupt it otherwise. The lower bound only uses two features of that rule: a short arrival triggering this inequality during actual service causes an interruption, and no interruption is allowed when the active residual is below \(p\). It is independent of tie breaking and of whether a destination is locked before the interruption delay. A rule that sometimes deliberately declines a strict qualifying preemption, e.g. a timed batching rule, is not this constant-gap algorithm.

Take a fixed short size \(b=1/10\), long size \(L\ge10\), and long probability
\[
 q=\frac{4/5}{L-1/10}.
\]
Then the nominal load is exactly \(\mathbb EB=9/10\). We prove that every finite-mean stationary gap rule has mean response at least \(L/4\), whereas one common nonanticipating policy for every \(L\) has stationary mean response below \(420\). A gap rule without finite stationary mean cannot improve the comparison. In particular \(p\) may be chosen with full knowledge of \(L\) and the law and may be restricted to \(p>1\), as in the original formulation.

## 2. Vulnerable real service uses the overhead budget

In a stationary finite-mean regime every job completes almost surely. A long job receives precisely \((L-p-b)_+\) units of real service at remaining work \(>p+b\), regardless of how often it is interrupted. The stationary fraction of time spent on this vulnerable real service is thus \(q(L-p-b)_+\). Formally, transport the real service time in that interval of residual levels to each long job's arrival, and use stationarity and rate \(q\); no finite workload moment is needed. Short arrivals form a Poisson stream of rate \(1-q\), so its predictable rate of hits of the vulnerable state is \((1-q)q(L-p-b)_+\). Each such hit forces a distinct interruption, which by convention incurs one unit of server time, disjoint from all real service. Total real service has stationary fraction \(9/10\), by the same reward accounting. Consequently
\[
 (1-q)q(L-p-b)_+\le 1/10.
 \tag{1}
\]
Since \(q\le1/10\) and \(qL\ge4/5\), this implies \((L-p-b)_+/L\le5/36<1/7\). In particular \(p\ge4L/5\) for \(L\ge10\).

## 3. The protected tail makes mean response grow

No job can interrupt an incumbent with remaining work \(r<p\), since all competitor residuals are nonnegative. So on reaching remaining work \(\min(p,L)\), the long job cannot be passed before its completion, and an arrival there waits at least the incumbent's residual real service. For each long job the integral of this remaining work over its final \(\min(p,L)\) units of actual service is \(\min(p,L)^2/2\). Transporting that integral to its arrival, and sampling the resulting pre-arrival residual by the full Poisson stream, gives
\[
 \mathbb E^{\rm arr}T_{\rm gap}\ \ge\ \frac{q}{2}\min(p,L)^2
 \ \ge\ \frac{32}{125}L\ >\ L/4 .
 \tag{2}
\]
Endpoint equality in the preemption test has no bearing on this occupation identity. The inequalities in §§2–3 use only finite response and the structural preemption rule, rather than a proposed approximation formula for its stationary law.

## 4. One uniformly bounded comparator

Use the latest-original-arrival discipline with a real-service quantum \(h=20\), choosing the latest job at each dispatch. Interrupt an unfinished incumbent only if another job is chosen; ordinary completions are free. Even if the new choice is locked while saving the old job, each setup is charged to a different completed nonterminal quantum of its outgoing job, so a job of size \(B\) brings at most \(V(B)=B+\lfloor B/20\rfloor\) units including such charges. Thus \(\mathbb EV\le(21/20)(9/10)=189/200<1\).

From an empty epoch, while the queue is not empty the clock is real service or an actual interruption setup, both charged as above. The first busy duration is at most that of a compound-Poisson workload of initial mark \(V(B)\) and input marks \(V\). For a tagged arrival until its departure, only its own mark, later arrivals' marks, and an initial older lock of at most \(h+2=22\) can occupy the server. The last bound includes a potentially unfinished setup and real quantum already locked at arrival, plus one new outgoing setup charge to that older job before the first new selection. All subsequent selections are at least as recent as the tag as long as it is present. To see the bounds in expectation, stop the clock also at deterministic \(t\); expected charged Poisson input through the stopped duration is \(\mathbb EV\) times its expectation. Move this term to the left and let \(t\) increase. The busy period has finite mean, giving the regenerative stationary model, and the mean tagged response therein is at most
\[
 \frac{22+\mathbb EV}{1-\mathbb EV}\ \le\ \frac{4589}{11}\ <420 .
\]
This policy uses no individual size information. Combining it with (2) proves divergence of the ratio to the infimum over admissible policies, since the latter is at most \(420\).

## 5. Prior scope

[Görg, 1986](https://doi.org/10.1109/TCOM.1986.1096548) introduced and analyzed the deterministic-overhead constant-gap model. In 2019 Scully explicitly cites this analysis and separates the competitiveness question from choosing a gap to perform well on a particular input. More recently, [Ramakrishna–Peng–Scully, arXiv:2605.01522 §§1.3.1, 5, 7](https://arxiv.org/pdf/2605.01522) treat exact response transforms and effective loads for static class priorities with pause/resume costs, and distinguish Görg's earlier deterministic pause-cost analysis. Their conclusion leaves dynamic age-based priorities to subsequent work. The comparison here is an order-\(L\) lower bound uniformly over **all** gaps against a single bounded-response policy, not a new transform or implementation of the classical gap rule. The complementary stationary existence and moment question from Scully's p. 312 is treated in [the companion](../s0514-scully-finite-mean-response-preemption-delay/PROOF.md).
