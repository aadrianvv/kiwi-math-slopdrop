# Critical null recurrence for identical-copy FCFS redundancy with one omitted server

Research draft, 18 December 2026. Targeted internal proof and literature audit completed 22 December 2026; see S1405 review report. No external refereeing.

Consider k≥3 homogeneous unit-speed FCFS servers with Poisson arrivals of rate a. Each job chooses a uniformly random set of d=k−1 servers, independently of everything else, and places an identical size B replica on each. The job leaves on the first completion, immediately canceling all other replicas. The B's are iid, strictly positive, with 0<m=EB<∞. We take the regenerative class started empty.

**Theorem.** At a=2/m the queue returns to empty after every busy period almost surely, but its empty-to-empty cycle has infinite mean. In particular, the memoryless ordered queue of Anton–Ayesta–Jonckheere–Verloop is null recurrent at its d=k−1 capacity boundary, not transient. No moment above the first is required for the regenerative statement.

**Source/scope.** [Anton–Ayesta–Jonckheere–Verloop, Operations Research 69 (2021), 1540–1565](https://doi.org/10.1287/opre.2020.2030), [public preprint §5, Proposition 4 and paragraph below Figure 3](https://arxiv.org/pdf/1903.04414#page=9), prove strict-side stability/instability for exponential copies and compute saturated capacity 2μ for d=k−1. Their formal proposition does not distinguish null recurrence from transience at equality. The basic finite-server workload update is standard; see [Stolyar, Stochastic Systems 12 (2022), 340–372](https://doi.org/10.1287/stsy.2022.0094), [preprint §§3, 5.1 and 8](https://arxiv.org/pdf/2105.14143#page=17). His Theorem 5.1 and proof already exclude positive recurrence at the critical rate for the corresponding exchangeable model under his model assumptions. The conclusion here is almost-sure recurrence of the empty atom at equality, under only a finite mean. For nearby shorter-queue/workload routing, [Moyal–Perry, *Stability of Parallel Server Systems*, §2.2](https://arxiv.org/pdf/1904.10331#page=3) treats stability/noisy routing and explicitly leaves critical recurrence versus transience undifferentiated in its Corollary 1; this is not a claim of novelty for the stability threshold. A targeted search located no previous critical empty-return classification for this identical-copy case.

## 1. Exact two-workload reduction

For each server its workload at time t is the time until it is completely free if there are no further arrivals. It is well-defined using only the jobs up to t: later jobs cannot change the service received by an earlier job at any server before it finishes. More explicitly, if T_j and D_j are the arrival and departure epoch of job j and S_j is its server set, its hypothetical start at s∈S_j is the maximum of T_j and all D_i with i<j and s∈S_i. Until its own departure the job remains in every one of its compatible lines; hence it starts at this hypothetical time if still alive, and D_j is the minimum of these hypothetical starts plus B_j. A later job cannot block any one of these starts. This also proves the update by induction on arrival index even when departure order differs.

With prearrival workloads w_s and B=x, the time from arrival until this job completes is d_x=x+min_{s∈S_j} w_s. Each selected server's workload changes to max(w_s,d_x); all other workloads are unchanged. Between arrivals positive workloads decrease at unit speed and stop at zero. The maximum is the total time to clear all current jobs without further arrivals; it vanishes precisely at an empty epoch.

Starting empty, after every update the workload vector consists of k−1 coordinates equal to H and one L≤H, with the same representation between arrivals. Indeed, if the omitted server is the distinguished low server, the update is (H,L)→(H+x,L). If not, at least one high server is selected (k≥3); the selected low workload becomes L+x. If this is at most H then the high workloads do not change; if it exceeds H then all selected servers share the new high and the omitted server has the old high. Thus this second case is exactly the result of adding x to L and reordering the two coordinates. At a tie choose any distinguished low label, since both cases produce the same sorted pair. Conditional on the past, the first case has probability p=1/k<1/2, independent of B. Hence the pair has the same dynamics as two workloads where each arrival goes to the higher with probability p and the lower otherwise, both positive coordinates draining at speed one.

## 2. A corrected logarithm at the critical rate

Set S=H+L, Δ=H−L, M=1+S, r=Δ/M, and let
\[
 V(H,L)=\log M+\tfrac14 r^3,\qquad
 Q(M)=\mathbb E\{B/M-\log(1+B/M)\}.
\]
Then Q(M)≥c_0/M² for M sufficiently large, by restricting B to a fixed positive bounded interval of positive probability. Also M Q(M)→0 by dominated convergence using the finite mean. For a generic independent jump put u=B/M and θ=u/(1+u). Since \(u-\log(1+u)=\int_0^u t/(1+t)\,dt\ge u^2/[2(1+u)]\), we have
\[
 \mathbb E\theta^2,\quad\mathbb E\theta^3,\quad m/M-\mathbb E\theta\ \le 2Q(M).
\]
In particular \(M\mathbb E\theta\to m\). Define \(J_M(\Delta)=\mathbb E[(B-\Delta)_+/(M+B)]\le M^{-1}\mathbb E(B-\Delta)_+\).

Each arrival adds B to S. The increment h in r is \((1-r)\theta\) for the high choice and \((-1-r)\theta+2(B-\Delta)_+/(M+B)\) otherwise. Thus
\[
 \mathbb E h=[(2p-1)-r]\mathbb E\theta+2(1-p)J_M(\Delta).
\]
In either case \(-2\theta\le h\le\theta\), since the absolute increment of Δ is at most B and \(\Delta'\le\Delta+B\). Consequently the cube's jump is bounded above in expectation by \(3r^2\mathbb E h+12r\,\mathbb E\theta^2+\mathbb E\theta^3\).

Write \(\mathcal L\) for the deterministic derivative between arrivals plus a times the expected jump. In the interior L>0, M decreases at speed two and Δ is constant. With am=2 the logarithm contributes \(-aQ(M)\). In the cube's first derivative the deterministic \(2r/M\) offsets \(a r\mathbb E\theta\), up to \(a r(m/M-\mathbb E\theta)\). Hence
\[
 \mathcal L V\le -aQ(M)
  +\tfrac{3a}{4}r^2\big[(2p-1)\mathbb E\theta+2(1-p)J_M(\Delta)\big]
  +\tfrac{a}{4}(6r^3+24r+2)Q(M).                         \tag{1}
\]
Choose D<∞ such that \(2(1-p)\mathbb E(B-D)_+<(1-2p)m/4\). For all sufficiently large M and all Δ≥D the bracket in (1) is at most \(-c_1/M\). If Δ<D then r≤D/M, and its possibly positive contribution is O(M^-3)=o(Q(M)). Choose r_0>0 so small that \((6r_0^3+24r_0+2)/4<3/4\). This proves \(\mathcal L V<0\) for M large when r≤r_0. When r>r_0 and M is large, Δ≥D and the negative bracket contributes order \(-1/M\); all Q terms are o(1/M). This proves the interior inequality everywhere outside a fixed compact set.

On the idle boundary L=0<H, Δ=S, r=1-1/M, and the deterministic derivative of r is \(-1/M^2\). The logarithm contributes at most \(1/M\). Now \(M J_M(\Delta)\to0\) as Δ→∞. The cube remainder is O(Q(M))=o(1/M), and its first-order jump contribution (including the coefficient 1/4) is
\[
 \tfrac{3a}{4}r^2\,\mathbb E h
   =-\frac{3(1-p)+o(1)}{M}.
\]
Since 3(1-p)>1, the same nonpositive generator inequality holds on the idle boundary for M large.

## 3. Recurrence of the empty atom and infinite mean

Choose C so the preceding inequality holds for S>C. Starting at a fixed finite S>C, let \(\tau_C=\inf\{t:S(t)\le C\}\) and \(\sigma_N=\inf\{t:S(t)\ge N\}\), with N>S. The stopped generator identity at \(\tau_C\wedge\sigma_N\wedge t\) gives expected V at most its initial value. It applies directly by compensating the finitely many jumps up to t: the deterministic derivative is bounded and absolute jumps in V are bounded by \(\log(1+B)+1/4\), which is integrable. A possible crossing overshoot causes no problem and V≥log(1+N) there. Letting t→∞ gives \(\mathbb P(\sigma_N<\tau_C)\le V(H(0),L(0))/\log(1+N)\). Thus if the process never hits the compact, its S must stay bounded almost surely. But Poisson interarrival times almost surely have arbitrarily large gaps, each of which empties every workload below its length. Therefore \(\tau_C<\infty\) a.s.

At every visit to S≤C the conditional probability of no arrivals during the next C+1 time units is \(\exp[-a(C+1)]>0\); this empties the process. After any unsuccessful window start the next attempt at its end or at the next entry to S≤C, whichever is later. The compact-return conclusion and the strong Markov property give a.s. emptying by geometric trials. From an empty start the same reasoning applies after the first arrival, and then to each later cycle. For strictly positive workloads, emptiness of the pair is exactly the true empty queue. For exponential B the usual ordered type-word is an irreducible chain in this class: every prescribed finite word is reached from empty by successive arrivals before any service completion, an event of positive probability.

Let T be the first return to empty after the first arrival, starting at time 0 empty. If \(\mathbb E T<\infty\), summing the S dynamics and compensating the marked Poisson jumps gives
\[
 0=\mathbb E S(T)=am\,\mathbb E T
       -\mathbb E\int_0^T \big(\mathbf 1_{H(t)>0}+\mathbf 1_{L(t)>0}\big)\,dt.
\]
For the compound Poisson term one may compensate up to \(T\wedge n\), then take monotone limits of the cumulative service marks and elapsed time. The integral is strictly less in expectation than \(2\,\mathbb E T\) because both coordinates vanish before the first arrival, which has mean 1/a. This contradicts am=2. Recurrence is therefore null.

## 4. Locating the same boundary for nonexponential B (strict sides)

For completeness, in the simultaneous-arrival batch with iid marks, the S coordinate after n jobs is \(\sum_{i\le n}B_i\). Its gap after each job satisfies \(\Delta_i\le\max(\Delta_{i-1}+Z_i,B_i)\), where \(Z_i=+B_i\) for a higher assignment and \(-B_i\) otherwise. These sign/size pairs are iid, including at ties with the distinguished-label convention. Starting at gap zero and iterating yields the upper bound \(\max_{1\le j\le n}(B_j+\sum_{i=j+1}^n Z_i)\), since the j=1 term also bounds \(\sum_{i=1}^n Z_i\). By reversing the iid pairs this upper bound has the law of \(\max_{1\le j\le n}(B_j+\sum_{i<j} Z_i)\), tight in n because \(\mathbb E Z_i=(2p-1)m<0\) and \(B_j/j\to0\) a.s. by the integrable-tail bound and Borel–Cantelli. Thus \(\Delta_n/n\to0\) in probability; since \(\Delta_n\le\sum_{i\le n}B_i\), uniform integrability of the sample averages gives \(L^1\) convergence. The batch makespan \(H_n=(S_n+\Delta_n)/2\) therefore has \(\mathbb E H_n/n\to m/2\).

For a<2/m take n with \(\mathbb E H_n<n/a\). Delaying each consecutive n-job block until its last arrival and until the preceding block finishes only delays individual departures, by the max–min arrival recursion in §1. The resulting GI/GI/1 block queue has independent service times H_n and gamma interarrival times of mean n/a, and is stable by negative-drift Lindley recursion. Its stationary backward construction bounds the original backward construction, giving a proper stationary queue; a positive-length Poisson gap from any finite state can drain it. This is the standard [Baccelli–Foss batching comparison, *Annals of Applied Probability* 14 (2004), §2.5.1](https://arxiv.org/pdf/math/0405281#page=6), stated here only to locate the boundary. For a>2/m the pair directly satisfies \(S(t)\ge\sum_{T_i\le t}B_i-2t\), which goes to infinity almost surely. Neither strict-side fact is counted as a separate result.
