# A subcritical join-the-shortest-queue system with a continuum of stationary regimes

Foss, *Some open problems related to stability* (2009), [§2, PDF p. 4](https://arxiv.org/pdf/0909.0462#page=4), considers two identical servers with separate queues, stationary ergodic interarrival/service pairs, and a new customer routed to the shortest **queue by customer count**, with random choice on ties. He asks how many stationary regimes may occur under the load condition alone, and whether weak or total-variation convergence follows without further conditions. His input hypothesis is ergodicity of the joint sequence, not aperiodicity or mixing.

We give one example with strictly positive bounded inputs and load \(3/2<2\) that has continuum-many distinct stationary regimes, even for unordered workloads and also for ordinary-time queue lengths. This is the maximal cardinality of Borel probability laws on the usual queue state space. With the same stationary ergodic input, the unordered prearrival workload distribution can fail to converge weakly from a fixed deterministic initial state **independent of the input**, so it cannot converge in TV either. A second construction retains continuum-many stationary regimes with an exponentially mixing arrival-index input. The weak nonconvergence assertion is made only for the first, periodic construction. Neither example purports to characterize all sufficient uniqueness or convergence hypotheses. It uses count routing and is not a common-queue FCFS or least-workload counterexample.

## 1. The input and its continuum of cycles

Repeat a marked word of period 10 in continuous time, with its three arrivals as follows:
\[
\begin{array}{c|ccc}
\text{offset}&0&29/4&31/4\\
\text{required service}&10&4&1\\
\text{gap to next arrival}&29/4&1/2&9/4.
\end{array}
\]
At arrival epochs, the joint interarrival/service sequence is made stationary by choosing its initial rotation uniformly among the three possibilities. This is an ergodic three-cycle under shift. Independent iid uniform tie marks, if included in the driving sequence, preserve ergodicity: the shift cubed is an ergodic Bernoulli shift within each phase, and the shift cycles the phases. At ordinary times, use a uniform shift of the physical period; its law is stationary and ergodic under the full continuous time translation action. The total service input per period is 15, strictly below the available 20.

Write \(A,B\) for the two servers. For any fixed \(\delta\in(31/4,10)\), consider the following state immediately before a long arrival at offset 0. Server \(A\) has one job already in service with residual \(\delta\). Server \(B\) has two: a first job with residual \(5/4\), and a following job of service time 1. Then the long arrival goes to \(A\), by the strict count comparison \(1<2\). The two existing jobs at \(B\) finish at offsets \(5/4,9/4\); it is then empty until offset \(29/4\). Server \(A\) has two jobs until offset \(\delta>31/4\). Thus the two short arrivals, at offsets \(29/4\) and \(31/4\), join \(B\), by the strict count comparisons \(0<2\) and \(1<2\). The first begins immediately and finishes at offset \(45/4=10+5/4\), and the second finishes one unit later. At offset \(\delta\), the old job of \(A\) finishes and the new long job starts, so at offset 10 its residual is again \(\delta\). The whole marked state repeats; no tie-rule choice was used anywhere on the cycle.

For each \(\delta\) this constructs a two-sided stationary regime on the same stationary ergodic input: choose the queue state at the origin to be the corresponding phase of the cycle. At arrival phases \(0,29/4,31/4\), the two total workloads sum respectively to
\[
                  \delta+9/4,\qquad
                  \delta+11/4,\qquad
                  \delta+23/4 .
\]
Thus their stationary mean depends strictly on \(\delta\), even when server names are forgotten. In ordinary time the number at \(A\) is two for a time \(\delta\) and one for the remainder of the period, while the evolution of queue length at \(B\) does not depend on \(\delta\). Hence the ordinary-time mean total queue length also depends strictly on \(\delta\). These are distinct stationary laws, not just distinct starting phases of one periodic law. A countably generated Borel state space has at most continuum-many probability laws, so the example achieves the maximal possible cardinality.

## 2. Weak nonconvergence from a fixed initial state

Take an irrational \(\delta\in(31/4,10)\) and the deterministic initial state just described: at \(A\) one residual \(\delta\), at \(B\) a residual \(5/4\) and a queued job of size 1. Use it at the first observed prearrival time, indexed \(0\), **independently** of the still uniform input rotation. For the one-third of the sample space on which the first arrival is long, the strict cycle of §1 holds, so at every \(n=3m\) the workload at \(A\) is \(\delta\).

The other starting phases and all subsequent tie outcomes need not be analyzed. The workload at \(B\) always lies on the quarter-integer grid when observed prearrival: its initial workload lies there, all service additions are integers, all elapsed gaps are on that grid, and subtraction is truncated at zero. The workload at \(A\) shares this property once it has emptied. Until then its workload is \(\delta\) plus an integer service total minus the elapsed time. For \(n=3m+1\) the elapsed time is \(10m+g\), where \(g\in\{29/4,1/2,9/4\}\) according to the initial rotation. Hence at these indices the fractional part of either workload lies in the finite set
\[
     \{0,1/4,1/2,3/4\}\ \cup\
        \{(\delta-1/4)\bmod1,\;(\delta-1/2)\bmod1\},
\]
which does not contain \(\delta\bmod1\). Choose a continuous \(1\)-periodic \(g_0:\mathbb R\to[0,1]\) which is one at \(\delta\) and vanishes at this finite set, for example a small nonnegative bump on the circle. The symmetric bounded continuous test \(g_0(w_A)+g_0(w_B)\) has expectation at least \(1/3\) at \(n=3m\) and exactly zero at \(n=3m+1\). Therefore the prearrival workload laws fail weak convergence, including as unordered vectors. This failure is not inferred merely from the existence of multiple stationary phases.

**Priority check.** The literal question is on [Foss's original arXiv PDF p. 4](https://arxiv.org/pdf/0909.0462#page=4), lines of §2 following “Further problems on multi-server queues.” The neighboring §1 examples concern common-queue FCFS, not shortest-count routing; stationary models with independent exponential arrivals/services exclude this periodic input. Targeted searches for his exact §2 stationary-regime question and periodic JSQ did not locate this continuum construction or the independent-initialization workload obstruction.

## 3. A continuum of regimes even with exponentially mixing input

Aperiodicity or exponential mixing of the *arrival-index input* does not restore uniqueness. Let independent blocks have lengths \(L\in\{10,10+\sqrt2/10\}\), equally likely, and an independent fair Bernoulli mark \(J\). Each block has an arrival at offset \(0\) of service requirement exactly its own length \(L\), plus the short arrivals at offsets \(29/4,31/4\) of service \(4,1\). When \(J=1\), it also has a service-one arrival at offset \(4\). All service requirements and all interarrival gaps are positive and bounded. The mean load is
\[
    \frac{\mathbb E L+5+\mathbb E J}{\mathbb E L}
       =1+\frac{11/2}{\mathbb E L}<2.
\]
In arrival index this is a finite-state Markov phase process: its state gives the current block length, whether the optional arrival is present, and the index of the arrival in that block. It advances deterministically within the block, then selects a fresh independent pair \((L,J)\). It is irreducible and aperiodic: a state at a block start can return after complete block sequences whose lengths in steps have gcd one, since both three and four arrivals occur with positive probability. Use its two-sided stationary law. The pair of current service and gap to next arrival is a function of the phase, so the joint pair process is exponentially mixing. Independent tie marks do not affect that conclusion.

At a long arrival, give \(A\) one job with residual \(\delta\in(31/4,10)\), and give \(B\) two jobs, the first with residual \(45/4-L_{\rm prev}>0\) and the second queued with service 1, where \(L_{\rm prev}\) is the previous block's length. These are legitimate states defined using the preceding and current marks of the two-sided phase process; in particular the input law does not depend on \(\delta\). The new long job goes to \(A\), which has two jobs until \(\delta\). Server \(B\) clears the inherited jobs by offset \(9/4\), and the optional offset-4 arrival, if present, finishes there at offset 5. The two late short jobs therefore go to \(B\) by the same strict comparisons as before; they finish at \(45/4,49/4\), both after the next long arrival. At the boundary \(L\), server \(A\) has the new long job with residual \(\delta+L-L=\delta\). Server \(B\) has residual \(45/4-L\) plus the queued unit job. This is the claimed state for the next block. No ties occur.

At each prearrival phase, the summed workload at \(A,B\) is \(\delta\) plus a quantity depending only on the phase and block marks; the term at \(A\) is \(\delta\) at a long arrival and \(\delta+L-t\) at a short arrival of offset \(t\). Thus all these regimes have distinct unordered workload laws. One may also use the usual length-biased stationary suspension of the iid blocks to obtain ordinary-time stationary queues: the mean queue length at \(A\) is \(1+\delta/\mathbb E L\), and the law at \(B\) does not depend on \(\delta\). The mixing assertion here is for the arrival-index driving sequence; no physical-time mixing or independent-initialization nonconvergence is required for this second construction.
