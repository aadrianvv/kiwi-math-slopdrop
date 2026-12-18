# Deliberate idling is necessary for four unweighted stochastic jobs

**Theorem.** For two identical machines and four independent jobs, all released at time zero, with nonpreemptive processing and expected unweighted total completion time as objective, every work-conserving policy can be strictly suboptimal. Each processing-time law can have exactly two strictly positive atoms. There is also a counterexample with independent smooth compactly supported processing-time densities. Four jobs are necessary for a counterexample on two machines.

This answers the literal general-distribution question in [Richard Weber’s author problem list, “The unimportance of inserted idle time”](https://www.statslab.cam.ac.uk/~rrw1/research/unsolved.html). Weber separately says that he may have intended exponential laws. For that reading the answer is positive already: SEPT is optimal for independent exponential jobs with possibly different rates, and more generally for stochastically ordered independent laws [Weber–Varaiya–Walrand 1986, Theorem 1 and discussion](https://www.statslab.cam.ac.uk/~rrw1/publications/Weber%20Varaiya%20Walrand%201986%20Scheduling%20jobs%20with%20stochastically%20ordered%20processing%20requirements%20to%20minimize%20expected%20flowtime.pdf#page=5); see the exponential antecedents [Weiss–Pinedo 1980](https://doi.org/10.2307/3212936) and [Bruno–Downey–Frederickson 1981](https://doi.org/10.1145/322234.322242). [Uetz 2003, Example 4.4 and Theorem 4.5](https://cris.maastrichtuniversity.nl/ws/files/1388515/guid-b480447d-d18b-4160-98ef-ba59f63fdd37-ASSET1.0.pdf#page=6) already gives the same information-revelation mechanism for a **weighted** five-job objective, using a very large weight to force the probe job first. The new example needs no weights, uses four genuinely two-point positive laws, and explicitly bounds policies that do not start the probe. Compare [Antoniadis–Hoeksma–Schewior–Uetz, Lemma 2.1](https://arxiv.org/html/2505.03349#S2), where the non-idling restriction is valid for two-point laws of form \(\{0,p\}\): there the running time is revealed instantly when a job is started. [Moseley–Pruhs–Uetz–Zhou, §3](https://arxiv.org/html/2601.17425v1#S3) use non-idling only on particular instances in their unweighted two-point hardness reduction.

## 1. An exact counterexample

Durations are observed through completion and elapsed service only. Let the four mutually independent job durations be
\[
\begin{array}{c|cc}
 &\text{short duration, probability}&\text{long duration, probability}\\\hline
 A&1,\ 1/2&16,\ 1/2\\
 B&2,\ 31/32&256,\ 1/32\\
 C&3,\ 1/2&4,\ 1/2\\
 R&\eta=1/64,\ 15/16&1024,\ 1/16 .
\end{array}
\]
The sum of expected processing durations is independent of the policy. We therefore compare only the expected sum of start times. Put \(p=15/16,\ q=1/16\); the needed exact values are
\[
 a=\mathbb EA=17/2,\qquad b=\mathbb EB=159/16,\qquad c=\mathbb EC=7/2,
\]
\[
 \mu_{AB}=\mathbb E\min(A,B)=55/32,\quad
 \mu_{AC}=9/4,\quad \mu_{BC}=131/64 .
\]
For example, \(\mu_{AB}=\frac12\cdot1+\frac12[(31/32)\cdot2+(1/32)\cdot16]\). Thus the best pair of the three jobs when both machines are free is \(A,B\), starting the third when either finishes. On a single machine the short-mean order is \(C,A,B\).

An idling policy starts only \(R\) at time zero and waits until \(\eta\). If it has completed, start \(A,B\) simultaneously, and start \(C\) after the first of those completions. If it has not completed, start \(C,A,B\) consecutively on the other machine; their total duration is always below \(1024-\eta\). The expected sum of starts is exactly
\[
 W_{\rm idle}=3\eta+p\mu_{AB}+q(2c+a)=2690/1024 .
\]

For any work-conserving policy, fix its initial service pair. If it excludes \(R\), both remaining starts are at least the first completion of that initial pair, so the expected sum is at least \(2\mu_{AB}=3520/1024\). If it contains \(R\) and \(X\in\{A,B,C\}\), condition on the two realizations of \(R\):
* On the short event, the policy must choose one of the two untouched jobs \(Y\) at time \(\eta\), with no information on its duration or on \(X\) beyond \(X>\eta\), which is certain. The last job starts at \(\min(X,\eta+Y)\), so the conditional expected start sum is at least \(\eta+\min_{Y\ne R,X}\mathbb E\min(X,Y)\).
* On the long event, \(R\) cannot finish until after all three other jobs are complete, even if they have been run serially. After completion of \(X\), the two other jobs’ durations are still independent of all observations of \(X\), so the shorter-mean one minimizes the expected last start. The conditional expected start sum is at least \(2\mathbb EX+\min_{Y\ne R,X}\mathbb EY\).

Substituting gives lower bounds \(2977/1024\), \(3161/1024\), \(2972/1024\) for initial pairs \(RA,RB,RC\), respectively; these include \(p\eta=15/1024\). The smallest lower bound is \(282/1024>0\) above the idling value. Randomized initial choices take mixtures of the same lower bounds. All subsequent adaptive dispatches are included in the argument. Multiplication by 64 makes every processing duration an integer.

## 2. Smooth laws and minimality

Replace each length by itself plus an independent centered random variable supported in \((-\delta,\delta)\) with a smooth density, taking \(\delta<\eta/2\). The same idling policy with waiting time \(\eta+\delta\) distinguishes the two disjoint duration bands of \(R\). Its value increases by at most \(4\delta\): the waiting term increases by \(3\delta\), the pair minimum changes by at most \(\delta\), and the serial mean terms do not change. In the non-idling comparison each lower bound can decrease by at most \(2\delta\). The no-probe bound changes only by the perturbed minimum; on the short event \(R\) still finishes first, its time differs from \(\eta\) by at most \(\delta\), and neither the law of \(X\) nor that of the chosen untouched job is altered by revealing the short completion time of \(R\). The long-event serial comparison remains exact. Hence a sufficiently small \(\delta\) gives a strict gap with positive smooth densities on their support interiors.

For necessity of four jobs, with only three on two machines measure the objective by total starts again. A common initial delay reveals no information and cannot help. Fix a deterministic policy (or fix its independent randomization); if it starts two jobs at time zero, the only remaining start cannot be improved by idling. If it starts only \(R\), run its decision rule on the hypothetical history where \(R\) has not yet finished. Let \(t\) be the first planned start of another job on that history, and let \(X\) be this job, or an arbitrary remaining job if there is no such start. Neither identity nor time uses any duration observation on that history. Instead start \(R,X\) at time zero and start the third job at \(\min(R,X)\). On a sample where \(R\le t\), the original policy starts both other jobs no earlier than \(R\). On a sample where \(R>t\), the original policy starts \(X\) at \(t\) and can start the last job no earlier than \(\min(R,t+X)\). In both cases the new total start time is pathwise no larger. This proves a work-conserving optimum is always available with three jobs on two machines, and completes the minimality claim.
[The all-machine-count annex](weber-deliberate-idling-minimal-all-machine-counts.md) proves the exact \(m+2\) threshold for every \(m\ge2\) with positive two-point laws.
