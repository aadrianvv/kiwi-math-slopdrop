# Deterministic unit service can lose to exponential service: a sharp light-traffic counterexample

## 1. Exact scope and statements

In [Harchol–Balter's 1996 thesis, §6.1, Conjecture 1, printed p. 57](https://www.cs.cmu.edu/~harchol/Thesis/mythesis.pdf#page=70), the question is whether deterministic service of common duration 1 gives no more average FCFS waiting than independent exponential services of mean 1 under arbitrary routing. The thesis explicitly suggests starting with the light-traffic two-packet case and treats simultaneous deterministic arrivals as fair ties. Harchol–Balter's [1995 report, §§2–4](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1995/CSD-95-885.pdf#page=4) already develops the general two-packet light-traffic criterion (using the processor-sharing reference), discusses repeated equal-service encounters, and gives a particular repetitive network. [Harchol–Balter and Wolfe](https://digicoll.lib.berkeley.edu/record/139770/files/CSD-94-820.pdf#page=2) prove the comparison at all loads for Markovian routing. Neither prior gives an equal-mean counterexample or the extremal two-route bound below. The [1994 Harchol–Balter–Wolfe counterexample](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1994/5747.html), reproduced in the thesis Chapter 5, has unequal means; the thesis explicitly poses its equal-mean conjecture afterward. [Thesis §2.2, printed p. 12](https://www.cs.cmu.edu/~harchol/Thesis/mythesis.pdf#page=25) allows a fixed route carried by each arriving job, as in our construction. The same-unit persistent-route versus fresh-routing-proportions comparison is a different question: both of its service models are deterministic.

Consider a finite directed acyclic network of single-server queues, and a finite list of nonempty deterministic routes \(R_i\) selected independently at each external arrival with probabilities \(p_i>0\). Arrivals form a Poisson process of rate \(\lambda\). Service is nonpreemptive FCFS, with independent fair coins for two-packet ties; the tie rule for three or more packets is immaterial to the result. Write \(D_D(\lambda),D_E(\lambda)\) for average total queueing time (service excluded), respectively with all services 1 and with independent rate-1 exponential services. Write \(k_i=|R_i|\), \(n_{ij}=|R_i\cap R_j|\), and \(b_v=\sum_{i:v\in R_i}p_i\).

For a fixed pair of routes, put the first labeled job's external arrival at 0 and the other at signed time \(x\); let \(B_{ij}\) be the integral over \(x\in\mathbb R\) of the expected sum of their two queueing times in the otherwise empty deterministic network. If \(n_{ij}=0\), this is zero. If \(n=n_{ij}\ge1\), then
\[
 B_{ij}\le \frac52 n-\frac32.
 \tag{1}
\]
In particular \(B_{ij}=1\) for \(n=1\). Monotone consecutive route offsets yield \(B_{ij}=(5/2)n-7/2+2^{2-n}\), so the leading coefficient \(5/2\) in (1) cannot decrease.

Consequently every fixed network above has
\[
 \lim_{\lambda\downarrow0}\frac{D_D(\lambda)}{D_E(\lambda)}\le \frac54.
 \tag{2}
\]
**The supremum of the limit in (2), over all such finite acyclic networks, is exactly \(5/4\)**. In particular there is a finite acyclic network with independent fair FCFS tie-breaking for which \(D_D(\lambda)>D_E(\lambda)\) for all sufficiently small positive \(\lambda\), refuting Conjecture 1 even in the light-traffic subclass singled out in the thesis. All arrivals in the construction can enter at one server. First we prove the upper bound via a lattice transport potential, then attain it asymptotically by making every distinct route group approach the sharp two-route coefficient simultaneously.

In the other direction, if at most four routes of length at least two use each server, then \(D_D(\lambda)<D_E(\lambda)\) at sufficiently small positive \(\lambda\). There is no restriction on the number of length-one routes using a server. All light-traffic expansions and sufficiently-small thresholds are for a *fixed* finite network. We do not claim a uniform bound at noninfinitesimal load, or the upper bound for cyclic routes.

## 2. Signed two-route recursion and the sharp coefficient

Since the graph is acyclic, two routes visit their common servers in the same order. Just before the \(j\)-th common server, the difference of their arrival times is \(z-w_j\), where \(w_j\) is the first route's zero-based position of this server minus the second's, and \(z\) is \(x\) plus the second job's earlier cumulative waiting minus the first's. Write \(w=w_j\). A unit FCFS server leaves \(z\) unchanged outside \((w-1,w+1)\), sends \(w-1<z<w\) to \(w-1\), \(w<z<w+1\) to \(w+1\), and splits \(z=w\) equally between \(w-1,w+1\). Its total waiting is \((1-|z-w|)_+\). This update depends only on the current \(z\); conditional distributions therefore compose in common-server order even when a wall reappears or successive walls are distant. Between common servers neither job waits.

Initially \(z\) has Lebesgue measure, since we integrate the signed offset \(x\). Every open unit interval whose endpoint is used as a wall is removed at the first such use, contributes \(1/2\) to integrated waiting, and puts an atom of mass 1 at its *opposite* endpoint. Subsequent visits can only move atoms at the visited integer: an atom of mass \(a\) contributes \(a\) to integrated waiting, and sends \(a/2\) to each adjacent integer.

Restrict attention to the finite integer interval from \(\min_jw_j-1\) to \(\max_jw_j+1\), with its nearest-neighbor edges; every wall is internal. Orient each edge from the endpoint whose first visit as a wall comes earlier to the one whose first visit comes later, regarding an unvisited endpoint as visited at time \(+\infty\), and orient arbitrarily if both endpoints are unvisited. The orientation sign \(\epsilon_i\) on \([i,i+1]\) is \(+1\) for rightward, \(-1\) for leftward. Preload a virtual initial atom of unit mass at the head of each edge. Whenever the edge has a visited endpoint, the actual continuous injection is precisely at its head, strictly before that head's first visit or at a never-visited head; mass preloaded sooner sits immobile until the first toppling there. Edges with neither endpoint visited add only immobile virtual atoms. Thus every used wall sees exactly the true atomic mass at its toppling. The integrated continuous waiting is separately \(q/2\), where \(q\) counts edges with at least one visited endpoint.

Write \(h_i\) for the cumulative virtual mass toppled at \(i\) so far, initially zero, and \(u_i=h_{i+1}-h_i-\epsilon_i\) for the edge slopes. At an internal site \(i\), the initial virtual mass is \(1+(\epsilon_{i-1}-\epsilon_i)/2\). Just before its visit, its mass is
\[
 a = 1+\frac{h_{i-1}-2h_i+h_{i+1}+\epsilon_{i-1}-\epsilon_i}{2}
   = 1+\frac{u_i-u_{i-1}}2 .
\]
If the adjacent slopes are \((m-t,m+t)\), then \(a=1+t\ge0\). Updating \(h_i\) by \(a\) replaces those slopes by \((m+1,m-1)\), leaving others unchanged.

Use the convex staircase function
\[
 \psi(u)=\sum_{j\ge0} (|u|-(2j+1))_+,\qquad F_m(t)=\psi(m+t)+\psi(m-t).
\]
The slope of \(\psi\) jumps by one at every odd integer and nowhere else. The left and right derivatives \(F_m'(1-),F_m'(1+)\) count, respectively, odd integers in the open interval \((m-1,m+1)\) and in the corresponding closed interval. Hence \(1\in\partial F_m(1)\) for every real \(m\). The increment of the nonnegative potential \(\sum_i\psi(u_i)\) is at most \(1-t=2-a\). The initial potential is zero since \(u_i=-\epsilon_i\). A first visit with both neighbors not yet visited has \(a=0\): both virtual edge injections are away from this site and no neighbor has toppled. Its potential increment is zero, improving this upper bound by exactly 2 at each such visit.

Let \(n_0\) count these special first visits. The total atomic waiting is at most \(2n-2n_0\), by telescoping and nonnegativity of the final potential. Each consecutive component of the finite set of visited integers contributes at least one special visit (its earliest), so the touched unit intervals number \(q=\#\{\text{visited sites}\}+\#\{\text{components}\}\le n+n_0\). Thus \(B_{ij}\le 2n-2n_0+q/2 \le (5/2)n-(3/2)n_0\). The very first visit guarantees \(n_0\ge1\).

For the consecutive increasing sweep \(w_j=j-1\), the actual atom at the first used wall has mass 0. At each next wall its mass is 1 plus half the previous toppled mass: the 1 is the continuous injection from the edge between those two walls, and there are no other visits to supply it. Numbering visits by \(j=0,\ldots,n-1\), the atom masses are \(a_j=2-2^{1-j}\), and \(q=n+1\). Summing gives the stated example. The sweep is realized by a chain of \(n\) common servers where the first route has one extra private unit server between every consecutive common pair and the second goes directly. This establishes sharpness for the pair coefficient; §4 makes it simultaneously sharp across different route groups.

## 3. Regenerative coefficient and comparison

Let \(K=\max_i k_i\). A virtual work-conserving single server fed by the same external arrival clock and giving each job total service \(K\) dominates the network's total unfinished service, when the latter includes all future visits of all present jobs. Indeed that network workload increases by at most \(K\) per arrival and drains at rate at least 1 whenever nonempty. For \(\lambda K<1\), the virtual queue regenerates empty; each busy period starts with the network empty, has length \(KM\) where \(M\) is its number of arrivals, and bounds its aggregate network waiting reward by \(KM^2\). The standard single-server exploration gives \(M\) the Poisson-\(\lambda K\) Galton–Watson total-progeny law. Put \(\rho=\lambda K\); its two first moments have \(\mathbb E M=(1-\rho)^{-1}\), \(\mathbb E M^2=(1-\rho)^{-3}\) by the branching recursion. As \(\mathbb P(M=1)=e^{-\rho}\), \(\mathbb P(M=2)=\rho e^{-2\rho}\), it follows that \(\mathbb E[M^2;M\ge3]=O(\rho^2)\). One-arrival periods have zero reward. Given the initial arrival at time 0, the unnormalized density of a two-arrival busy period with second arrival at \(x\) is \(\lambda e^{-2\rho}\,dx\) on \(0<x<K\): exactly one Poisson arrival there, none in the rest of \((0,2K)\).

Divide the expected reward per cycle by \(\mathbb EM\) to obtain mean delay per external job. A two-job delay vanishes at absolute starting gap \(\ge K\), since the earlier job has already left. Two jobs of the same route have integrated delay \(1/2\) over positive starting gap: if they interfere at all, the first encounter makes their departures exactly one unit apart, and that separation persists with no subsequent waits. For distinct labeled routes, summing both chronology orders integrates the signed offset over all \(\mathbb R\). Consequently
\[
 D_D(\lambda)=\lambda A_D+O(\lambda^2),
 \quad A_D=\frac12\sum_i p_i^2+\sum_{i<j}p_i p_j B_{ij}.
 \tag{3}
\]
The network is fixed in this limit.

For the exponential model, the class-independent FCFS product form giving the benchmark is the one invoked in [Harchol–Balter's thesis, §6.3, Claim 4](https://www.cs.cmu.edu/~harchol/Thesis/mythesis.pdf#page=71), with the product form itself in Appendix A. For clarity its balance check here is elementary. In the ordered queue state \((q_v)_v\), each customer label fixes its route and phase. Assign stationary weight \(\prod_v (1-\lambda b_v)\prod_{i\text{ in }q_v}\lambda p_i\), counting labels with multiplicity. Each nonempty queue's final label identifies precisely one incoming external arrival predecessor if that phase starts its route, or one incoming service-transition predecessor if it has a previous phase (insert the label at the preceding server's head, and delete it at this tail). The predecessor weight times its transition rate is exactly the current weight in either case. Incoming transitions from customers completing their routes add total weight \(\lambda\) times current weight (insert such a label at its last server's head and sum over labels). This matches the outgoing rate, \(\lambda\) plus the number of nonempty queues. The product normalizes when \(\lambda b_v<1\), with geometric queue length at each server. For the displayed exponential expression below only small \(\lambda\) is needed; in particular the normalized law is the stationary law on the class accessible from empty, since any finite state can empty with positive probability. By Little's law, subtracting mean total service \(\sum_v b_v\) from mean total sojourn gives
\[
 D_E(\lambda)=\sum_v\frac{b_v}{1-\lambda b_v}-\sum_v b_v
 =\lambda A_E+O(\lambda^2),\qquad
 A_E=\sum_v b_v^2=\sum_i p_i^2k_i+2\sum_{i<j}p_i p_j n_{ij}.
 \tag{4}
\]
The diagonal in (3) is at most \(5/4\) times the diagonal in (4), and (1) gives the corresponding bound on each cross term. This proves (2).

Call a route long when \(k_i\ge2\). A cross term with a short route has \(n_{ij}\le1\) and contributes nonpositively to \(A_D-A_E\). For two long routes with overlap, (1) gives excess at most \(n_{ij}/2-3/2\). At every server the hypothesis and Cauchy–Schwarz give
\[
 \sum_{\substack{i<j\ \mathrm{long}\\ v\in R_i\cap R_j}}p_i p_j
 \le\frac32\sum_{\substack{i\ \mathrm{long}\\ v\in R_i}}p_i^2.
\]
Combining the cross-term estimate and the diagonal terms in (3)–(4) gives
\[
 A_D-A_E
 \le -\frac12\sum_{i\ \mathrm{short}}p_i^2
     +\sum_{i\ \mathrm{long}}\Big(\frac12-\frac14 k_i\Big)p_i^2
     -\frac32\sum_{\substack{i<j\ \mathrm{long}\\ n_{ij}>0}}p_i p_j .
\]
The right side is strictly negative unless there are only length-two routes and no pair overlaps, in which case (3)–(4) directly give \(-\tfrac32\sum_i p_i^2<0\). Strict comparison at small positive traffic now follows.


## 4. Simultaneous separated sweeps and a finite counterexample

Fix an integer \(m\ge2\) of route groups, and let the digits \(1,\ldots,d\) be labeled by the unordered pairs of distinct groups, where \(d=\binom m2\). Fix an integer \(M\ge2\). We will use \(n=M^d\) common servers, labeled by \(t\in\{0,\ldots,M-1\}^d\) in lexicographic order of the digit vector. Choose integer scales successively by
\[
 A_\ell=10M\left(1+\sum_{r<\ell}(m A_r+1)\right),\qquad 1\le\ell\le d .
\]
At digit \(\ell\), labeled by \(e_\ell=\{i,j\}\) with \(i<j\), put \(c_{i,\ell}=0,\ c_{j,\ell}=1\). Assign the other \(m-2\) groups distinct coefficients from \(\{A_\ell,2 A_\ell,\ldots,(m-2)A_\ell\}\). For group \(i\), define integer offsets \(H_i(t)=\sum_\ell c_{i,\ell}t_\ell\).

For any fixed distinct pair \(i,j\), let \(e\) be the index of its own digit. The wall at gate \(t\) is \(w(t)=H_i(t)-H_j(t)\), because the route prefixes below have a common extra shift. Its digit \(e\) coefficient is \(+1\) or \(-1\), while all other coefficients \(\Delta_\ell=c_{i,\ell}-c_{j,\ell}\) satisfy
\[
 A_\ell-1\le |\Delta_\ell|\le m A_\ell+1.
\]
For any given values of the other \(d-1\) digits, the wall sites form a consecutive interval of \(M\) integers, and appear in increasing or decreasing order as the digit \(t_e\) increases along the subsequence of gates with those other digits fixed. If two such choices of the other digits differ, let \(r\ne e\) be their largest differing digit. Any two wall sites from the corresponding intervals are at distance at least
\[
 (A_r-1)-(M-1)\sum_{\ell<r}(mA_\ell+1)-(M-1)\ge 3.
\]
Here the last subtraction allows for the \(e\)-digit difference, regardless of its place. Thus the intervals are mutually separated by at least 3 in the integer lattice. Every update only consumes an interval incident to a wall and scatters atoms one unit away. Distinct intervals of wall sites have disjoint sets of touched edges and disjoint one-step enlargements. Consequently the interleaving of their visits does not affect the dynamics within any component, and the independent component waiting integrals add. Reflecting the monotone calculation in §2 if needed, every distinct-group pair therefore has exactly
\[
 B_{ij}=M^{d-1}g(M),\qquad g(M)=\frac52 M-\frac72+2^{2-M}.
 \tag{5}
\]

Here is a literal network realizing the offsets, including the exponential-load accounting. Denote the consecutive digit vectors by \(t^{(0)},\ldots,t^{(n-1)}\). Write \(a_0=0\), and choose successive nonnegative integers \(a_j\) with
\[
 a_{j+1}-a_j
  =1+\max\left(0,\max_{1\le i\le m}\big[H_i(t^{(j)})-H_i(t^{(j+1)})\big]\right).
\]
In group \(i\), require the zero-based route position of gate \(t^{(j)}\) to be \(a_j+H_i(t^{(j)})\). This starts at 0 and increases by at least 1 at each transition. Implement the increment by the current common server followed by as many intervening private unit-service servers as necessary before the next common server (a direct edge if none are necessary). End at the last common server. This gives a DAG, since every private chain lies strictly between one pair of successive common gates. For each group introduce \(R\) equiprobable copies with disjoint private servers, retaining the same common gates and identical route positions. Each job chooses one of the \(mR\) labels independently and uniformly at the common entrance. A private chain used by a label is exclusive to it; if an increment is 1 the copies simply share the direct edge, not any private server.

For two jobs in the same group, either their labeled routes coincide, or their only common servers are the prescribed gates with all relative positions zero. In both cases \(B=1\), since each job follows the same nominal timing and the first collision leaves a separation of exactly one unit. For two jobs in different groups, the only common servers are the prescribed gates and (5) applies. Let \(P\) be the sum over the \(m\) original groups of the number of private servers before duplication; this is finite for fixed \(m,M\). Formulae (3)–(4) give exactly
\[
 A_D=\frac1{2m}+\frac{m-1}{2m}\frac{n\,g(M)}{M},
 \qquad
 A_E=n+\frac{P}{m^2 R}.
 \tag{6}
\]
In the first identity the within-group contribution includes both identical-label and distinct-label pairs, giving \(m\cdot(1/m)^2/2\). In the second every common gate has offered load factor 1, while the \(RP\) private servers each have factor \(1/(mR)\). This is why the enormous integer delays used to create the offsets do not force an appreciable first-order exponential queueing penalty: service time itself is not queueing time, and each delay chain is duplicated across many labels.

For a concrete finite reversal take \(m=6\), \(M=100\), and any integer \(R\ge1\) so large that \(P/(m^2R)<n/100\). Then \(A_D/n>(5/12)(5/2-7/200)=493/480>1+1/100>A_E/n\). The exact light-traffic coefficients imply the strict reversed inequality for every sufficiently small positive arrival rate for this fixed network. More generally, letting first \(R\) grow with \(m,M\) fixed, then \(M\to\infty\), and finally \(m\to\infty\), the achievable limits \(A_D/A_E\) approach \(5/4\). Together with (2), this proves the asserted sharp supremum.
