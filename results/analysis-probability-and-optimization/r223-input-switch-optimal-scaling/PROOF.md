# Optimal queue-size scaling for input-queued switches with arbitrary traffic

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r223.md)

Proposed proof. The review is internal, not peer review or formal verification.

**Question.** D. Shah, J. N. Tsitsiklis and Y. Zhong,
[Optimal scaling of average queue sizes in an input-queued switch: an open problem](https://doi.org/10.1007/s11134-011-9234-1),
*Queueing Systems* 68 (2011), 375–384, [§3, question 1, (2)](https://www.mit.edu/~jnt/Papers/J132-11-switch-open.pdf#page=5), ask for the infimum $\beta_0^*$ of the positive exponents $\beta$ for which a single constant $c$ gives
$$
 Q^*(n,\lambda)\le c\, n^\beta/(1-\rho(\lambda))
$$
simultaneously for all $n$ and all traffic matrices of load in $(0,1)$.

For an $n\times n$ input-queued switch, arrivals are independent Bernoulli
over port pairs and slots with arbitrary rate matrix $\lambda$. At each
slot a matching is chosen, one packet is served on each chosen nonempty
edge, and only then do arrivals occur. Write $\rho<1$ for the largest
row or column sum and $\epsilon=1-\rho$. The queue vector starts empty.
Let $Q^*(n,\lambda)$ be the infimum of stationary expected total queue
size over stable stationary Markov policies, as in the question.

**Theorem.** For an absolute constant $C_*$,

$$
Q^*(n,\lambda)\ \le\ C_*\frac{n\,\log^4(2n)}{1-\rho}
\tag{1}
$$

for every $n$ and every such matrix. One can take a deterministic
stationary Markov policy for each matrix. For uniform traffic
$\lambda_{ij}=\rho/n$ the fourth power can be replaced by the first.
In particular **$\beta_0^*=1$**. This is an infimum, not a claim
that a bound with no logarithmic loss holds at exponent one.
This is the optimal-policy question, not the stronger question about
MaxWeight itself. The result is not a complexity bound.

### Relation to multilevel batching

T. Ameen and W. Wang, [Approaching Optimal Scaling of Queue Size for
an Input-Queued Switch](https://arxiv.org/abs/2610.37521), [Theorem 1](https://arxiv.org/pdf/2610.37521#page=6)
and [Appendix B](https://arxiv.org/pdf/2610.37521#page=25), use multilevel batching, random initial levels, a
regular-factor test aided by fresh arrivals, and a final queue of
matchings. For uniform traffic they obtain, for every **fixed** $k$,
an upper bound of order
$n\log(n/\epsilon)\epsilon^{-2^k/(2^k-1)}$ as $n\to\infty$ and $\epsilon\to0$.
For uniform traffic the infimum exponent alone also follows by combining
their estimate with [Maguluri–Srikant, Theorem 2](https://arxiv.org/pdf/1503.05872#page=25)
in very heavy traffic; the [review](../../../review/reports/r223.md) details this comparison.
The main claim here concerns **arbitrary rate matrices**.
The uniform case gives the additional explicit single-logarithm bound.

We use their multilevel and fresh-reserve ideas. We use a different
service organization: irregular weighted port quotas on expanding
pieces, simultaneous releases into a common dyadic calendar, and
control uniform in an unbounded number of levels. The last point uses
the **earliest** failed level, not full-block loss at every failure.
None of the estimates below uses their fixed-$k$ theorem with a
varying $k$.

## 1. Two scheduling facts

We regard packets as individual edges of a bipartite multigraph on the
input and output ports. Packet identities are bookkeeping devices:
if packets on the same edge must be served in arrival order, use the
same edge schedules with that convention. The queue counts do not change.

* A nonnegative fractional edge vector can be rounded to an integral
  one, preserving each edge and each vertex degree up to floor or
  ceiling. One can preserve the edge expectations as well: impose
  the two integral bounds for each edge and each vertex sum. The
  resulting bounded flow polytope is integral by total unimodularity,
  so express the given point as a convex combination of integral points.
  In particular one can split a packet graph into $l$ parts, each
  having at every vertex at most the ceiling of its degree divided by
  $l$. Round the fraction $1/l$, remove, and repeat: if a degree is
  at most $l b$, removing at least its divided floor leaves at most
  $(l-1)b$. This works for parallel edges and the two-color split
  incurs discrepancy at most $1/2$ from half at each vertex.
* For balanced nonnegative integer quotas $s_v$ (equal total on the
  two sides), a graph $R$ on $I,O$ contains a subgraph with precisely
  these degrees if and only if, for every $X\subset I$, $Y\subset O$
  (allowing equality),
  $$
  e_R(X,O\setminus Y)\ge s(X)-s(Y).
  \tag{2}
  $$
  This is max-flow min-cut with source and sink arcs of the prescribed
  capacities and integral edge multiplicities in the middle. We use
  $s(X)=\sum_{v\in X}s_v$, and likewise for other port quantities.

**A shared calendar.** Fix a base frame of $m$ slots. A request is a
specified graph of available packets to serve within one aligned
dyadic interval of frames, revealed **by the start** of that interval.
All intervals used have a finite common maximum size. Alignment means
that a block of $2^j$ frames starts at a multiple of $2^j$ from frame zero. For each frame
and port, sum over all containing requests their degrees there divided
by their lengths in frames. If this sum is at most $m-1$, all requests
are feasible online.

Indeed, at the beginning of each dyadic interval combine the graph
inherited from the parent with all newly released requests at that
interval. Split this **combined** graph into two parts as evenly as
above and send one to each child. Proceed top down when starts
coincide. A parent decides only the allocation of its own available
packets, not its children's later releases. At a leaf the error from
all splits is at most $\frac12\sum_{j\ge0}2^{-j}=1$ at every port.
The leaf graph therefore has maximum degree at most $m$, and can be
served in its $m$ slots by bipartite edge coloring. This is why the
number of levels will not multiply the slot-rounding cost.

## 2. Peeling weighted expanders

Let $h=\lceil\log_2(2n)\rceil$ and $\phi=1/(64h)$. View the rates as
weights on a bipartite graph. While the remaining weight $W$ exceeds
one, extract one layer consisting of vertex-disjoint components, each
having minimum weighted degree at least

$$
\mu=W/(8n)
$$

and each satisfying, for every subset of its vertices,

$$
w(\partial S)\ge\phi\min(\operatorname{vol}(S),
                  \operatorname{vol}(S^c)).
\tag{3}
$$

Here volume sums the weighted degrees in the component. Each layer
retains at least half the currently remaining weight. To see this,
work recursively on the current graph: set aside vertices of degree
below $\mu$ with their incident edges, and whenever (3) fails in a
piece, set aside the crossing edges of a violating cut and split the
piece. Always prune low degrees before the next cut. Keep the final
nonempty pieces. Low-degree removals set aside at most $2n\mu=W/4$.
For each split charge $\phi$ times current degree to the vertices
on the smaller-volume side. Their containing volume at least halves
each time they are charged, starting below or at $2W$ and at least
$\mu$ at a charge. Thus there are at most
$1+\log_2(2W/\mu)\le5h$ charges per vertex. Total cut weight is at most
$10h\phi W<W/4$. The set-aside edges, not the retained ones, form the
input to the next layer. This proves the claim. In all we have at most
$h$ layers, and a tail of total weight at most one. Edges occur only
once. A physical port may occur in multiple layers.

## 3. Weighted service plans for a layer

The zero-traffic case is trivial. Take $0<\epsilon<1$ and fix

$$
C=2^{120},\qquad m=\lceil C h^3/\epsilon\rceil,\qquad
k=1+\lceil\log_4(1/\epsilon)\rceil\ge2 .
$$

For a layer with parameters $W,\mu$, use simultaneously on each of
its components the aligned block lengths in slots

$$
T_1=m 2^{\lceil\log_2(1/\mu)\rceil},\qquad
T_j=4^{j-1}T_1\quad(1\le j\le k),\qquad T=T_k .
$$

In particular
$m\le\mu T_1<2m$ and $m/\epsilon\le\mu T<8m/\epsilon$.
All are dyadic multiples of the common frame, regardless of layer.
Write $d_v$ for a port's weight in this layer. In a component every
$d_v\ge\mu$.

Define decreasing reserve fractions

$$
a_0=1,\qquad
a_j=\frac{\epsilon}{1024}\,2^{k-1-j}
       \sqrt{1+\frac{k-1-j}{h}}\quad (1\le j<k).
\tag{4}
$$

Put $p_0=1$, $p_j=a_j/2$ for $1\le j<k$, and $p_k=0$. Each arrival
independently receives a label $M$ with $\Pr(M>j)=p_j$.
For $1\le j<k$ write $\Delta_j=a_{j-1}-a_j$.
We have $a_{j-1}\ge2a_j$, including $j=1$ since
$a_1\le\sqrt{\epsilon}\sqrt{1+\log_4(1/\epsilon)}/1024\le1/1024$.
In particular $\Delta_j\ge a_j$ and
$\Pr(M=j)=p_{j-1}-p_j\ge a_j/2$.

For each nonterminal level $j$ and component, fix balanced integer
service quotas $s_{j,v}$ within one of $\Delta_j d_v T_j$, by rounding
the edge vector $\Delta_j T_j w$ from §1, where $w$ denotes the
component weights. All choices of subgraphs in what follows use fixed
tie rules using only the packets and labels in the original block,
with the same rules repeated across blocks. Slot numbering starts at
zero. An arrival in the last slot of a block is included in that block.

At the **end** of each level-$j$ arrival block, take all the packets
originally arriving in it that have not already been committed to a
lower level and have label at most $j$. If their graph contains a
subgraph with quotas $s_{j,v}$, commit just that subgraph for service
in the **next** level-$j$ block. Otherwise commit nothing at this
level in this component. Uncommitted packets pass up. The last level
will use a FIFO queue of batches as described below.

Commitment is irrevocable, and excludes those packets immediately from
higher-level tests even if they have not yet been physically served.
At a common ending time process tests in increasing level order. Thus
each test is determined by its own arrival block and the labels in
it. In particular it need not wait for service of its last child.
This differs from insisting that lower levels have physically finished
before allocating service to a higher level.

## 4. Why the quotas are feasible with high probability

Put $\eta=\phi/128$. For $1\le j<k$ the rounding and fluctuation
estimates we use are

$$
\begin{aligned}
\sum_{i\le j}T_j/T_i &\le 2T_j/T_1\le\eta a_j d_v T_j,\\
\eta^2 a_j^2\mu T_j&\ge 2^{70}(h+k-j).
\end{aligned}
\tag{5}
$$

The first follows from $\mu T_1\ge m$ and $a_j\ge\epsilon/1024$.
For the second, $a_j^2\mu T_j=\epsilon^2\mu T(1+(k-1-j)/h)/2^{22}$
and $\eta=2^{-13}/h$. These generous inequalities are uniform even
when $\epsilon$ is arbitrarily close to zero.

For a fixed level-$j$ block, let $N_{j,v}$ count all its original
arrivals at port $v$ with label at most $j$, of mean
$(1-p_j)d_vT_j$. Require
$|N_{j,v}-E N_{j,v}|\le\eta a_jd_vT_j$ at every port. Also require
the following event in each component. For $X\subseteq I$,
$Y\subseteq O$, let

$$
u=d(X),\quad v=d(Y),\quad
L=\min(u+v,2w_c-u-v)
$$

where $w_c$ is the total edge weight of the component. Whenever
$L>0$ and $w(I\setminus X,Y)\ge\phi L/3$, require at least
$a_jT_j\phi L/12$ edges from $I\setminus X$ to $Y$ with **exact**
label $j$ in this block. Call failure of either requirement a bad
block. Then

$$
\Pr(\text{bad level-}j\text{ block})\le e^{-120(h+k-j)} .
\tag{6}
$$

Indeed the degree failures total at most
$4n\exp(-\eta^2 a_j^2\mu T_j/3)$ by Bernoulli concentration.
Each required cut count is a sum of independent Bernoulli variables
of mean at least $a_jT_j\phi L/6$. If the smaller **cardinality** of
the two vertex sides of the cut is $r$, then $L\ge\mu r$.
The failure probability is at most $\exp(-a_jT_j\phi\mu r/48)$.
Over all components there are at most $4n(2n)^r$ possible cuts for
each $r\ge1$. Sum the geometric bound and use (5), noting
$a_j\phi\ge\eta^2a_j^2$.

Suppose this block is good and all its lower-level tests succeeded
within the component being tested.
For the eligible graph $R$, put $A_v=\deg_R(v)-s_{j,v}$. Then

$$
A_v=N_{j,v}-\sum_{i\le j}(T_j/T_i)s_{i,v}
     = (a_j/2)d_v T_j(1\pm4\eta),\qquad
s_{j,v}=\Delta_j d_vT_j(1\pm\eta).
\tag{7}
$$

Indeed earlier commitments all have labels at most $j$, and their
counts at each port are prescribed; apply (5) and
$\sum_{i\le j}\Delta_i=1-a_j$. The notation $1\pm x$ denotes a
relative error bounded by $x$.

If the quota criterion (2) fails, then $s_j(X)>s_j(Y)$ and

$$
A(Y)-A(X)>e_R(I\setminus X,Y)\ge0 .
$$

The latter follows by writing the difference of the two opposite
cut counts as $\deg_R(X)-\deg_R(Y)$. Both the quotas and the $A$'s
balance across the two vertex classes. Using (7) for $X,Y$ and for
their respective complements therefore gives $L>0$ and
$|u-v|\le4\eta L$. For example, on $X,Y$ the two strict inequalities
give $-\eta(u+v)<u-v<4\eta(u+v)$; the complement differences have
opposite signs. The two opposite cut weights sum to at least $\phi L$
by (3) and differ by $u-v$. Thus
$w(I\setminus X,Y)\ge\phi L/3$. Every exact-label-$j$ job is still
eligible. But by (7), again using the smaller volume side,

$$
A(Y)-A(X)\le4\eta a_j T_j L
     < a_j T_j\phi L/12\le e_R(I\setminus X,Y),
$$

a contradiction. This proves success under the stated events.


## 5. Earliest failure and the terminal queue

In a terminal arrival block of length $T$, let $J$ be the earliest
(smallest) level with any failed test in any of its subblocks and
components, taking $J=k$ on no failure. At that first failure the
lower levels were successful, so (6) and a union bound give

$$
\Pr(J=j)\le4^{k-j}e^{-120(h+k-j)},\qquad 1\le j<k.
\tag{8}
$$

There is no conditioning of the concentration estimates on earlier
scheduling success. On $J=j$ all commitments strictly below $j$ were
made, even though we may lose every subsequent test. This is the
essential accounting gain.

Let $D_v$ be the remaining degree at port $v$ after all tests and
$N_v$ its full original arrival count in the block. The preceding
observation and accumulated rounding give

$$
D_v\le N_v-(1-a_{J-1}) d_vT+2T/T_1.
$$

Put
$Z=\max_v |N_v-d_vT|/(\epsilon d_vT)$ and
$R=\max_v D_v/(\epsilon d_v T)$, using active ports only. Then

$$
R\le Z+a_{J-1}/\epsilon+2/(\epsilon\mu T_1),
\qquad E R^2<2^{-15}.
\tag{9}
$$

Here are details on the constants. For $y\ge1/1024$ Bernoulli
concentration bounds $\Pr(Z>y)$ by

$$
4n\exp\left(-\frac{\epsilon^2\mu T y^2}{3(1+\epsilon y)}\right)
\le 4n\exp(-C h^3 y/6144).
$$

Integration against $2y\,dy$ from $1/1024$ to infinity gives less
than $2^{-20}$, so $E Z^2<2^{-19}$. Also $a_{k-1}/\epsilon=1/1024$
and $a_{j-1}/\epsilon\le4^{k-j}$ for $j<k$, including $j=1$ because
$1/\epsilon\le4^{k-1}$. Thus the second moment of
$a_{J-1}/\epsilon$ is at most
$2^{-20}+\sum_{s\ge1}4^{3s}e^{-120(h+s)}<2^{-19}$.
Use $2/(\epsilon\mu T_1)\le2/C$ and the squared-sum inequality for
three terms to obtain (9).

At the terminal boundary split the residual graph into
$H=\lceil16R\rceil$ balanced parts by §1, none when it is empty.
Call these parts chunks. Balanced here means that each port degree
is split up to a ceiling, not that different ports have equal degree. Each has degree at most
$\epsilon d_v T/16+1\le\epsilon d_v T/8$ at each active port.
Put the chunks into one FIFO for this layer. At each terminal boundary
after insertion, commit up to two chunks from its front for service
within the next terminal block. A committed chunk is no longer in the
FIFO. These terminal service requests have total degree at most
$\epsilon d_v T/4$ per port per block.

The numbers $H$ produced by different terminal arrival blocks are iid:
they use only that block's arrivals and labels, not the physical
assignment among slots or the previous FIFO length. By (9),
$E H<3/2$ and $E H^2<3$. Thus the number left uncommitted after a
boundary follows the recursion $B'=(B+H-2)^+$ and has bounded
expectation uniformly from the empty start, with an absolute bound.

For reference, the scalar queue calculation used here and below is
as follows. For iid bounded integer increments $X$ of mean $-s<0$,
the stationary Lindley workload is the supremum of backward partial
sums including zero. It has exponential tail by summing the exponential
Markov bound with a small positive parameter for which the increment
mgf is below one. It dominates the queue from zero under common input.
In stationarity, with $V'=(V+X)^+$ and $U=(-V-X)^+$, independence and
the first and second moment balances give

$$
E U=s,\qquad 2s E V=E X^2-E U^2\le E X^2-s .
\tag{10}
$$

All increments here are bounded for each fixed input problem, though
not uniformly across problems. Applying (10) with $X=H-2$ proves the
assertion.

## 6. Queue sizes inside the layer

In any level-$j$ arrival block, $1\le j<k$, let $R_j$ count all its
packets not committed through level $j$, including those with higher
initial labels. Then

$$
E R_j\le 3a_j W T_j.
\tag{11}
$$

To see this use the same earliest-failure argument within this block.
If its first failed level is $i\le j$ we can deduct all quotas below
$i$; if none fails, deduct through $j$. For any active port the
remaining degree is bounded by the original full arrival count minus
$(1-b)d_vT_j$ plus $2T_j/T_1$, where $b=a_{i-1}$ in the first case
and $b=a_j$ otherwise. Failure probabilities satisfy (8) as upper
bounds with $i$ in place of $j$, since the block has no more constituent
blocks than a terminal block. Hence

$$
E b\le a_j+\epsilon\sum_{s\ge1}4^{2s}e^{-120(h+s)}
\le a_j+\epsilon/1024\le 2a_j.
$$

Use the unconditional mean of the full arrival count, apply (5) to
the rounding error and sum over inputs. This is why no independence
between a failure and the packet count is required.

At any slot the number of unserved level-1 jobs is bounded by all
arrivals in the current and preceding level-1 blocks, of expected
count at most $2WT_1$. Here levels refer to the current scheduling
stage, not just the original label. More explicitly, count packets
that have not reached their first test or were committed by that test
and not yet physically served. For stage $2\le j\le k$, packets that
have passed test $j-1$ uncommitted but have not yet reached test $j$,
or were committed by test $j<k$ and not yet served, must belong to
residuals $R_{j-1}$ from the current or preceding level-$j$ block.
For $j=k$ count only those not yet put into the terminal FIFO in this
step. The bound by all such child residuals, including any not yet
realized, gives expected count at most $6 a_{j-1} W T_j$ by (11).
These upper bounds use the service deadlines proved below.

All older terminal jobs are in the FIFO or the at most two chunks
committed for the current terminal block. Each chunk has at most
$\epsilon WT/8$ packets, by summing the input degrees. Thus their
expected contribution is $O(\epsilon WT)$. Finally

$$
T_1\le\epsilon T,\qquad
\sum_{j=2}^k a_{j-1} T_j
=\frac{\epsilon T}{1024}\sum_{s=0}^{k-2}2^{-s}
         \sqrt{1+s/h}=O(\epsilon T).
$$

The whole layer costs $O(\epsilon WT)=O(nm)$ uniformly in time,
since $W/\mu=8n$. The constants here do not depend on $k$.

## 7. The light tail and physical implementation

For the unlayered edges of total rate at most one, use the common
$m$-slot frames. Give each such edge of rate $\lambda_e$ a service
offer with mean $m\lambda_e+s$, where $s=m\epsilon/(8n)$. Round
this fractional matrix independently each frame by §1, retaining
expectations. Each edge offer $S_e$ is bounded, has variance at most
its mean, and each port receives at most
$m(d^{\rm tail}_v+\epsilon/8)+1$ offers, where
$d^{\rm tail}_v$ is its tail arrival rate. At the end of the arrival
frame, after seeing its arrivals but independently of them, sample the
offers, and commit up to the offered number on each edge from the
available tail packets for service in the **next** frame.

The uncommitted workload of one tail edge has increments, before
reflection, $X=A_e-S_e$, with $A_e$ its frame arrivals of mean
$m\lambda_e$. Thus $E X=-s$ and $E X^2\le2m\lambda_e+s+s^2$.
By (10) the waiting population on the edge has expected value at most
$m\lambda_e/s+s/2$. The subtraction of $s$ in (10) avoids a unit
cost on every light edge. Summing yields
$O(n/\epsilon+n m\epsilon)$. Include also arrivals of the current
frame and commitments in service from the preceding boundary: these
add in expectation at most $m$ and $m+n^2 s$, respectively. The tail
therefore contributes $O(nm)$.

We verify that **all** the service promises used in §6 and this section
are physically compatible. For a fixed frame and port, in a layer
where that port is active, the sum over all containing nonterminal
requests of the degree divided by the block length in frames is bounded by

$$
m d_v\sum_{j<k}\Delta_j+\sum_{j<k}m/T_j
\le m d_v+\tfrac43\mu.
$$

For the terminal requests add at most $m\epsilon d_v/4$. Sum over
layers, using $\sum_{\rm active}\mu\le\sum_{\rm active}d_v\le\rho$.
Add the tail bound. The total degree per frame in the sense of §1 is
at most

$$
m(\rho+\epsilon/4+\epsilon/8)+\tfrac43+1\ \le\ m-1.
$$

The shared calendar now realizes the promises by actual matchings.
All packets in a request have arrived, and are committed only once.
Coarse requests have been split into inherited parts before a finer
interval's new requests are known; no choices are revised using future
information. This closes the deadline argument. From empty, summing
the expected bounds for at most $h$ layers and the tail yields a
causal, possibly history-dependent rule with

$$
\sup_{t\ge0} E\|Q(t)\|_1\le C' n h^4/\epsilon
\tag{12}
$$

for an absolute $C'$.

## 8. Stationary Markov policies and the exponent

The source restricts to stationary Markov policies on the queue vector.
We give the reduction since auxiliary calendars are not themselves
policies of that form. Fix the finite system and let $V_\alpha(q)$
be the infimum, over all causal policies, of expected discounted total
cost with one-slot cost
$|q|=\|q\|_1$ and discount $0<\alpha<1$. These values are finite by
the deterministic linear growth bound. They obey the Bellman equation
with minimum over matchings, by conditioning on the first step; finite
action sets and finitely many possible next states suffice. Iterating
with a minimizing selector attains the discounted infimum: the expected
discounted continuation value vanishes at a distant horizon for fixed
$\alpha$, by $|Q(t)|\le |q|+n^2t$ and its discounted sum. The values are
increasing in the initial queues by coupling with the same schedules
and arrivals (one can simulate the larger initial state).

Put $g_\alpha=(1-\alpha)V_\alpha(0)$,
$H_\alpha(q)=V_\alpha(q)-V_\alpha(0)\ge0$. By (12), $g_\alpha$ is
bounded by the right side there. For each fixed state $q$ the
$H_\alpha(q)$ are uniformly bounded by the expected cost of hitting
empty under a helper policy, then using an optimal continuation.

For clarity that hitting cost is finite. Under MaxWeight, the quadratic
drift is at most $C_n-2(\epsilon/n)|q|$, by comparing the weight with
the doubly substochastic matrix $\lambda+(\epsilon/n)\mathbf1$,
a convex combination of matchings by §1; unused service has zero weight. Outside a finite set the drift is
thus at most $-c|q|$ for some $c>0$. Stopping at that set and summing
the drift bounds the expected area until hitting it. From the finite
set, a fixed finite arrival-free run has uniformly positive probability
and suffices to drain, since at least one packet is served whenever
nonempty. A failed trial ends in a bounded set by bounded arrivals,
so the expected cost of returning to try again is uniformly finite.
Geometric trials prove the claim.

Take a diagonal subsequence as $\alpha\uparrow1$ to get finite $H(q)$
and $g$ with $H(0)=0$, $H\ge0$, and

$$
g+H(q)=|q|+\min_M E H(q').
$$

Choose a deterministic minimizing action at each state. When nonempty
one can ensure service of at least one packet, since any action serving
none is weakly dominated by serving one, by monotonicity of $H$.
Now the drift of $H$ is $g-|q|$, at most $-|q|/2$ off a finite set.
The same stopping and no-arrival trial argument gives finite expected
return time and cost to empty, and accessibility of empty from every
state. Thus the class reached from empty is positive recurrent and has
a unique stationary law. It is aperiodic because the empty state has
a positive self-loop. This is the relevant class even when some
arrival rates vanish. Sum the drift to the first positive return
to empty, first stopped at a deterministic bound, and use $H\ge0$:
the expected cycle cost is at most $g$ times mean cycle length.
The stationary expected total size is at most $g$, proving (1).

In uniform traffic with weight $n\rho>1$ take the whole graph as one
component and $\phi=1/64$. Indeed a side containing $x$ inputs and
$y$ outputs, $x+y\le n$, has cut weight
$\rho(x+y-2xy/n)\ge\rho(x+y)/2$. Use $m=\lceil C h/\epsilon\rceil$;
(5) holds unchanged since $\eta=2^{-13}$ is now constant, and the
terminal concentration in (9) holds with $Ch$ replacing $Ch^3$.
Thus there is just one $O(nm)$ contribution. For $n\rho\le1$ the
tail argument alone works with the same $m$. This proves the
uniform-traffic refinement.

Finally even fixed uniform load $1/2$ gives at least $n/2$ expected
jobs in stationarity, from the last slot's arrivals alone. Thus no
exponent below one in the source's (2) is possible. Conversely
$\log^4(2n)=O_\delta(n^\delta)$ for every $\delta>0$ with **no**
dependence on the slack. This proves $\beta_0^*=1$ in the literal
infimum sense of that question.
