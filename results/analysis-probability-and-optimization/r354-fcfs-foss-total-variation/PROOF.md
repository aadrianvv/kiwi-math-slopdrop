# A stable two-server queue at total variation distance one from stationarity at every finite step

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

## 1. The conjecture and the counterexample

Foss asks in [*Open Stability Problems*, §2](https://web.abo.fi/fak/mnf/mate/tammerfors08/Foss_Open_problems.pdf#page=2) and conjectures in [*Some open problems related to stability*, §1.1 (2009)](https://arxiv.org/pdf/0909.0462#page=2) that for a stable FCFS multiserver queue with stationary ergodic input, the workload vector from the empty state converges in total variation to its stationary limit. The question concerns the ordered Kiefer–Wolfowitz vector just before arrivals, not a workload sampled at a random continuous time.

**Theorem.** The conjecture is false. There is a two-server queue with interarrival times identically one and a bounded, strictly positive, stationary, uniformly geometrically ergodic Markov sequence of service requirements. Its mean service requirement is less than $53/41<2$. The stationary workload law $\pi$ is unique and the workload vector converges weakly to it from every finite initial vector. Nevertheless, from the empty state,
$$
\sup_A|\mathbb P(W_n\in A)-\pi(A)|=1
$$
at **every finite arrival**, including the initial one. Even the single customer's waiting time (the smaller workload) stays at total variation distance at least $2/41$ from its stationary law.

The input sequences of service and interarrival times are independent since interarrivals are constant; services are not independent across customers. Mixing or regeneration of the driving sequence alone does not give a common accessible regeneration set for the workload. No iid-service convergence assertion is contradicted.

### The basic mechanism

In a simpler version put three arrivals at offsets $0,1,2$ in each period of length $10$, with services $B,5,10$, where the $B$'s are independent uniform on $(3,4)$. A uniformly chosen initial phase among the three gives a stationary ergodic sequence at arrival indices. From ordered work $(0,w)$ at a boundary, $0\le w\le4$, the two server completion times after the first two assignments, measured from the boundary, are
$$
\max(w,B),\qquad \max(1,\min(w,B))+5.
$$
The first is earlier and exceeds 2; the other is at most 9. Thus the length-10 job goes to the first, giving the new boundary vector $(0,\max(w,B))$. A running maximum approaches 4 but never reaches it from below. The load is $18.5/10<2$ and an empty start at any phase has boundary residual at most 2 at the next boundary. This already obstructs convergence to the limiting atom $(0,4)$, of mass $1/3$: after the initial incomplete period the other two arrival phases do not produce that state. We now remove periodicity, make the stationary regime unique and separate the full laws at every step.

## 2. The driving chain

Let $L$ be uniform on $\{20,21\}$ and $B$ uniform on $(7/2,9/2)$, independently. Define $\delta_r=r/199$ for $1\le r\le18$. Use independent blocks of service requirements
$$
B,\quad 1,\quad L,\quad \delta_{L-3},\ \delta_{L-4},\ \ldots,\ \delta_1.
\tag{1}
$$
There are exactly $L$ customers in the block, one at each integer offset $0,\ldots,L-1$. Write $D_L=\sum_{r=1}^{L-3}\delta_r\le171/199<1$.

Use the stationary version in customer index: the block containing the origin is sampled with probability proportional to length and the origin is uniform within it. Equivalently, the services themselves are a Markov chain. A value in $(7/2,9/2)$ goes to $1$, then choose $20$ or $21$ equally, then descend the indicated list of $\delta$'s, and from $\delta_1$ take a fresh $B$. Collapsing the interval to one state gives a finite irreducible chain with return lengths 20 and 21, hence aperiodic. The original transition depends only on the collapsed state; the uniform geometric convergence of the finite chain therefore gives uniform geometric convergence of the services as well, by applying one further transition. The stationary input is ergodic, indeed exponentially mixing. Each of the first three offsets has stationary probability $1/\mathbb E L=2/41$. The mean service input per unit time is
$$
\frac{\mathbb E[B+1+L+D_L]}{\mathbb E L}<\frac{4+1+20.5+1}{20.5}=\frac{53}{41}.
$$

## 3. Dynamics at the beginning of a block

For a job of size $s$ and ordered vector $(x,y)$, $0\le x\le y$, the next vector is the increasing rearrangement of $((x+s-1)^+,(y-1)^+)$. Equivalently, assign to the server whose projected completion is earlier, starting when that server and the customer are both available. The map is monotone and nonexpansive in both the sup and the $\ell^1$ norm: coordinate translations and positive parts have this property and increasing rearrangement is nonexpansive. Changing one service by $h$ therefore changes the final $\ell^1$ vector by at most $|h|$.

Begin with $(x,y)$ at offset 0. After the first two assignments the two completion times are
$$
a=\max(y,x+B),\qquad b=\max(1,\min(y,x+B))+1.
$$
The long job starts at $c=\max(2,\min(a,b))$. Suppressing all later services in this block would give boundary residuals
$$
c,\qquad d=(\max(a,b)-L)^+
$$
in some order. We have
$$
c\le x+11/2,\qquad \max(a,b)\le\max(y,x+11/2).
\tag{2}
$$
Restoring the small jobs increases the sum of residuals by at most $D_L<1$. If $d>0$, the resulting sum is at most $x+y+12-L\le x+y-8$. If $d=0$ and $y\ge8$, the sum is at most $x+13/2\le x+y-3/2$. Consequently some boundary has $y<8$.

When $\max(a,b)<27/2$, the server not given the long job takes all small jobs and finishes before $L$. In fact, if assigned all these jobs its final completion time is at most
$$
\max(\max(a,b),L-1)+D_L<L,
$$
whereas the long job finishes at $L+c>L$. The same bound on intermediate assignments verifies that these are precisely the choices the queue makes. The next vector is then $(0,c)$. By (2) this applies when $y<8$ and gives $c<27/2$. It also applies whenever $x=0$ and $y<27/2$, in which case $c\le11/2$.

Thus after a finite transient the boundary vector is $(0,w)$, $w<27/2$, and the scalar map forever after is
$$
w\longmapsto F_B(w)=
\begin{cases}
\min(B,1+\max(1,w)),&w\le B,\\
\min(w,B+1),&w\ge B.
\end{cases}
\tag{3}
$$
Below $7/2$ the iterates enter $[7/2,9/2]$ in at most three steps. On $[7/2,9/2]$ the map is $\max(w,B)$; above $9/2$ it is $\min(w,B+1)$. Independent future blocks have $\limsup B=9/2$ and $\liminf B=7/2$ almost surely. Therefore the residual tends to $w_*=9/2$ from every finite start, and $w_*$ is fixed for every block.

## 4. Stationarity and singularity

Putting $(0,w_*)$ at every boundary and applying the recursion within blocks gives a stationary workload sequence $W_n^*$, a shift-equivariant function of the stationary inputs. The block boundaries are visible from the service values. From any finite starting workload the common-input distance to $W_n^*$ tends to zero almost surely by (3) and nonexpansiveness between boundaries. This argument is pathwise on a full-probability set of inputs and needs no independence of the initial state. It proves weak convergence. For any other jointly stationary workload regime on the same input, that distance is stationary and tends to zero, so it vanishes almost surely. Thus $\pi=\mathcal L(W_n^*)$ is unique, in particular the minimal stationary law.

Put $H=\mathbb Z+1/2$. At every stationary arrival at least one workload belongs to $H$. Indeed, before the first three jobs the vectors are respectively
$$
(0,9/2),\qquad (B-1,7/2),\qquad (5/2,B-1).
$$
Before any subsequent job at offset $j\ge3$ the long job contributes residual $L+9/2-j\in H$.

From the empty state, neither coordinate belongs to $H$ at any fixed finite arrival, almost surely. To see this, condition on the block lengths and phase, not on the independent continuous $B$'s. Up to that arrival, each candidate coordinate lies in a finite list of expressions
$$
q+\sum_{i\in I} B_i,\qquad q\in \tfrac1{199}\mathbb Z,
$$
where $I$ is a subset of the blocks seen so far. The recursion just adds a service, subtracts one, optionally replaces by zero, and sorts. This proves the list assertion by induction without conditioning on routing decisions. For $I=\varnothing$ the odd denominator precludes membership in $H$. Every expression with $I\ne\varnothing$ has an atomless law. The finite union still has probability zero.

The set where either coordinate is in $H$ thus witnesses total variation one for every finite arrival. For the smaller coordinate alone, the atom $5/2$ at offset 2 has stationary probability at least $2/41$ and zero probability from empty. This completes the proof.
