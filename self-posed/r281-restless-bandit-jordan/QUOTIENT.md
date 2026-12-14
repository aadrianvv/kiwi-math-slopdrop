# A quotient and lattice test for heterogeneous weakly coupled MDPs

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../review/reports/r281.md)

Proposed proof. The review is internal, not peer review or formal verification.

Companion to [Sharp spectral rates](PROOF.md). This is an
average-reward result for the gap between the best hard-budget policy
and the occupation LP, per arm. It does not impose uniqueness of the LP
optimum, a prescribed number of mixed states, a two-action menu or
a single resource. The substantive probabilistic restriction here is
**strict positivity** within each fixed class. We give a classification
for this class including exact integer constraints. The critical upper
bound uses the steering and restart estimates of the companion proof.

Hong, Xie, Chen and Wang posed the exponential-rate problem in
[2024](https://arxiv.org/pdf/2405.17882v1); the conclusion of their
[revised manuscript](https://arxiv.org/pdf/2405.17882v3) also identifies
heterogeneous arms as a direction for extension. Our heterogeneous
extension is for fixed, finitely many classes with fixed proportions,
not a growing list of arbitrary arm types. Compare Hong, Zhang, Xie,
Chen and Wang on an
[$1/N$ upper bound for weakly coupled MDPs](https://arxiv.org/pdf/2609.38132)
under local stability and LP hypotheses, allowing transition kernels
outside our strict-positivity setting. For a square-root upper bound with a much broader form of heterogeneity,
see [Zhang, Hong and Wang](https://arxiv.org/pdf/2502.06072).
The multi-group results of
[Fu, Moran and Niño-Mora](https://arxiv.org/pdf/2604.15683) concern a
finite horizon. For asymptotic optimality with multiple actions and constraints, see also [Goldsztajn–Avrachenkov](https://doi.org/10.1017/jpr.2026.10079); our claim concerns the sharp rate and signed integer obstruction in the model below. Nothing below asserts that a Whittle or fixed priority
policy achieves the optimal rate.

## 1. Model and test

There are finitely many classes $c$, with $\pi_c N$ arms in each,
where $\pi_c>0$ are fixed rational proportions summing to one.
Use disjoint finite state sets $I_c$ and write $i$ for a state with
its class understood. At each discrete time choose an action for each
arm from the fixed finite menu in its state. Conditional on the states
and actions, the next states are independent, with fixed transition
probabilities **strictly positive to every state of the same class**,
zero to other classes. The expected reward is additive, with fixed
values at each state-action pair. Define
$$
 \mathcal X=\{X\ge0:\ \sum_{i\in I_c} X_i=\pi_c\text{ for every }c\},
 \quad E=\{x:\ \sum_{i\in I_c} x_i=0\text{ for every }c\}.
$$
$X$ is the vector of state counts divided by $N$. The per-step vector
$y$ consists of state-action counts divided by $N$ and the slacks in
any fixed, finite list of rational linear inequalities, also normalized.
Rational linear equalities are allowed. In addition to the state-supply
equations $\sum_a y_i^a=X_i$, impose these hard constraints at every
step. Write the result as
$$
 y\ge0,\qquad M y=b(X)=b_0+L X .
$$
Clear denominators so $M,L$ are integral, adding a single slack with
coefficient one to each cleared inequality. Thus the hard actions
correspond precisely to such $y$ with $Ny$ integral, at sizes for
which $\pi_c N$ and $N b_0$ are integral.

Consider any unbounded sequence of these sizes on which every empirical
$X\in\mathcal X$ admits at least one feasible hard action. This feasibility
requirement matters: strict positivity makes every empirical population
possible after one step. By taking convex combinations of the vertices
of $\mathcal X$ (each empirical), every real $X\in\mathcal X$ admits
a real feasible action. The real action sets are uniformly bounded by
the supply equations and the definition of slack.

Let $D$ have the transition columns on the action entries and zero
columns on slacks. Thus $Dy$ is the conditional mean next population.
Write $r$ for the per-arm reward coefficients, zero on slacks. The LP
is
$$
 R_{\rm rel}=\max\{r^\top y:\ X\in\mathcal X,\ y\ge0,\ My=b(X),\ Dy=X\}.
$$
It is feasible, for example by a time-average limit under any feasible
policy at an admissible size. Choose an optimal pair $(\mu,y^*)$ of
maximal support: $S=\{j:y_j^*>0\}$ is the union of supports of all
optimizers. This can be obtained by averaging optimal solutions exposing
each possible positive entry. Write $F=S^c$; this includes any slacks
forced to zero at every optimum. Positivity gives $\mu_i>0$ for every
state. Subscripts on matrices denote column restrictions.

Let $\Delta_N$ be $R_{\rm rel}$ minus the supremum over nonanticipating
policies of the liminf expected time-average reward per arm, from
arbitrary initial states. The following test has constants uniform in
the initial state and the admissible sizes.

**Theorem.**

1. **Real support obstruction.** If
   $L(E)\not\subseteq\operatorname{im}_{\mathbb R} M_S$, then
   $\Delta_N=\Theta(N^{-1/2})$.
2. Otherwise choose any real linear $R:E\to\mathbb R^S$ with
   $M_S R=L|_E$. Set
   $$
    A=D_S R,\qquad \mathcal C=D_S(\ker M_S),\qquad
    \mathcal H=\sum_{j\ge0} A^j\mathcal C,\qquad
    \widehat A:E/\mathcal H\to E/\mathcal H
   $$
   with $\widehat A$ induced by $A$. These maps into $E$ use the
   state-supply equations; $\mathcal H$ and $\widehat A$ are independent
   of the lift $R$ because changing $R$ changes $A$ by a map into
   $\mathcal C$. The sum stabilizes in finite dimension. Use spectral
   radius zero for the zero-dimensional quotient.
   * If $\rho(\widehat A)>1$, then
     $\Delta_N=\Theta(N^{-1/2})$.
   * If $\rho(\widehat A)=1$, write $d$ for the largest Jordan block
     length on the unit circle, including $+1$. Then
     $$
        \Delta_N=\Theta\!\left(N^{-d/(2d-1)}\right).
     $$
   * If $\rho(\widehat A)<1$, test the lattice condition
     $$
        N b(X)\in M_S\mathbb Z^S
        \qquad\text{for every empirical } X\in\mathcal X. \tag{L}
     $$
     On sizes failing (L), $\Delta_N=\Theta(1/N)$. On sizes satisfying
     (L), $\Delta_N=O(e^{-cN})$ for some $c>0$.

At any admissible size, $\Delta_N=0$ exactly if for every empirical
$X$ the membership in (L) holds with **nonnegative** integer
coefficients. When not zero, $\Delta_N\ge e^{-C N}$ for a fixed $C$
enlarged as necessary. Thus in the exponential case the gap is either
zero or $e^{-\Theta(N)}$.

For (L) it suffices to test one reference population at that size and
the fixed differences $L(e_i-e_j)$ for $i,j$ in the same class. Here
$e_i$ are state unit vectors. Indeed same-class one-arm moves generate
all population differences and every such move is possible somewhere.
This is a signed integer lattice test, not an integer nonnegativity test.
The distinction is essential.

## 2. Charges, positivity and rounding

Write $a(y)=\sum_{j\in F} y_j$. On the balanced LP polytope every
point with $a=0$ is optimal: the line segment to $(\mu,y^*)$ can be
continued a little beyond that pair without losing feasibility, since
all supported entries and all state masses there are positive.
Conversely every optimal point has $a=0$ by construction. Comparing
the finitely many vertices and taking convex combinations gives
$$
 c\,a(y)\le R_{\rm rel}-r^\top y\le C\,a(y).
 \tag{1}
$$
As in §2 of the companion proof, limits of expected time-average
occupations satisfy balance, and for lower bounds we may use stationary
state-action count chains obtained from any subsequential Cesàro limit.
Thus we can work with expected charges, even though (1) is asserted
only for balanced occupations.

Let $\eta_{t+1}=X_{t+1}-Dy_t$. Every real projection has conditional
sub-Gaussian tails at scale $N^{-1/2}$ by boundedness and independence.
For each real or complex nonzero linear form $z$ on $E$,
$$
 E(|z\eta_{t+1}|^2\mid X_t,y_t,\text{past})\ \ge\ c_z/N .
 \tag{2}
$$
Indeed in some class the coefficients of any extension of $z$ are
not constant; every arm in that class has a uniformly positive
conditional variance in that projection by strict positivity and
finiteness of the menus, and the class contains $\pi_c N$ arms.
Equivalently the covariance on $E$ is bounded below by $c I/N$ in
fixed orthonormal coordinates. Also, every feasible $Dy$ lies in the
relative interior of $\mathcal X$, with all coordinates bounded
uniformly below by a positive constant.

**Integer proximity.** There is a constant $C_M$ such that whenever
$My=b(X)$, $y\ge0$ and $X$ is empirical, some feasible hard action
$y'$ satisfies $\|y'-y\|\le C_M/N$. To see this choose any feasible
nonnegative integral vector $w$ with $Mw=Nb(X)$. The vector $w-Ny$
lies in $\ker M$ in some closed orthant. In each orthant this rational
polyhedral cone is generated by a fixed finite list of integer vectors:
slice by $\ell^1$ norm one, which is linear there, and clear
denominators of the vertices of the resulting rational polytope
(omit the empty slice). Expand $w-Ny$ as a nonnegative combination of
the generators. Subtract from $w$ the combination with each coefficient
rounded down. The result is integral, has the right image under $M$,
and lies coordinatewise between $w$ and $Ny$ since all summands have
compatible signs. Its difference from $Ny$ is bounded by the sum of
generator norms. There are finitely many orthants. This proves the
claim without a total-unimodularity assumption.

There is also a support-only version near $y^*$. If (L) holds and a
real plan supported on $S$ has all its $S$ entries bounded below by a
fixed positive constant, round it with error $O(1/N)$ using only $S$,
for large $N$. Start with a signed integral solution supplied by (L).
The difference from the plan scaled by $N$ is in $\ker M_S$; round
its coefficients in a fixed real basis of integral kernel vectors and
subtract as above. The remaining bounded error preserves positivity
for large $N$.

## 3. Global recovery and the two support obstructions

At $X$ write $X=(1-b)\mu+b V$ with
$b=1-\min_i X_i/\mu_i$ and $V\in\mathcal X$ (arbitrary at $b=0$).
Choose any real feasible action $y(V)$ there. The real plan
$(1-b)y^*+b y(V)$ is feasible at $X$ and has charge $O(b)$.
Its next mean is $(1-b)\mu+b Dy(V)$, whose new $b$ is at most
$\theta b$ for a fixed $\theta<1$ by the uniform strict positivity
just proved. Round by integer proximity. Since $b$ is Lipschitz and
comparable to $\|X-\mu\|$, this gives
$$
 E(b_{t+1}\mid X_t)\le\theta b_t+C/\sqrt N,\qquad
 a(y_t)\le C(b_t+1/N).
$$
Iteration proves the universal $O(N^{-1/2})$ upper bound. It also
gives exactly the recovery properties in §4.1 of the companion proof:
bounded expected time and charge to a fixed small neighborhood, and
$O(\log N)$ expected time and charge to $\|X-\mu\|\le c_0 H^{1-d}$
for $H\asymp N^{1/(2d-1)}$, $d\ge1$, $c_0>0$ fixed. For the latter,
after $O(\log N)$ steps the expected $b$ is $O(1/\sqrt N)$ and
$H^{d-1}/\sqrt N\to0$; conditional Markov inequality and geometric
repetition suffice.

In case 1 take a real row $w$ annihilating $M_S$ with $wL$ nonzero
on $E$. Any instantaneous feasible action obeys
$$
 wL(X-\mu)=w M_F y_F,\qquad |wL(X-\mu)|\le C a(y).
$$
Given the previous state and action, the expected absolute value of
the centered projection $wL\eta$ is at least $c/\sqrt N$ by (2),
the fourth moment bound and Hölder interpolation. Subtracting any
conditional mean costs a factor at most two in expected absolute
value, so $E|wL(X_t-\mu)|\ge c'/\sqrt N$ for every $t\ge1$. This
proves the first lower bound.

If (L) fails, either the residue of $N b(X)$ modulo $M_S\mathbb Z^S$
is the same nonzero residue at every population, or there exist two
states $i,j$ in one class with $L(e_i-e_j)\notin M_S\mathbb Z^S$.
In the second case, condition on the previous state and actions and
all next states except one specified arm in that class. Its transitions
to $i$ and $j$ both have uniformly positive probability; the two
possible residues differ, so the probability of a nonzero residue is
bounded below by a fixed positive constant. At any such population
$a(y)\ge1/N$ for every hard action. This gives the $1/N$ lower bound
on sizes failing (L).

Finally, if a population lacks a nonnegative supported integer
allocation, its conditional probability at each next step is at least
$\delta^N$, where $\delta>0$ is a common lower bound on individual
within-class transition probabilities: prescribe one labelled
realization. That population forces charge at least $1/N$. This proves
the general positive-gap lower bound by (1). If all populations have
supported hard actions, choosing them gives zero limiting gap by (1).

## 4. Quotient dynamics and lower bounds

Now suppose the real lift exists. Write $x=X-\mu$ and define
$$
 \mathcal W=\{u:M_F u\in\operatorname{im}_{\mathbb R}M_S\},
 \quad\mathcal K=\mathcal W\cap\mathbb R_+^F .
$$
Choose a linear map $J$ on $\mathcal W$ with $M_S Ju=-M_Fu$ and let
$V$ now denote a matrix of basis columns for $\ker M_S$.
Every instantaneous feasible plan has the representation
$$
  y_F=u\in\mathcal K,\qquad y_S=y_S^*+R x+ Ju+Vv. \tag{3}
$$
Conversely any such choice is feasible in real variables if its
supported entries are nonnegative, automatic for sufficiently small
$x,u,v$. The vector $v$ has no sign restriction. Put
$B=D_F+D_S J$ on $\mathcal W$ and $C=D_S V$. Then
$$
 x_{t+1}=A x_t+B u_t+C v_t+\eta_{t+1}. \tag{4}
$$
All terms lie in $E$ by the supply equations. Write a hat for
projection to $E/\mathcal H$ or the induced map, as appropriate.
Thus
$$
 \widehat x_{t+1}=\widehat A\widehat x_t+
       \widehat B u_t+\widehat\eta_{t+1}.
$$
The free signed input disappears, while $\|u_t\|_1=a(y_t)$.
Every nonzero quotient form lifts to a nonzero form on $E$, so (2)
still applies.

For clarity, in a stationary count process put $a=E a(y_t)$. For a
left quotient eigenform $z$ with $|\lambda|>1$, Jensen and stationarity
give $(|\lambda|-1)E|z\widehat x_t|\le C a$. The dynamics and triangle
inequality give $E|z\widehat\eta_{t+1}|\le C'a$, whereas (2) and the
fourth moment bound imply that this expectation is at least $c/\sqrt N$.
This proves the unstable lower bound.

For a unit eigenvalue with a longest chain choose a generalized
left form $\ell$ of length $d$. Then $\|\ell\widehat A^j\|$ has
order $(1+j)^{d-1}$ by the binomial expansion along the chain. The
$H$-step sum of projected innovations
$$
 Z=\sum_{i=0}^{H-1}\ell\widehat A^{H-1-i}\widehat\eta_{t+i+1}
$$
has second moment at least $c H^{2d-1}/N$ by (2) and martingale
orthogonality, and fourth moment at most $C H^{4d-2}/N^2$ by the
iterated conditional sub-Gaussian inequality in real and imaginary
parts. Hence $E|Z|\ge c' H^{d-1/2}/\sqrt N$. Center the iterated
state equation at the conditional expectation given the start of
the interval; the initial term cancels, the terminal state is bounded
and the expected absolute control contribution is $O(H^d a)$. Thus
$$
 c' H^{d-1/2}/\sqrt N\le C_0+C_1 H^d a.
$$
A sufficiently large fixed multiple of $N^{1/(2d-1)}$ for $H$ proves
the critical lower bound, including for the eigenvalue $+1$.

## 5. Free feedback and the stable upper bound

There is a fixed real linear feedback $v=Kx$ making $T=A+CK$ strictly
stable on $\mathcal H$ while inducing $\widehat A$ on the quotient.
Here is one proof. Restricted to $\mathcal H$, the deterministic
system $f'=Af+Cv$ can be driven to zero at a fixed finite horizon
$n$ because $\sum_{j=0}^{n-1} A^j\operatorname{im}C=\mathcal H$
for large enough $n$. Minimize
$\sum_{t=0}^{n-1}(\|f_t\|^2+\|v_t\|^2)$ subject to this terminal
constraint and $f_0=f$. The unique minimizer is linear in $f$:
substitute a linear particular solution of the terminal constraint
plus a basis for its homogeneous solutions and minimize the resulting
strictly convex quadratic in the free coefficients. The minimum
$U(f)$ is a positive definite quadratic. Apply its first input as
feedback; shifting the remaining plan and appending zero shows
$U(f')\le U(f)-\|f\|^2$. This proves strict stability on $\mathcal H$.
Extend the feedback linearly to $E$ arbitrarily. If $\mathcal H=0$
use $K=0$.

With $\rho(\widehat A)<1$ the whole $T$ is strictly stable. In a
small ball for a contracting norm, use (3) with $u=0$, $v=Kx$,
so the supported entries of the plan are bounded below. Round by
support-only proximity on sizes satisfying (L), and by unrestricted
integer proximity on the other sizes. The actual charge is respectively
zero or $O(1/N)$, the mean step $Tx+O(1/N)$. Exit requires a noise
increment above a fixed threshold, conditionally exponentially rare.
After exit recover into the ball by §3 at bounded conditional expected
cost. Summing over possible exit times and taking time averages gives
the asserted two upper bounds. Initial recovery contributes zero to
the limiting average.

## 6. Critical cone and upper bound

Suppose $\rho(\widehat A)=1$. Split $T$ into its center $T_c$
(unit-modulus spectrum) and strictly stable part $T_s$. Projection
onto the quotient identifies the center of $T$ with the center of
$\widehat A$: the kernel $\mathcal H$ is strictly stable so projection
is injective there, and the dimensions agree by block triangularity.
In particular the longest center chain still has length $d$. Every
left unit eigenform $z$ for $T$ annihilates $\mathcal H$, and hence
$C$, so $zA=zT$.

We prove that for a fixed finite $K_0$ the cone generated by
$$
      T_c^t B_c u,\qquad u\in\mathcal K,\quad 0\le t<K_0,
      \tag{5}
$$
equals the whole real center, with $B_c$ the center projection of $B$.
Two obstructions are impossible.

* A nonzero complex left form $zT=\lambda z$, $|\lambda|=1$, cannot
  annihilate $B\mathcal K$. Otherwise for every real population $X$
  and every real feasible plan $y$ at $X$, (3) gives
  $z(Dy-\mu)=\lambda z(X-\mu)$. Take $X$ maximizing $|z(X-\mu)|$.
  This maximum is positive and cannot be attained in the relative
  interior: if an interior point attained it, extend the ray from
  $\mu$ a little farther. But $Dy$ is in that interior, a contradiction.
* No nonzero real $z$ with $zT=z$ can be nonnegative on
  $B\mathcal K$. Otherwise $z(Dy-\mu)\ge z(X-\mu)$ for all such
  $X,y$. Take a population maximizing the real linear functional and
  use the same strict-interior contradiction.

If some nonzero real row on the center were nonnegative on (5) for
all $t\ge0$, expand its iterates on the right by $T_c^t$ in Jordan
coordinates. Dividing by the largest occurring power $t^q$ gives
$$
     \sum_{|\lambda|=1}\lambda^t z_\lambda+o(1)
$$
with at least one nonzero leading row, each nonzero $z_\lambda$ a
left eigenform extended by zero on the stable space. This follows
also by comparing successive iterates in the binomial expansion
on each generalized eigenspace. Conjugate frequencies are paired.
For every $u\in\mathcal K$, evaluation at $Bu$ gives a bounded real
trigonometric sum with negative part $o(1)$. Its Cesàro mean equals
$z_1 Bu$ (take zero for missing frequency $1$), hence is nonnegative.
The second obstruction forces $z_1=0$. Now that the mean vanishes,
boundedness and the negative-part estimate force zero mean square.
By the geometric sums at distinct frequencies this implies
$z_\lambda Bu=0$ for every $\lambda$ and every $u\in\mathcal K$,
contradicting the first obstruction. Compactness of the unit sphere
of test rows gives finitely many vectors from (5) sufficient to
exclude every nonzero separating row; their polyhedral cone is
the whole center. This proves the assertion. In particular it
handles a unit eigenvalue $+1$, which can occur for nonunique LP
optima.

Enlarge $K_0$ so $\|T_s^{K_0}\|\le1/4$. Given any small desired center
input $w$ over this fixed block, represent the signed basis vectors
by (5), combine the representations and reverse the time indices.
This gives planned inputs $u_t\in\mathcal K$ with
$\sum\|u_t\|_1\le C\|w\|$ and net center contribution $w$.
At each step use (3) with that input and the feedback $v_t=Kx_t$
based on the actual population. Round by unrestricted integer
proximity. The actual recurrence on local steps is
$$
       x_{t+1}=T x_t+B u_t+e_t+\eta_{t+1},
       \qquad \|e_t\|\le C/N,
$$
and charge is at most $\|u_t\|_1+C/N$. Since the block length is
fixed, sufficiently small initial state, input and within-block
noise guarantee all local plans remain feasible. On a larger
innovation switch to arbitrary feasible actions if needed and
restart. The conditional probability of this exceptional event
per block is $O(e^{-cN})$ by the noise bound. As in §4.3 of
[the companion proof](PROOF.md), define the fixed linear
combination of within-block innovations even on exceptional blocks,
using the actual actions; thus the innovation estimates are not
conditioned on success.

This yields exactly the local block equations (3) of that proof:
center evolution by $T_c^{K_0}$ with the arbitrary signed input
$w$, stable evolution by $T_s^{K_0}$ with input bounded by
$C\|w\|$, rounding errors $O(1/N)$, and conditionally centered
sub-Gaussian noise of scale $N^{-1/2}$. The charge bound has only
the extra $C/N$ per step. The neighborhood can be chosen as small
as needed, with stable-ball invariance by the contraction and
smallness of inputs and innovations. Recovery into
$\|x\|\le c_0 H^{1-d}$ for $H\asymp N^{1/(2d-1)}$ was proved in §3.
Therefore the entire steering schedule and epoch accounting in
§§5.1–5.4 of [the companion proof](PROOF.md) apply. They depend
only on the block equations, these recovery bounds and the longest
center chain length (unchanged on taking the positive integer
power). They give average charge
$O(N^{-d/(2d-1)})+O(1/N)=O(N^{-d/(2d-1)})$. This completes the test.

## 7. Two boundary examples

**A genuine lattice loss.** There are two states and three actions
of costs $0,1,2$. Require total cost exactly $N$. All transitions
are fresh fair coins. Pay one for cost $0$ or $2$ in the first
state, and for cost $1$ in the second, zero otherwise. The LP pays
one with both states at mass $1/2$, using the first-state actions
in equal proportions. The optimal support lifts every real
population perturbation and $A=0$. Yet when the first state has
odd count it is necessary and sufficient to use one forbidden
action: assign one first-state arm cost $1$ and split the rest
there evenly. Even counts allow full reward. After the first
transition parity is fair, so $\Delta_N=1/(2N)$ exactly.

**A nonunique optimum with eigenvalue $+1$.** Use three states
$+,0,-$, actions active and passive, and activate exactly half the
arms. Let
$$
  P(v)=\big((0.8+v)/2,\ 0.2,\ (0.8-v)/2\big)^\top.
$$
Reward one for activation at $+$, passivity at $-$, and either action
at state $0$. Use $P(v)$ with $v=0.7,-0.7,-0.3,0.3$ respectively,
listing the active action at $0$ first. Both forbidden actions pay
zero and use $P(0)$. All transitions are strictly positive. At
$\mu=(0.4,0.2,0.4)^\top$ use only reward-one actions, splitting
state $0$ equally; this balances and maximizes the LP. The supported
hard-budget lift is unique at each nearby population. For
$z=(1,0,-1)$ the supported next mean has middle mass $0.2$ and
the same $z$ projection as the current population, since the
changes in this projection are $-0.3$ per active and $+0.3$ per
passive arm. Thus all sufficiently small perturbations of the
form $(t,0,-t)^\top$ are also fixed points of the supported mean
map, giving a continuum of LP optima. The quotient is $E$ itself,
with eigenvalues $1,0$. The theorem gives $\Theta(1/N)$ for even
$N$ despite the nonuniqueness.
