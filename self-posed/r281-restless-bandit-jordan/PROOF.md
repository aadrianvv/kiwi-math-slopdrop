# Sharp spectral rates for the LP relaxation of average-reward restless bandits

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../review/reports/r281.md)

Proposed proof. The review is internal, not peer review or formal verification.

This concerns the gap from the relaxation to the **best
hard-budget policy**, per arm. It is not a claim that the Whittle index
rule itself realizes the rates, nor a characterization of its global
attractor property.

## 1. Statement

Consider $N$ identical arms on a fixed finite state space. At each
discrete time exactly $\alpha N$ arms must be active, with $0<\alpha<1$
fixed rational; take $N$ through the integers for which $\alpha N$ is an
integer. Transitions are conditionally independent given states and
actions. Denote by $P_i^a$ the column of next-state probabilities from
state $i$ under action $a=0,1$, and by $r_i^a$ its one-step expected
reward. The initial joint state is arbitrary. Write $R_N^*$ for the
supremum over nonanticipating policies of the liminf expected time-average
reward per arm. Let $R_{\rm rel}$ be the optimum of the occupation LP
$$
 \max\ \sum_{i,a} y_i^a r_i^a,\qquad
 y\ge0,\quad \sum_{i,a}y_i^a=1,\quad \sum_i y_i^1=\alpha,\quad
 \sum_a y_j^a=\sum_{i,a}y_i^a(P_i^a)_j\quad(\text{all }j).
$$

Use the following hypotheses throughout:

1. The LP has a unique solution $y^*$ maximizing reward, with
   $\mu_i=y_i^{*0}+y_i^{*1}>0$ for every state.
2. There is exactly one mixed state $h$ at which both actions have positive
   optimal mass. Write $p_i=y_i^{*1}/\mu_i$, so $p_i\in\{0,1\}$ for $i\ne h$.
3. The optimal single-arm transition matrix $P_*$ with columns
   $(1-p_i)P_i^0+p_iP_i^1$ is an aperiodic unichain. With full support
   of $\mu$ this means it is irreducible and aperiodic.

Use column-vector coordinates, set $D_i=P_i^1-P_i^0$, and define on
$E=\{x:\mathbf 1^\top x=0\}$
$$
 A=P_*-D_h p^\top,\qquad
 Q=\sum_{i,a}y_i^{*a}
    \big[\operatorname{diag}(P_i^a)-P_i^a(P_i^a)^\top\big].
$$
The matrix $A$ is the hard-budget local linearization. For a complex
linear form $z$ on $E$, write $q(z)=z Q\bar z^\top$ using any extension
to the full space; this is independent of the extension. Call $z$ noisy
when $q(z)>0$.

**Theorem.** Let $\Delta_N=R_{\rm rel}-R_N^*$. All bounds are uniform
in the initial state, with constants allowed to depend on the fixed model.

* If $\rho(A)<1$, then $\Delta_N=O(e^{-cN})$ for some $c>0$ (the
  known stable case).
* If $\rho(A)>1$, then $\Delta_N=O(N^{-1/2})$, with matching
  $\Omega(N^{-1/2})$ whenever some left eigenform $zA=\lambda z$ with
  $|\lambda|>1$ is noisy. Unit-circle spectrum may also be present.
* If $\rho(A)=1$, let $d$ be the largest complex Jordan block length
  on the unit circle. Then
  $$
     \Delta_N=O\left(N^{-d/(2d-1)}\right).
  $$
  The matching lower bound holds if for some $|\lambda|=1$ and row
  $\ell$ with $\ell(A-\lambda I)^d=0$, the eigenform
  $z=\ell(A-\lambda I)^{d-1}$ is noisy.

In particular **strictly positive kernels** give the matching lower bounds
in both nonstable cases. Under positivity and hypotheses 1–3, exponential
approach to the LP is equivalent to local stability. The critical case
includes $1/N$ for semisimple neutral modes and $N^{-2/3}$ for a block
of length two. Section 6 realizes **every** $d\ge1$ by strictly positive
rational models with $\alpha=1/2$, and gives a noiseless boundary example
where a matching lower bound would be false.

### Relation to the literature

Hong, Xie, Chen and Wang,
[May 2024 preprint](https://arxiv.org/pdf/2405.17882v1), §§3–4,
and [revised version](https://arxiv.org/pdf/2405.17882v3),
Assumptions 1–3, equation (7), Definition 2 and Theorems 1–2, establish
exponential LP approximation under local stability and a square-root
obstruction for their regular unstable class. Their latter class excludes
unit-circle eigenvalues and assumes a uniform projected-noise condition.
The matrix here is their local map in transposed coordinates on the
zero-sum space. Their Appendix EC.5.2,
[Property 1 on PDF p. 56](https://arxiv.org/pdf/2405.17882v3#page=56),
already permits a weaker, local lower bound on noise in the unstable
seminorm. In the absence of unit modes the noisy expanding eigenform
used here suffices for that variant: by Lemma 15, (94)–(96), the
kernel of the unstable seminorm consists of directions decaying under
iteration, so the modulus of an expanding eigenform is bounded by a
constant times that seminorm. Near the optimum the locally feasible
LP-priority allocation varies continuously in the population under
our exact integer budget; the projected variance then stays positive,
and the second/fourth moment argument of §3 applies conditionally.
We therefore do **not** claim the hyperbolic unstable obstruction as
new. We allow expanding modes to coexist with unit modes and, more
importantly, obtain different sharp rates at the critical spectrum.
The general square-root upper bound is also known; we include a short construction
under the stated full-support assumptions. Compare the distinct locally
stable weakly coupled MDP result of Hong, Zhang, Xie, Chen and Wang
[arXiv:2609.38132](https://arxiv.org/pdf/2609.38132).
The broader [ORdős 036](https://ordos-problems.github.io/problems/weber-weiss-whittle-index-asymptotic-optimality.html)
also asks about the rate of specific priority policies. Our upper bounds
allow feedback and restarts; only the obstructions apply to every policy.

The [quotient and lattice companion](QUOTIENT.md) treats finitely many
fixed classes with positive within-class transitions, rational hard
constraints and potentially nonunique LP optima.

## 2. Occupations, inputs and noise

Write $X_t$ for the empirical state fractions and $Y_t$ for the empirical
state-action fractions, and put $x_t=X_t-\mu$. For $i\ne h$ put
$u_{t,i}=Y_{t,i}^{1-p_i}$, the fraction taking the action outside the
optimal support. Set $a_t=\sum_{i\ne h}u_{t,i}$.
The exact dynamics are
$$
 x_{t+1}=A x_t+B u_t+\eta_{t+1},\qquad
 B_i=(1-2p_i)(D_i-D_h)\quad(i\ne h).
 \tag{1}
$$
Indeed the active mass at $h$ is determined by the exact budget after
all pure-state actions. The centered noise $\eta$ is a martingale
difference conditional on the state-action history through $Y_t$.
Its conditional covariance is $Q(Y_t)/N$, where $Q(y)$ denotes the
linear expression defining $Q$ with $y$ in place of $y^*$. Each fixed
real projection has conditional sub-Gaussian tails at scale $N^{-1/2}$
by independence and boundedness, uniformly over all decisions.

There is only one feasible LP occupation with $a(y)=\sum_{i\ne h} y_i^{1-p_i}=0$.
Indeed any other could be continued a little past $y^*$ along their line
since $y^*$ is strictly positive on the allowed entries. This contradicts
optimality or uniqueness. In particular $1$ is not an eigenvalue of $A$
on $E$: a nonzero fixed vector would give a second feasible occupation
by a small perturbation of $\mu$ along that vector, using the pure actions
and solving the budget at $h$. By checking the finitely many LP vertices
and taking convex combinations, there are fixed positive constants with
$$
 c\,a(y)\le R_{\rm rel}-r\cdot y\le C\,a(y),
 \qquad
 \|y-y^*\|\le C\,a(y)
 \tag{2}
$$
for every feasible LP occupation.

For upper bounds it is enough to control the limsup of expected time
averages of $a_t$, since any subsequential limit of the expected average
occupation is feasible by telescoping the state equations. For lower
bounds we may work with stationary state-action counts. Indeed at fixed
$N$ the finite empirical controlled chain has a transition kernel determined
by the counts. Every subsequential limit of its expected Cesàro
state-action frequencies satisfies flow balance. Choosing actions by
these conditional frequencies constructs a stationary chain with the
same average charges and rewards, whether or not the original policy
was stationary. The stationary process used below need not be reachable
from the prescribed initial state. This only strengthens the lower bound.

## 3. Lower bounds

Work in such a stationary process, writing $a=E a_t$. The mean occupation
$\bar y=E Y_t$ is feasible. For any specified noisy form $z$,
$z Q(\bar y)\bar z^\top$ is bounded below by a positive constant once
$a$ is sufficiently small by (2). If $a$ is not small the desired lower
bounds already hold. This uses closeness of the **mean** occupation,
not pointwise concentration of the chain.

For $zA=\lambda z$, $|\lambda|>1$, conditional Jensen and stationarity
give
$$
 (|\lambda|-1)E|z x_t|\le C a.
$$
By the triangle inequality in (1), $E|z\eta_{t+1}|\le C' a$.
But the second moment of this projected noise is at least $c/N$,
and its fourth moment at most $C/N^2$. Hölder interpolation therefore
gives $a\gtrsim N^{-1/2}$.

For the unit-circle obstruction use the form $\ell$ in the theorem.
Its iterates satisfy $\|\ell A^j\|\le C(j+1)^{d-1}$; indeed
$$
 \ell A^j=\sum_{b=0}^{d-1}{j\choose b}\lambda^{j-b}
             \ell(A-\lambda I)^b .
$$
For all sufficiently large $j$ and sufficiently small $a$, the
$Q(\bar y)$-variance of this row is at least $c j^{2d-2}$ by the noisy
leading term. For a horizon $H$ put
$$
 Z=\sum_{i=0}^{H-1}\ell A^{H-1-i}\eta_{t+i+1}.
$$
Martingale orthogonality and the mean covariance give
$E|Z|^2\gtrsim H^{2d-1}/N$ for large $H$. The conditional sub-Gaussian
bounds iterated along the sum give $E|Z|^4\lesssim H^{4d-2}/N^2$
(apply to real and imaginary parts). Thus
$E|Z|\gtrsim H^{d-1/2}/\sqrt N$.
Iterate (1) and subtract its conditional expectation given the past
through $X_t$. This cancels the possibly large $\ell A^H x_t$ term.
The final centered state is bounded and the control terms cost at most
$C H^d a$ in expectation, so
$$
 c H^{d-1/2}/\sqrt N \le C_0+C_1 H^d a.
$$
Taking $H$ to be a sufficiently large constant times $N^{1/(2d-1)}$
rounded up proves the critical lower bound by (2).


## 4. Getting close and steering locally

### 4.1 A recovery policy

Here and below all unindexed constants are fixed, independent of $N$.
All norms on a given fixed finite-dimensional space are equivalent.

At state fraction $X$ write
$$
 X=(1-b)\mu+b v,\qquad b=1-\min_i X_i/\mu_i,
$$
using any probability vector $v$ if $b=0$. The number $b$ is Lipschitz
and comparable to $\|X-\mu\|$. Use a fixed block of $K$ steps. In a
deterministic plan keep the first component at $(1-b)y^*$ in occupation
variables, and let the other component evolve with state-independent
activation probability $\alpha$. Thus it evolves by the matrix
$P_\alpha$ with columns $(1-\alpha)P_i^0+\alpha P_i^1$.
The plan has exactly the prescribed total activation at every step.
This matrix contains the graph of $P_*$, so $K$ may be chosen with
$P_\alpha^K$ strictly positive. Hence the planned terminal $b$ is
at most $\theta b$ for some $\theta<1$.

Implement at each step by clipping planned active fractions to current
state supplies, redistributing any lost mass to states with spare
capacity, then rounding to multiples of $1/N$ while preserving the exact
total. The last step is possible by rounding down then adding units to
sufficiently many nonintegral entries, as both the total and upper limits
are integral in units of $1/N$. The occupation error from the plan is
at most a constant times the current state error plus $O(1/N)$.
Since $K$ is fixed, induction bounds all errors in the block by
$C(1/N+\max\|\eta\|)$ over its noise increments. Thus the expected
terminal $b$ conditional on the start is at most
$\theta b+C/\sqrt N$, and expected total charge in the block is
$O(b+1/\sqrt N)$. Repeating gives the square-root upper bound.

We also use this policy for restarts. From any state, after a fixed
number of blocks the expected $b$ is arbitrarily small for large $N$.
After $O(\log N)$ blocks it is $O(1/\sqrt N)$. By checking the desired
neighborhood and repeating these trials if needed, entry into a fixed
small ball has bounded expected cost and time. More generally, in the
critical case we can reach $\|x\|\le c_0 H^{1-d}$ in $O(\log N)$
expected time and charge, for any fixed $c_0>0$ and
$H\asymp N^{1/(2d-1)}$, since $H^{d-1}/\sqrt N\to0$.
These assertions follow by conditional Markov inequality and geometric
summation, without any independence of trials.

### 4.2 The stable case

Near zero the choice $u=0$ in (1) is feasible exactly, without rounding,
because both mixed actions have slack. If $\rho(A)<1$, take a norm
in which $A$ contracts strictly. A sufficiently small fixed ball stays
in this neighborhood unless a single noise increment exceeds a fixed
threshold, an event of conditional probability $O(e^{-cN})$.
Run with $u=0$ there, and after exit recover into the ball as in §4.1.
The expected recovery cost is bounded at each exit, giving the exponential
upper bound by summing over possible exit times.

### 4.3 The center is steerable with nonnegative inputs

Now suppose $\rho(A)=1$. Decompose $E=E_c\oplus E_s$ into the real
invariant spaces of unit and strictly smaller moduli. Write $A_c,A_s$
for these restrictions and $B_c$ for the projection of $B$ to $E_c$.
We claim that for a fixed integer $K_0$ the cone generated by all
columns of $A_c^t B_c$ for $0\le t<K_0$ equals $E_c$.

First, no nonzero complex left eigenform $z$ for a unit eigenvalue can
annihilate $B$. Extend $z$ to the full space, with entries $z_i$.
Annihilation gives $zD_i=zD_h$ for all $i$. The eigenrelation and
the formula for $A$ then give
$$
 zP_i^a=\lambda z_i+c_a \qquad(\text{all }i,\ a=0,1)
$$
for constants $c_a$, since a linear form vanishing on $E$ is constant
on the coordinate vectors. For the convex hull $K_z$ of the points
$z_i$ in $\mathbb C$, both affine images
$\lambda K_z+c_a$ lie in $K_z$. As $|\lambda|=1$, each image has
the same dimension and relative area, or the same relative length
when the hull is a segment. Its affine hull therefore coincides with
the original one, and containment forces equality. The point case
was excluded because $z$ is nonzero on $E$. Boundedness gives
$c_0=c_1$, making $z$ a unit-modulus eigenform of $P_*$ on $E$,
contrary to hypothesis 3.

Consequently the real linear span of all the indicated iterates is
$E_c$: otherwise its complex annihilator would contain a left
eigenform by invariance. If a nonzero real functional were nonnegative
on all iterates, some column would give a nonzero nonnegative sequence
of the form $\sum_\lambda p_\lambda(t)\lambda^t$ with polynomial
coefficients and $|\lambda|=1$, $\lambda\ne1$. Divide by the largest
power of $t$ present. The resulting leading trigonometric sum is real,
bounded, has Cesàro mean zero and strictly positive Cesàro mean square
by summing geometric series over distinct frequencies. Yet its negative
part is $o(1)$, so boundedness and zero mean force mean square zero.
This contradiction, compactness of the unit sphere of functionals,
and separation for finite polyhedral cones prove the claim.

Enlarge $K_0$ if needed so $\|A_s^{K_0}\|\le1/4$. At the block scale
we can thus prescribe any sufficiently small real center input $v$.
Indeed represent each signed basis vector as a nonnegative combination
of the columns above, and combine these fixed representations, reversing
time in the block. The planned pure-state deviations are nonnegative
and their sum is at most $C\|v\|$. Round each down to multiples of
$1/N$ and use the mixed state for the exact remaining budget.
When the block starts sufficiently close to $\mu$ and $v$ is sufficiently
small, all these decisions are feasible provided the within-block noise
increments stay below a fixed small constant. This follows from (1) over
the fixed block, strict positivity of $\mu$ and the two mixed actions.
If this test fails one may finish the block with arbitrary feasible
actions and restart. Such a failure has conditional probability
$O(e^{-cN})$.

Thus, with $x^c,x^s$ the block-boundary components, the local block
equations on ordinary blocks are
$$
 \begin{split}
 (x^c)'&=T x^c+v+e^c+\xi^c,\qquad T=A_c^{K_0},\\
 (x^s)'&=A_s^{K_0}x^s+v^s+e^s+\xi^s,\qquad \|v^s\|\le C\|v\|.
 \end{split} \tag{3}
$$
Here $\|e\|\le C/N$ from rounding, and $\xi$ is the fixed linear
combination of the within-block innovations from (1), hence a martingale
difference with conditional sub-Gaussian tails at scale $N^{-1/2}$.
For these estimates always define the innovation sum **before**
discarding any bad event, using the actual decisions even if a fallback
was needed. The charge on an ordinary block is at most $C\|v\|$.
By choosing a small fixed stable ball, then sufficiently small bounds
on the inputs and single-block noise, the stable component stays inside
that ball by (3). The center bounds below can be made arbitrarily small,
so all neighborhood requirements can be met simultaneously.


## 5. Critical upper bound without logarithmic loss

### 5.1 Steering plans

Use real or conjugate-compatible complex Jordan coordinates for $T$
on the center. Each chain has matrix $\lambda(I+S)$ with $|\lambda|=1$
and $(Sz)_i=z_{i+1}$, indexing a chain of length $m$ from $0$ through
$m-1$, with $z_m=0$. The maximum length is still $d$: taking the
$K_0$th power has nonzero derivative at every unit eigenvalue, so the
factor after one power of the nilpotent shift is invertible.
For an integer horizon $H\ge3d$ define
$$
 |z|_H=\max_{\rm chains}\sum_{i=0}^{m-1} H^{d-m+i}|z_i|.
$$
There is a deterministic plan of $H$ blocks steering $z$ exactly to
zero, with inputs bounded by $C H^{-d}|z|_H$ at every block.
Its intermediate states $z(t)$ satisfy for all $1\le H'\le H$
$$
 |z(t)|_{H'}\le (1+C H'/H)|z|_H,\qquad 0\le t\le H .
 \tag{4}
$$

Indeed fix a smooth cutoff $\chi$ on $[0,\infty)$ equal to one on
$[0,1/3]$, zero on $[2/3,\infty)$ and between zero and one. For one chain
put
$$
 P(t)=\sum_{i=0}^{m-1}\binom{t}{i}z_i,\qquad
 W(t)=\chi(t/H)P(t).
$$
Use $\lambda^t\nabla^i W(t)$ as the desired $i$th coordinate at
integer $t$, with $\nabla W(t)=W(t+1)-W(t)$. This gives the exact
initial and final states. The only input needed on this chain is
$\lambda^{t+1}\nabla^m W(t)$ in its last coordinate. By differentiating
the cutoff polynomial and expressing differences as integrals of
derivatives,
$|\nabla^i W(t)|\le C H^{m-d-i}|z|_H$ for $i\le m$.
For $i=0$ at integer times the better constant 1 holds, since
$\binom{t}{i}\le H^i$ for $t\le H$. This gives (4): all terms except
the first gain at least a factor $H'/H$. Conjugate chains use conjugate
plans. These are real inputs in the original coordinates.

### 5.2 Noise over one plan

For an attempt at such a plan, let $e(t)$ denote the accumulated
center deviation from its planned trajectory through $t$ blocks. Up to
any restart or abort, (3) gives a sum of propagated innovations and
rounding errors. In estimates on the whole attempted horizon one may
set the block increments to zero after termination, propagating already
accumulated errors by $T$. Include the last innovation of an interrupted
block as in §4.3; no conditioning on that innovation is used. Then,
conditional on the history at the start of the plan,
$$
 E\max_{0\le t\le H}|e(t)|_H^2
 \le C\left(\frac{H^{2d-1}}{N}+\frac{H^{2d}}{N^2}\right).
 \tag{5}
$$
To verify this, rotate each chain at time $t$ by $\lambda^{-t}$.
For each coordinate the maximal absolute partial sum of the rotated
innovations has second moment $O(H/N)$ by the martingale maximal
inequality, and rounding contributes at most $CH/N$ to that maximum.
The triangular recursion in coordinate $i$ adds at most $H$ times
the maximum in coordinate $i+1$. Iterating and multiplying by
$H^{d-m+i}$ gives a bound by $C H^{d-1}$ times the largest of the
partial-sum maxima. This proves (5). We only use $H\le N$.

### 5.3 The schedule

All comparisons below are for sufficiently large $N$. Take a fixed
integer $K\ge2$, write
$$
 D_j=K^j(j!)^2,\qquad H_0=\lfloor c_* N^{1/(2d-1)}\rfloor,\qquad
 H_j=\lfloor H_0/D_j\rfloor .
$$
Here $c_*\le1$ is a sufficiently small fixed constant chosen last.
Use levels $0\le j\le J$, stopping at the last one with $H_J\ge3d$.
For adjacent levels
$$
 K(j+1)^2\le H_j/H_{j+1}\le 2K(j+1)^2.
$$
In particular $J=O(\log N)$. At the start of an attempt at level $j$
require $|x^c|_{H_j}\le r_j$ and the fixed small stable ball of §4.3.
Take $r_0>0$ small and set
$$
 \epsilon_j=\epsilon/(j+1)^{2d+2},\qquad
 r_{j+1}=(1+C_1/[K(j+1)^2])r_j+C_2\epsilon_j .
$$
Choose $C_1,C_2$ sufficiently large for (4) and the one-block overshoot
estimate below. The product of these multiplicative factors is bounded
and the additive terms are summable. Thus by making $r_0$ and then
$\epsilon$ small we can keep every radius below any desired fixed local
threshold. Also require
$(2Kj^2)^{d-1}\epsilon_j\le r_0$ for $j\ge1$, and
$\epsilon_0\le r_0$.

Run the level-$j$ plan starting from the actual center state. Handle
the outcomes as follows, always testing exceptional events first.

* **Exceptional block.** Restart via §4.1 at level zero if any
  within-block innovation exceeds a suitably small fixed threshold
  (including any local feasibility failure), or if
  $|\xi^c|_{H_j}>\epsilon_j$. The conditional probability per attempted
  block is smaller than every inverse power of $N$, uniformly in
  the levels. Indeed the largest weight is $H_j^{d-1}$ and
  $N\epsilon_j^2/H_j^{2d-2}$ grows at least as a positive constant
  times $N^{1/(2d-1)}$ divided by a fixed power of $\log N$.
  The rounding error in this norm is $O(H_j^{d-1}/N)=o(\epsilon_j)$
  uniformly.
* **Ordinary abort.** Stop at the first block boundary with
  $|e(t)|_{H_j}>\epsilon_j$, including the final boundary if necessary.
  The error then is at most $C_2\epsilon_j$, since $T$ has uniformly
  bounded operator norm in $|\cdot|_{H_j}$ and the last increment was
  tested. If $j<J$, start at level $j+1$; (4) with $H'=H_{j+1}$
  and monotonicity of the weighted norm give its required radius.
  At $j=J$ make a restart instead.
* **Success.** If the plan finishes without either event, the final
  center norm at scale $H_j$ is at most $\epsilon_j$. Start next at
  $j-1$ if $j>0$, or again at zero if $j=0$. The required radius
  follows by changing the norm scale, at cost at most
  $(2Kj^2)^{d-1}$ for $j>0$.

The intermediate planned states stay uniformly small by (4) at
$H'=H_j$, as do their errors up to abort. Together with the stable
ball this justifies each use of the local implementation. In a restart
use the small-ball target of §4.1 with $H=H_0$ and $c_0$ small enough
to ensure the level-zero bounds, including the stable ball.

By (5) the conditional probability of ordinary abort at level $j$ is at
most
$$
 p_j=C_3 c_*^{2d-1} D_j^{-(2d-1)}(j+1)^{4d+4},
$$
where the fixed constants include the factor $\epsilon^{-2}$.
Choose $c_*$ so small that
$2p_j\le [2K(j+1)^2]^{-(d+2)}$ for every $j\ge0$; this is possible
by factorial growth. Thus each attempt succeeds with conditional
probability at least $1/2$, including the exceptional-event allowance.

### 5.4 Accounting

Begin after initial recovery. An epoch starts with a level-zero attempt
and ends on the next return to level zero, including any necessary
restart. For fixed $N$ the expected number of attempts in it is finite
by the positive conditional probability of success at successive levels.
If $\nu_j$ denotes the conditional expected visits to level $j$ per
epoch, $\nu_0=1$ and
$\nu_{j+1}/2\le p_j\nu_j$: each successful crossing back must be
preceded by a crossing up in level number. Hence
$\nu_j\le D_j^{-(d+2)}$. The total expected ordinary charge per epoch is
at most
$$
 C\sum_{j=0}^J \nu_j H_j^{1-d}
 \le C' H_0^{1-d}\sum_{j\ge0}D_j^{-3}.
$$
This uses the steering cost and $H_j\ge H_0/(2D_j)$.
The probability of restart by bottom-level abort is at most
$\nu_J p_J\le D_{J+1}^{-(d+2)}=O(H_0^{-(d+2)})$.
Exceptional-block probability per epoch is smaller than every inverse
power since there are $O(H_0)$ attempted blocks in expectation. Thus
allowing bounded extra charge on the exceptional block and
$O(\log N)$ expected charge per restart preserves the order
$O(H_0^{1-d})$.

Given its start, each epoch has probability at least $1/2$ of using
at least $H_0$ blocks on its first attempt. Thus by time $t$ the expected
number of started epochs is at most $2(t/H_0+1)$, by counting
successful first attempts (at most one may straddle the endpoint).
This argument and the conditional epoch cost bounds require no
independence of epochs. Including initial recovery, then taking the
long-run average, gives $O(H_0^{-d})$ charge per step. Equation (2)
finishes the upper bound.


## 6. Realizing the spectrum

### 6.1 Positive rational examples for every critical exponent

Fix $d\ge1$ and $L=3^d$. Choose a rational $r<1$ sufficiently near one
that $r^{L-1}>1/2$. Form
$$
 H(z)=\prod_{b=0}^{d-1}
 \left(1+\frac12(z/r)^{3^b}-\frac12(z/r)^{2\cdot3^b}\right)
 =1+\sum_{i=1}^{L-1}c_i z^i .
$$
Base-three digits give a single term for each coefficient. Hence
$|c_i|\le r^{-(L-1)}/2<1$ for $i\ge1$.

Start with an undamped model. There is a hub $h$ and there are states
$(i,a,b)$ of age $1\le i\le L-1$, path label $a=0,1$, and action
label $b=0,1$. At the hub the action chooses the path label, entering
age one. Away from the hub advance one age retaining the path label,
and return to the hub from the last age, irrespective of action.
Whenever entering age $i$ on path $a$, draw the new label $b$ afresh
with
$$
 \Pr(b=1\mid i,a)=(1+(2a-1)c_i)/2 .
$$
Now **replace every transition** by its mixture with a uniform reset:
weight $r$ on that transition and $1-r$ on the uniform law on all states.
Pay one at the hub under either action, and elsewhere pay one only
for taking the action $b$, zero otherwise.

Mix equally at the hub and take the prescribed pure action elsewhere.
The stationary distribution has full support. Complementing both
labels is a symmetry, so the activation fraction is $\alpha=1/2$.
This LP occupation achieves reward one. We next compute the hard-budget
linearization about it and show that there is no eigenvalue one,
which also proves uniqueness: any other optimal occupation would use
only reward-one actions, and its difference in state fractions would be
fixed by $A$; the hub action masses would then also agree by the budget.

Let $A_0$ denote the corresponding undamped linearization on $E$.
The uniform reset vanishes on differences, so $A=rA_0$.
For $A_0$ the total masses at each age including the hub rotate
cyclically. Those quotient modes have modulus one and become strictly
stable after damping. On the invariant space of zero age totals,
after one step all label proportions are refreshed within each age and
path, so any further quotient outside this refreshed subspace has only
zero eigenvalues. On the refreshed subspace use the deviations $x_i$ in
path-one masses, the path-zero deviations being their negatives. The
deviation of pure active mass at age $i$ is $c_i x_i$. Thus the
undamped action constraint gives exactly the companion map
$$
 x'_1=-\sum_{i=1}^{L-1}c_i x_i,\qquad
 x'_{i+1}=x_i \quad(1\le i<L-1).
$$
Its characteristic polynomial is $z^{L-1}H(1/z)$ and each eigenvalue
has a one-dimensional eigenspace, by the shift equations. The roots
of $1+u/2-u^2/2$ are $-1$ and $2$. Therefore roots of $H$ have
moduli $r$ and $r\,2^{1/3^b}$, and $-r$ occurs in every factor,
simply there, hence with multiplicity $d$. No positive real root
has modulus $r$, and no root has multiplicity exceeding $d$.
Taking reciprocals and multiplying by $r$ proves $\rho(A)=1$, no
eigenvalue $+1$, and a Jordan block of length $d$ at $-1$.
All kernels are strictly positive, so the required variance is positive
in every nonconstant projection. The theorem gives the claimed sharp
rates for even $N$.

### 6.2 Why a noise qualification matters

Let $h$ be mixed, with passive transition to $h$ and active transition
to a second state $l$. Both actions at $l$ lead to $h$. Reward is
one except for passivity at $l$, which pays zero. For $\alpha=1/2$
the unique optimal LP has masses $1/4$ at each active pair and $1/2$
at the passive hub pair: indeed $l$ must always be active at optimum,
and balance equates the two active masses. The single-arm chain is
irreducible and aperiodic. With $b$ arms at $l$, activate as many
of them as possible. If $b>N/2$ the next count is zero; thereafter
the count evolves as $b'=N/2-b$ and reward one per arm is attained.
Thus the linearized eigenvalue is $-1$ but there is no projected
transition noise and no long-run gap, for any even $N$.
