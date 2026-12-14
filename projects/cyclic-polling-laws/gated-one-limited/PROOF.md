# The gated / one-limited polling transform from a scalar substitution series

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r234.md)

Proposed proof. The review is internal, not peer review or formal verification.

We address Open Problem 1 in §3.2 of
[Boon, Boxma and Winands, *On open problems in polling systems* (2011)](https://arxiv.org/pdf/1408.0142#page=4)
([published article](https://doi.org/10.1007/s11134-011-9247-9)).
The requested quantities are the **joint** queue-length PGFs at
the two polling instants; see also [ORdős #104](https://ordos-problems.github.io/problems/polling-gated-one-limited-pgf.html).
This is the Poisson model, not the renewal
and long-switch-over question in that paper.

We give a convergent transform solution, not an elementary closed
form. In particular:

* A scalar substitution and finite coefficient extractions give
  successive first-return kernels, without solving a matrix root
  equation or truncating the phase inside an excursion.
* A one-variable boundary transform is obtained by finite inverses
  with explicit error $O(R^{-m/2}+T^{-1/2})$, with $R>1$, phase
  cutoff $m$ and first-return time cutoff $T$. The key estimate
  uses the last step into an empty one-limited queue.
* Given the boundary transform, a scalar series on the unit circle
  gives the joint PGF. Alternatively a coefficientwise nonnegative
  construction gives finite approximants on the entire closed
  bidisc with a posteriori uniform error at most one minus their
  computed mass. Only first moments are required.

## 1. Model and substitution

Independent Poisson streams of rates $\lambda_i>0$ enter queues
$Q_i$. Service times $B_i$ and switch-over times $S_i$ from $Q_i$
to the other queue have independent copies with finite means
$b_i,s_i$, independent of the streams. Take $s=s_1+s_2>0$;
either individual switch-over can vanish. At $Q_1$ serve all and
only customers present on arrival. At $Q_2$ serve just one if
nonempty. The model uses successive visits, including visits to
empty queues. See §7 for boundary conventions.

Set $\rho_i=\lambda_i b_i$, $\rho=\rho_1+\rho_2$, and assume
$$
                  \rho+\lambda_2s<1. \tag{1}
$$
We verify this stability condition below. Denote the joint PGFs
on arrival of the server at the respective queues by $F_1,F_2$.
Use the source's abbreviated transforms
$$
 \begin{split}
 \beta_i(z,w)&=E\exp[-B_i(\lambda_1(1-z)+\lambda_2(1-w))],\\
 \sigma_i(z,w)&=E\exp[-S_i(\lambda_1(1-z)+\lambda_2(1-w))].
 \end{split}
$$
Write
$$
 \psi=\beta_1(z,w),\qquad
 b(z,w)=\sigma_1(z,w)\sigma_2(\psi,w),\qquad
 a(z,w)=b(z,w)\beta_2(\psi,w).
$$
Use **$Q_2$ starts** as the chain epochs, with $X,Y$ the counts
at $Q_1,Q_2$. From $(i,y)$ the next joint PGF is
$$
    \psi(z,w)^i
    \begin{cases}
       b(z,w),&y=0,\\
       w^{y-1}a(z,w),&y>0 .
    \end{cases}                                      \tag{2}
$$
Indeed, arrivals at $Q_1$ during the possible $B_2$ and the
following $S_2$ are included in the next gate, so each contributes
a fresh $\psi$. Arrivals during $Q_1$ service or $S_1$ are counted
directly.

Let $v(z)=(1,z,z^2,\ldots)^\top$. Matrices on the single phase
index $i=X$ are specified by
$$
 A(w)v(z)=a(z,w)v(\psi(z,w)),\qquad
 B(w)v(z)=b(z,w)v(\psi(z,w)).
 \tag{3}
$$
Thus the coefficient of $z^j w^k$ in row $i$ is the probability
of next phase $j$ and $k$ new $Q_2$ arrivals in a busy or empty
step, respectively. These are nonnegative matrix series with
stochastic sums at $w=1$. Products act by scalar substitutions,
reading from the right. The decrement on a busy step is **not**
included in $A$.

## 2. Computing first returns by coefficient extraction

For a trajectory starting at $(i,0)$ let
$\tau=\inf\{n\ge1:Y_n=0\}$. Set
$$
 K_n(i,j)=\Pr_{i,0}(\tau=n,X_n=j),\qquad K=\sum_{n\ge1}K_n.
$$
The following recursion expresses $K_n$ entirely in terms of (3):
$$
 \begin{split}
 U_k&=[w^k]A(w)^k\qquad(k\ge0,\ U_0=I),\\
 V_n&=[w^{n-1}]B(w)A(w)^{n-1}\qquad(n\ge1),\\
 K_n&=V_n-\sum_{\ell=1}^{n-1} K_\ell U_{n-\ell}.
 \end{split}                                           \tag{4}
$$
To prove it, start at level zero with one empty step. Then take
busy steps regardless of level, extending the $\mathbb Z$-valued
second coordinate through zero or below. These are genuine
kernels since the phase and arrival-count law of each busy step
does not depend on the level. Before the first positive-time
return to level zero this walk agrees with the original chain:
downward jumps have size at most one. Its probability matrix to
be at level zero at time $n$ is $V_n$. Split at the first return.
After that return the unrestricted walk takes only busy steps,
so its zero-displacement probability matrix in $k$ steps is $U_k$.
Thus $V_n=\sum_{\ell=1}^n K_\ell U_{n-\ell}$, proving (4).

**Finite evaluation.** No infinite intermediate matrix sum need be
performed in evaluating an entry in (4). Expand the recursion into
a finite signed sum of products of $U$ and $V$. Use a distinct
variable for each coefficient extraction. For example
$$
  V_n U_k v(z)=[u^{n-1}w^k]B(u)A(u)^{n-1}A(w)^k v(z).
$$
The right side uses only (3) and scalar compositions; now extract
$[z^j]$ in the required row. This works for every finite product,
since the generating variables of its factors are independent
formal markers. Equivalently use derivatives at zero, justified by
absolute convergence of the probability series inside the unit
discs. Repeating factors with their own markers is enough; no
expectation over unknown phases remains. Efficiency in the time
index is not asserted.

## 3. Return-time and phase bounds

Let
$$
 c=\frac{\lambda_2 b_1}{1-\rho_1},\quad
 H=\frac{\lambda_2 s}{1-\rho_1},\qquad
 D=1-\frac{\lambda_2s+\rho_2}{1-\rho_1}>0 .
$$
The linear function $L=Xc+Y$ has conditional increment of mean
$H$ at level zero and $-D$ at positive levels. In fact, writing
$I=1_{\{Y>0\}}$, (2) gives
$$
 \begin{split}
 E(X'\mid X,Y)&=\rho_1 X+\lambda_1 s_1+
                     \rho_1\lambda_1(s_2+b_2 I),\\
 E(Y'-Y\mid X,Y)&=-I+\lambda_2[b_1 X+s_1+
                       (1+\rho_1)(s_2+b_2 I)].
 \end{split}                                             \tag{5}
$$
Stopping before the first return, at a bounded horizon, and
using $L\ge0$ gives
$$
 E_{i,0}\tau\le 1+(ci+H)/D=:L_i .                         \tag{6}
$$
Indeed the first step adds mean $H$ and the remaining steps
until stopping subtract mean $D$ each; let the horizon increase.
From positive level $y$ the mean first hitting time of level zero
is at most $(ci+y)/D$ by the same argument. In particular $K$ is
stochastic.

Put $R=1+\lambda_2/\lambda_1$. The crucial last-step estimate is
$$
 E[R^{X'}1_{\{Y'=0\}}\mid X,Y]\le1 .
$$
For $Y>1$ this is zero, and for $Y=0,1$ use the nonnegative
series of (2) at $(R,0)$. There $\psi=\sigma_1(R,0)=1$ and the
other factors are at most one, since the positive exponential
tilt on new gated-queue arrivals is exactly offset by the absence
of new one-limited arrivals during that time. This argument does
not require any exponential moment of service or switch-over times.
Sum over the possible last steps, conditioning on survival
through the preceding step, to obtain
$$
        \sum_j K(i,j)R^j\le E_{i,0}\tau\le L_i .            \tag{7}
$$
Also $K(i,0)\ge b(0,0)\psi(0,0)^i>0$ by the immediate return
to $(0,0)$ in (2). This event allows arrivals to $Q_1$ during
$S_2$ that are served at the intervening gate.

## 4. Solving the one-variable boundary problem

Let $C$ be $K$ with column zero replaced by zero. With $e_0$ the
row unit vector at zero set
$$
   r=e_0(I-C)^{-1},\qquad Z=r{\bf1},\qquad \pi=r/Z .
 \tag{8}
$$
We specify a convergent finite calculation of this inverse. Choose
$V_i=R^{i/2}$ and an integer $m_0$ so $L_i\le V_i/2$ for
$i>m_0$; such a cutoff can be found by testing where $L_i/V_i$
is decreasing and below $1/2$. Put
$$
 \delta=\min_{0\le i\le m_0} b(0,0)\psi(0,0)^i,\quad
 B_*=\frac{1+\max_{i\le m_0}L_i}{\delta},\qquad
 W_i=V_i+B_* .
$$
By (7) the killed kernel satisfies
$$
      CW\le\gamma W,\qquad
      \gamma=1-\frac{1}{2(1+B_*)}<1.                      \tag{9}
$$
For $i\le m_0$, $(CW)_i\le L_i+B_*(1-\delta)\le B_*-1$;
for $i>m_0$, use $V_i/2+B_*$. This proves (9).
Hence (8) is a positive Neumann series on column functions with
norm $\|f\|_W=\sup_i|f_i|/W_i$. Since $r=e_0+rC$ and $K$ is
stochastic, $rK=r$, giving an invariant probability $\pi$ for
the chain sampled at empty $Q_2$ visits. The expected number
of such steps to hit phase zero, from any starting phase, is
finite by (9). This also ensures uniqueness of $\pi$.

The boundary transform of the original chain is
$$
      \boxed{\Theta(z)=F_2(z,0)= p\,r v(z)/Z,\qquad
       p=\frac D{D+H}=1-\frac{\lambda_2s}{1-\rho}.}        \tag{10}
$$
To check normalization, start an excursion from $(X_0,0)$ with
$X_0\sim\pi$. Its expected length is finite by (6), (8)–(9).
The expected sum of $X_k$ for $0\le k<\tau$ is finite as well:
sum the first line of (5), stopping at $\tau\wedge n$, drop the
terminal nonnegative value and divide by $1-\rho_1$ to bound
this sum by $(E X_0+C_0 E\tau)/(1-\rho_1)$ for a fixed $C_0$.
The expected absolute sum of increments of $L$ up to return is
therefore finite by (5), since the absolute $Y$ increment is
bounded by one plus arrivals. The starting and ending phase
laws agree. Telescoping yields $0=H-D(E\tau-1)$, hence
$E\tau=1/p$. The expected occupation in the excursion, including
time zero and excluding time $\tau$, divided by $E\tau$, is
stationary by one-step telescoping. It has boundary mass $p$
and conditional phase law $\pi$. This stationary probability is
unique: every state reaches level zero by (6) and its positive-level
counterpart, then reaches $(0,0)$ almost surely by (9). This proves
(10) and existence under (1).

Conversely, for a stationary probability of (2), $E(Y'-Y)=0$
even before assuming $E Y<\infty$. Truncate both variables at
$n$ and use the common lower bound $-1$ on their difference.
Fatou first gives integrability of the positive increment, then
dominated convergence gives the asserted equality. By (5),
$E X<\infty$ if $b_1>0$, and the first line gives it directly
if $b_1=0$. The first line and $s>0$ force $\rho_1<1$.
The same linear drift identity now holds with $D$ not yet
known positive. Since $H>0$ and level zero has positive probability
(it can be reached in finitely many steps with positive probability
from every state by no arrivals), balance forces $D>0$. Thus (1)
is necessary as well.

### 4.1 Finite inverses with an error bound

Replace $C$ by $C_{m,T}$, retaining only rows $0\le i\le m$,
columns $1\le j\le m$, and returns of length at most $T$.
All these entries are given by the finite coefficient prescription
(4). Set $r_{m,T}=e_0(I-C_{m,T})^{-1}$ and
$Z_{m,T}=r_{m,T}{\bf1}$, using just a finite inverse.
With omitted coordinates extended by zero, $r_{m,T}\le r$
entrywise. One has
$$
     0\le (r-r_{m,T})W\le
     \varepsilon_{m,T}
       :=\frac{W_0(1+B_*)}{(1-\gamma)^2}
           \sup_{i\ge0}\frac{L_i}{W_i}
           \big(R^{-(m+1)/2}+T^{-1/2}\big).                \tag{11}
$$
For precision on the row truncation in this inequality,
first truncate **only columns and times**, obtaining
$\widetilde C_{m,T}$ on all rows. Its Neumann series starting
at zero gives exactly $r_{m,T}$ since all later occupied phases
are at most $m$. For each row, the omitted columns cost at most
$(1+B_*)R^{-(m+1)/2}L_i$ in $W$-weight by (7).
The late returns cost at most
$$
 (1+B_*)\sqrt{E_{i,0}R^{X_\tau}\Pr_{i,0}(\tau>T)}
 \le(1+B_*)L_i/\sqrt T
$$
by Cauchy–Schwarz and (6). Divide by $W_i$ and use the resolvent
identity with (9) for both inverses. This proves (11); the
supremum is bounded explicitly by $\max(1,\max_{i\le m_0}L_i)$.
In particular $Z_{m,T}\le Z\le Z_{m,T}+\varepsilon_{m,T}$ and
replacing $r,Z$ in (10) by their finite versions has uniform
error at most $2p\varepsilon_{m,T}$ for $|z|\le1$.

## 5. Recovering the joint transforms

From (2), for $w\ne0$,
$$
 F_2(z,w)=\frac{a(z,w)}{w} F_2(\psi(z,w),w)
       +\left(b(z,w)-\frac{a(z,w)}{w}\right)\Theta(\psi(z,w)).
 \tag{12}
$$
Now the boundary term is known independently. Take $|w|=1$
and put $z_0=z$, $z_{k+1}=\psi(z_k,w)$,
$u_k=a(z_k,w)/w$ and $b_k=b(z_k,w)$.
For $w\ne1$,
$$
 \boxed{F_2(z,w)=
     \sum_{k\ge0}\left(\prod_{i<k}u_i\right)
                      (b_k-u_k)\Theta(z_{k+1}).}          \tag{13}
$$
Indeed $|u_k|\le E\exp[-\lambda_2(1-\Re w)(S_1+S_2+B_2)]<1$
uniformly in $k$ and $|z|\le1$. Iterating (12) gives an error at
most the $n$th power of that bound after $n$ terms.

At $w=1$ add $\prod_{k\ge0}u_k$ to the right of (13).
In fact $|1-z_{k+1}|\le\rho_1|1-z_k|$, and $1-u_k,b_k-u_k$
are $O(|1-z_k|)$ by finite first moments, so the product and
series converge and $F_2(z_k,1)\to1$. Inside the unit disc
in $w$ use the Cauchy integral of the boundary values (13),
valid by continuity of PGFs on the closed bidisc. Equivalently,
use the positive expansion of §6.

Finally the joint PGF at the other polling instant is
$$
 \boxed{F_1(z,w)=\sigma_2(z,w)\left[
      \Theta(z)+\beta_2(z,w)\frac{F_2(z,w)-\Theta(z)}{w}
                    \right].}                             \tag{14}
$$
This is just the possible one-limited service followed by
switch-over. The quotient at $w=0$ is the first $w$ coefficient.
Equations (3), (4), (8)–(11) and (13)–(14) express both PGFs
using the given distributions, with no unknown boundary function.

## 6. A uniform positive approximation on both closed discs

For a fully coefficientwise construction define column functions
$$
 \begin{split}
  D_0(z,w)&=v(z),\\
  D_n(z,w)&= w^{1-n} B(w)A(w)^{n-1}v(z)
    -\sum_{\ell=1}^n K_\ell\, w^{\ell-n}A(w)^{n-\ell}v(z)
                          \qquad(n\ge1).
 \end{split}                                              \tag{15}
$$
These expressions are Laurent series with finite possible negative
part, which cancels. Indeed use the same unrestricted walk as in
(4). Its full $n$-step transform is the first term. Every path
with a first return by time $n$ contributes to exactly one of
the subtracted terms. Hence
$$
     (D_n(z,w))_i=E_{i,0}[z^{X_n}w^{Y_n}1_{\{\tau>n\}}],
$$
a nonnegative-coefficient PGF of a subprobability. In particular
$D_n(z,0)=0$ for $n\ge1$. Finite terms involving products with
$K_\ell$ again use distinct extraction variables as in §2.
For evaluations at nonzero boundary arguments one may either use
the continuous limits from inside or substitute directly by the
absolutely convergent probability transforms.

The excursion identity in §4 gives
$$
     F_2(z,w)=\frac pZ\,r\sum_{n\ge0}D_n(z,w).
$$
Take any $m,T,b_{\max}$ and compute the finite approximant
$$
 P_-(z,w)=\frac{p}{Z_{m,T}+\varepsilon_{m,T}}\,
      r_{m,T}\sum_{n=0}^{b_{\max}}D_n(z,w).
 \tag{16}
$$
Any explicit upper bound from (11) tending to zero can be used
for $\varepsilon_{m,T}$. This has nonnegative coefficients bounded
by those of $F_2$. As all three cutoffs tend to infinity,
$P_-(1,1)\to1$ by (11) and monotone convergence of the unnormalized
numerator along increasing cutoffs. Therefore
$$
     \sup_{|z|,|w|\le1}|F_2(z,w)-P_-(z,w)|
                       \le1-P_-(1,1)\ \longrightarrow\ 0.
$$
The same certificate applies to $F_1$ using the right side of
(14) with $P_-(z,w)$ and its **own** boundary $P_-(z,0)$.
Indeed (14) maps each monomial PGF to the PGF after a stochastic
transition, preserving nonnegativity and total mass. Thus neither
a moment beyond the first nor control of a singular contour near
$w=1$ is needed for uniform accuracy. These are mathematical
truncation bounds; interval bounds on primitive transform evaluations
would additionally be needed in finite-precision arithmetic.

The optional [centered reconstruction](CENTERED.md) gives a geometric
bound in the number of gated substitutions, uniform even near $w=1$,
with the boundary error from (11) kept separate.

## 7. Boundary conventions

If $\lambda_1=0<\lambda_2$, use any $R>1$ in the proof:
there are no new $Q_1$ arrivals and the last-step bound still
holds. If $\lambda_2=0$ and the usual subcritical load
$\rho_1<1$ holds, the one-limited queue is empty in stationarity,
and iterating (2) gives
$F_2(z,w)=\prod_{k\ge0} b(z_k,1)$ with the $w=1$ iteration of §5,
and $F_1(z,w)=\sigma_2(z,1) F_2(z,w)$.

If $s=0$ the literal visit-to-visit recursion (2) has an absorbing
empty state, and its only stationary probability is the point mass
there since every state can reach it. Infinitely many zero-time
empty visits are not a physical polling clock. A convention
suppressing such visits must specify how to restart when idle;
it need not have the same transform. For example, retain the
empty $Q_2$ epoch on first finding the entire system empty,
then wait there for the first arrival and perform the $Q_2$ step.
In this convention with positive rates and $\rho<1$, replace
row zero of $B(w)v(z)$ by
$$
 \frac{\lambda_1\psi(z,w)+\lambda_2 a(z,w)}
      {\lambda_1+\lambda_2}.
$$
This treats the first customer as a gated customer or an
immediately served one-limited customer, respectively.
Equation (3) for $B$ then has a rank-one row correction, so
finite evaluations still use scalar substitutions and the
coordinate vector supported at phase zero, which is $v(0)$.
Equations (4), (7)–(9), (11), (15) and (16) apply with the
following adjustments. Let $H_0$ denote the mean of $cX'+Y'$
under this new row, finite by first moments. Set $H=0$ and
$D=(1-\rho)/(1-\rho_1)$ in §3, use the bound
$L_i=1+(ci+H_0)/D$ for all phases, and in §4 use the actual
positive immediate return probability at phase zero in the
minimum defining $\delta$. The last-step exponential estimate
still holds by evaluating the new row at $(R,0)$. The mean
excursion normalization becomes
$$
       E_\pi\tau=1+\pi_0 H_0/D,\qquad
       F_2(z,w)=
          \frac{r\sum_{n\ge0}D_n(z,w)}{Z+H_0/D},
$$
since $r_0=1$. Use $Z_{m,T}+\varepsilon_{m,T}+H_0/D$ as the
denominator of the lower approximation, with no factor $p$.
For the corresponding $F_1$ adjust (14) by adding
$$
 F_2(0,0)\left(\frac{\lambda_1 z+\lambda_2\beta_2(z,w)}
                      {\lambda_1+\lambda_2}-1\right),
$$
to account for the same idle convention. The main positive
switch-over problem needs no such amendment.


## Prior work and scope

The result determines the joint PGFs at visit beginnings. Their conversion to other epochs is not claimed as a novelty: [Boxma, Kella and Kosiński, §2 and Theorem 1](https://pure.tue.nl/ws/portalfiles/portal/3402676/716454.pdf#page=6) give relations for obtaining the arbitrary-time queue-length PGF from visit and service transforms. No additional waiting-time formula is claimed here.

The [Borst–Boxma survey (2018), p. 350](https://pure.tue.nl/ws/portalfiles/portal/148933871/Borst_Boxma2018_Article_PollingPastPresentAndPerspecti.pdf#page=17) still lists this mixed-discipline model as resisting exact analysis. The first-return decomposition itself is standard. Here the one-step phase action eliminates the intermediate phase sums by finite scalar compositions, and the last-step tilt gives a certified boundary approximation without stronger moment assumptions. No elementary closed form or complexity improvement over all numerical methods is asserted.

Related numerical work includes the [visit-transform iteration of Al Hanbali, de Haan, Boucherie and van Ommeren](https://arxiv.org/abs/0910.0702), §§5–6 and 8, which treats limited service with exponential service times and names gated service as a possible extension. [Naumov and Samouylov (2025)](https://www.mdpi.com/2227-7390/13/2/209) discuss first-passage matrix equations and invariant-measure methods for M/G/1-type chains, including countably many phases. Countably many phases and first-passage renewal identities are not new here; the special scalar phase elimination and the explicit empty-step truncation bounds are the distinctions.
