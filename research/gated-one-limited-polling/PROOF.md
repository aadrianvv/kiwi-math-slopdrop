# A Laurent-product solution for gated / one-limited polling

*Research draft, 13 December 2026. Proposed proof, pending independent review.*

## 1. Problem and result

[Boon, Boxma and Winands, *Queueing Systems* 68 (2011), 365–374](https://doi.org/10.1007/s11134-011-9247-9), [Open Problem 1, §3.2](https://arxiv.org/pdf/1408.0142#page=4), ask for the joint stationary queue-length probability generating function at polling instants for two cyclically visited queues, the first gated and the second one-limited. We give an explicit convergent transform solution. It uses iterates of a scalar branching transform, Laurent coefficients, and two geometrically convergent operator series. There are no unspecified boundary functions, infinite systems left to solve, or stationary probabilities as inputs. Green sums for individual coefficients need not converge geometrically for heavy-tailed input; we include a separate tail bound.

The assumptions are the usual ones of the question: independent Poisson inputs of rates $\lambda_i$, independent iid service and switch-over sequences of the indicated laws, with finite means. The server serves all customers present at the beginning of a queue-1 visit, and one customer if present at the beginning of a queue-2 visit. $S_i$ is the switch-over time after queue $i$. Write $b_i=\mathbb E B_i$, $s=\mathbb E(S_1+S_2)$, $\rho_i=\lambda_i b_i$, $\rho=\rho_1+\rho_2$. We take
$$
s>0,\qquad \rho+\lambda_2 s<1
\tag{1}
$$
and initially $\lambda_2>0$. No higher moments are needed. The condition $s>0$ permits either individual switch-over to vanish. When both vanish, the literal repeated polling recursion at emptiness has an absorbing empty chain and zero cycle duration there; defining physical polling instants after idling requires a separate convention. Section 8 discusses this distinction and the trivial zero-input case.

For a nonnegative random time $T$ use the notation
$$
T[z,w]=\mathbb E e^{-T(\lambda_1(1-z)+\lambda_2(1-w))}.
$$
Introduce the bivariate PGFs
$$
\begin{aligned}
h(z,w)&=B_1[z,w],\\
D(z,w)&=S_1[z,w]\,S_2[h(z,w),w],\\
E(z,w)&=B_2[h(z,w),w],\qquad A(z,w)=D(z,w)E(z,w).
\end{aligned}
$$
At a queue-2 polling instant let $X$ count customers at queue 1 (the **phase**) and $Y$ those at queue 2 (the **level**). From $(x,y)$ the PGF of the next such pair is
$$
h(z,w)^x
\begin{cases}
 w^{y-1} A(z,w),&y\ge1,\\
 D(z,w),&y=0.
\end{cases}
\tag{2}
$$
Indeed, the queue-1 customers present now and the ones arriving during the optional queue-2 service and the subsequent switch to queue 1 are all served in the next gate. Each such service generates a pair of offspring counts with PGF $h$. Then come the arrivals during $S_1$.

Here is the transform recipe. A kernel $M$ on nonnegative integer phases acts on column vectors; row distributions multiply on the left. Write $e_z(x)=z^x$ (including $0^0=1$). The entries of a kernel specified by $(M e_z)(x)$ are its coefficients in $z$. With $h_0=z$, $h_{i+1}=h(h_i,w)$, define for each integer $j$
$$
\begin{aligned}
(U_j e_z)(x)
 &= \sum_{\ell\ge0} [w^{j+\ell}]\,
    h_\ell^x\prod_{i=0}^{\ell-1}A(h_i,w),\\
(D_j e_z)(x)
 &= \sum_{\ell\ge1} [w^{j+\ell-1}]\,
    h_\ell^x D(h_{\ell-1},w)\prod_{i=0}^{\ell-2}A(h_i,w).
\end{aligned}
\tag{3}
$$
Negative coefficient indices give zero and empty products are one. In particular $D_j$ denotes a Green kernel, not just a coefficient of the single PGF $D$.

**Theorem.** The following formulas determine the requested PGFs on the closed bidisk. The series in (3) have nonnegative coefficient kernels with uniformly bounded row sums. For the explicit $\alpha>0$ of §5 set
$$
J=\alpha\sum_{k\ge0}(I-\alpha U_0)^k,\qquad K=D_0 J .
\tag{4}
$$
The series converges geometrically in the maximum absolute row-sum norm. $K$ is stochastic. With $\delta_0$ unit mass at phase zero, form the probability row
$$
\eta=\lim_{r\to\infty}\delta_0 K^{2r}
=\delta_0+\sum_{r\ge0}\delta_0(K^{2r+2}-K^{2r}),
\tag{5}
$$
also geometrically convergent, now in total variation. Set
$$
p_0=\frac{1-\rho-\lambda_2s}{1-\rho}.
$$
Then the PGFs at the beginnings of visits to queues 2 and 1, respectively, are
$$
\boxed{\begin{aligned}
F_2(z,w)&=p_0\,\eta\left[e_z+\sum_{j\ge1}w^j(D_j-U_j)e_z\right],\\
F_1(z,w)&=S_2[z,w]\left[F_2(z,0)+B_2[z,w]\frac{F_2(z,w)-F_2(z,0)}{w}\right].
\end{aligned}}
\tag{6}
$$
In the first line take the $\eta$-average **coefficient by coefficient** before summing in $j$. These averaged coefficients are nonnegative in the phase PGF and their total mass after multiplication by $p_0$, including the boundary term, is one. Quotients at removable singularities are interpreted by continuity.

## 2. Two unrestricted walks and their clans

Use the busy transition in (2) on every integer level, including zero and negative levels. This is the ordinary unrestricted walk. A second walk, started at level zero, uses the idle transition $D$ for its first step only and then the unrestricted busy transition forever. Both start with phase $x$. Their expected occupation kernels at level $j$ are exactly $U_j$ and $D_j$, the latter counting from time one. This follows by composing (2): each busy step decrements the level by one and both types of step substitute $h(z,w)$ for the incoming phase variable. For a first idle step among $\ell$ steps its factor is thus $D(h_{\ell-1},w)$, giving (3).

Interpret each phase customer as a particle producing phase children and level marks with PGF $h$. Each step also produces independent immigration, phase children and marks with PGF $A$ (or $D$ for the idle step). Children produce their own independent families from the next step on. Write
$$
m=\partial_z h(1,1)=\rho_1<1,\quad
c=\frac{\lambda_2 b_1}{1-m},\qquad u_A=\partial_z A(1,1).
$$
A phase particle's total number of marks over its whole family has mean $c$, and PGF $\phi(w)$ given by iteration of $\phi=h(\phi,w)$ from $1$. Indeed the generation means are geometric and extinction is almost sure. In particular the iteration error on $|w|\le1$ is at most twice the probability of survival to the truncated generation, bounded by $2m^k$ after $k$ iterates. If $Z$ is the total number of marks of one ordinary immigrant clan, including its initial marks, then
$$
P(w)=\mathbb E w^Z=A(\phi(w),w),\qquad
a=\mathbb E Z=\frac{\lambda_2(b_2+s)}{1-m}<1,\qquad d=1-a>0 .
\tag{7}
$$
For an idle-step clan the mean is $a_0=\lambda_2 s/(1-m)$. The formulas follow by differentiating or by adding the mean direct marks and $c$ times the mean phase arrivals. The ordinary unrestricted level at time $l$ starting at zero is bounded above, simultaneously in time, by
$$
H_x+\sum_{i=1}^{l}(Z_i-1),
\tag{8}
$$
where $H_x$ is the total marks of the $x$ initial families, and the $Z_i$ are independent copies of $Z$ independent of $H_x$. This simply charges future marks of every already introduced family immediately. The first-idle walk satisfies the same upper bound plus one, by adding an independent $E$ clan on its first step. Both walks therefore tend to $-\infty$ in level almost surely.

We use the supremum $W=\sup_{l\ge0}\sum_{i=1}^l(Z_i-1)$, finite almost surely by negative drift. For $0<w<1$,
$$
\mathbb E w^W=\frac{d(1-w)}{P(w)-w},\qquad
\mathbb P(W=0)=d/P(0)\ge d.
\tag{9}
$$
In fact by splitting off the first step, $W$ has the law of $(W'+Z-1)_+$ for an independent copy $W'$. Multiplying its PGF relation by $w$ leaves the correction $(w-1)\mathbb P(W=0)P(0)$ for reflection; normalization as $w\uparrow1$ gives (9). No mean of $W$ is required.

## 3. Uniform control of the Green kernels

Use subscripts $x$ for initial phase with initial level zero in the ordinary unrestricted walk, writing $X_l,Y_l$ for its coordinates. For a finite cutoff $L$ put
$$
B_L=\sup_{x,j}\sum_{l=0}^L\mathbb P_x(Y_l=j).
$$
The same supremum results if we only take $j=0$: apply the strong Markov property on first visiting $j$ and translate levels. Let $p=A(0,0)>0$, $p_h=h(0,0)>0$, $p_E=E(0,0)>0$. We first prove
$$
\mathbb E_x\sum_{l=1}^L X_l\mathbf 1_{\{Y_l=j\}}
 \le C_0+C_1B_L\quad\text{for }j\le0,
\qquad
C_1=\frac{u_A}{p(1-m)} .
\tag{10}
$$

For the initial families, if $m=0$ there is no phase contribution at positive times, and take $C_0=0$. Otherwise choose $t>1$ with $mt<1$ and put $g=h(1,1/t)<1$ (here $\lambda_2>0$, $b_1>0$). On $Y_l\le0$ the first-generation marks of the other $x-1$ initial families cannot exceed $l$. They are independent of the selected family's generation-$l$ size. Markov's inequality bounds the expected initial phase contribution on this event by $x m^l t^l g^{x-1}$ for $x\ge1$. Summing gives (10)'s initial term with
$$
C_0=\frac{mt}{(1-mt)(1-g)^2}.
$$

For immigration fix a lag $r\ge0$. At each time $l\ge r+1$ isolate the clan introduced at step $l-r$. Its phase contribution $V$ and level marks $M$ through time $l$ have a law depending only on $r$, with $\mathbb E V=u_A m^r$. All remaining families are independent of this clan; denote the level with its contribution removed by $Y_l^{(-)}$. Its law is the law of $Y_l$ conditioned on that immigration being null, an event of probability $p$. Hence for any mark count $b$,
$$
\mathbb P_x(Y_l^{(-)}=j-b)\le p^{-1}\mathbb P_x(Y_l=j-b).
$$
Multiply by $\mathbb E[V\mathbf 1_{\{M=b\}}]$ and sum first in $l$, then in $b$. The result for this lag is at most $p^{-1}B_L u_A m^r$. Summing the lags proves (10). The selected immigration index varies with $l$; the argument only uses its one-time deletion law and the fact the isolated lag distribution is the same at each $l$.

Choose an integer $M_0>2 C_1$, $M_0\ge1$. At any visit to zero with $X\le M_0$, with probability at least
$$
\delta=p p_h^{M_0}d>0
$$
there will be no further zero visit. Indeed one null offspring generation and null immigration move the walk to phase zero at level $-1$, and (8)–(9) bound the chance to remain strictly negative thereafter from below by $d$. Thus the expected number of these small-phase visits is at most $1/\delta$, by successive stopping times. Count the initial visit separately and use (10) divided by $M_0$ for the other large visits. This gives
$$
B_L\le1+\delta^{-1}+(C_0+C_1B_L)/M_0,\qquad
B_L\le B:=2(1+\delta^{-1}+C_0/M_0).
\tag{11}
$$
Passing to the limit gives $\|U_j\|\le B$ for all $j$, using the maximum absolute row-sum norm.

The first-idle path shifted down by one at every positive time has the law of the ordinary path there given a null extra $E$ clan at the first step. Consequently
$$
\|D_j\|\le B/p_E,\qquad
\mathbb E_x^{\rm idle}\sum_{l\ge1} X_l\mathbf 1_{\{Y_l=0\}}
\le (C_0+C_1B)/p_E=:C_2 .
\tag{12}
$$
The second bound uses (10) at level $-1$. All comparisons were made before imposing the reflecting boundary at zero.

## 4. Recovering a true boundary cycle

In the first-idle walk let $\tau$ be the first return to level zero at a strictly positive time. Because the first step is nonnegative in level, subsequent downward jumps have size at most one, and (8) tends to $-\infty$, this time is finite almost surely. Up to and including this return the walk has exactly the law of (2) started on the boundary. Define the stochastic kernel
$$
K_*(x,x')=\mathbb P_x^{\rm idle}(X_\tau=x').
$$
The unrestricted continuation after $\tau$ starts from this phase at level zero. Thus
$$
D_0=K_* U_0,\qquad
D_j=R_j+K_*U_j\quad(j>0),
\tag{13}
$$
where $R_j$ counts expected occupations at level $j$ strictly between the two boundary visits. No visit prior to $\tau$ at time at least one contributes to $D_0$.

For the ordinary unrestricted walk, let $G$ be the substochastic phase kernel at its first positive-time return to zero, with mass missing if it does not return. By the same decomposition
$$
U_0=\sum_{\ell\ge0}G^\ell .
\tag{14}
$$
Since $G^\ell\mathbf1$ decreases in $\ell$, (11) gives $\|G^\ell\|\le B/(\ell+1)$. In particular some power has norm strictly below one, so (14) converges in norm and $U_0^{-1}=I-G$. The auxiliary $G$ and $K_*$ are only used in the proof. Neither has to be found by a first-passage calculation.

## 5. Explicit geometric inversion and boundary distribution

Choose an integer $M>2B$, and take
$$
\alpha=1/(4M),\qquad r=1-\alpha,\qquad \theta=2r/(1+r)<1.
$$
Since $\|G^M\|\le1/2$ and $r^{2M}\ge1/2$, we have $\|G^\ell\|\le 2 r^{2\ell}$. On $|z|=r$,
$$
\left|1-\frac{\alpha}{1-z}\right|
=\left|\frac{r-z}{1-z}\right|\le\theta
$$
by squaring or maximizing at $z=-r$. Accordingly the coefficient of degree $\ell$ in $(1-\alpha/(1-z))^k$ has magnitude at most $\theta^k r^{-\ell}$. Substituting $G$ is legitimate by the absolute norm bound, and gives
$$
\|(I-\alpha U_0)^k\|\le\frac{2\theta^k}{1-r}.
$$
Hence (4) indeed gives $J=U_0^{-1}$ and $K=K_*$ by (13).

By (12) we have $\sup_x \mathbb E_x^{\rm idle}X_\tau\le C_2$. Choose an integer $M_1\ge1$ with $M_1\ge 2 C_2$. With probability at least $1/2$ the return phase is at most $M_1$, and then one idle step has probability at least $D(0,0)p_h^{M_1}$ to give another boundary visit at phase zero. Thus
$$
K^2(x,0)\ge\epsilon_*:=D(0,0)p_h^{M_1}/2>0
\qquad\text{for every }x.
$$
By splitting off this common atom, $K^2$ contracts total variation between probability rows by at most $1-\epsilon_*$. This proves (5) with error at most $(1-\epsilon_*)^r$ in total variation after $r$ iterations, where the iteration index in (5) is unrelated to the contour radius. The unique invariant probability for $K^2$ is also invariant for $K$, since its product with $K$ is another fixed point of $K^2$. The row $\eta$ has mean phase at most $C_2$.

## 6. Normalization and stationary occupation

The conditional mean increment of $Y+cX$ is $-d$ at positive levels and $a_0$ at zero by (2) and (7). In a boundary excursion started at phase $x$, stopping at $\tau\wedge L$ with $L\ge1$ and using nonnegativity gives
$$
d\,\mathbb E_x(\tau\wedge L-1)\le cx+a_0.
$$
Consequently $\mathbb E_\eta\tau<\infty$. To use equality at the unbounded stopping time, note that $\mathbb E[X_{l+1}\mid X_l,Y_l]\le m X_l+u_A$ in the actual chain. Summing up to $\tau\wedge L$ shows
$$
(1-m)\mathbb E_\eta\sum_{l<\tau\wedge L}X_l
\le \mathbb E_\eta X_0+u_A\mathbb E_\eta\tau .
$$
Thus the total expected absolute increments of $Y+cX$ up to return are finite, by (2), since the conditional absolute increments are bounded by a constant times $1+X_l$. As $X_\tau$ and $X_0$ have the same law under $\eta$, the drift identity yields
$$
\mathbb E_\eta\tau=1+a_0/d=1/p_0 .
$$
The expected occupation measure from time zero to just before $\tau$, multiplied by $p_0$, is invariant by telescoping one transition. It is the unique stationary law: from any starting phase and positive level, (8) with that added level gives a finite hitting time of zero almost surely. The uniform two-return atom then ensures eventual hitting of $(0,0)$ almost surely. The unique closed recurrent class therefore contains this state.

The boundary row is $p_0\eta$. The row at level $j>0$ is $p_0\eta R_j=p_0\eta(D_j-U_j)$ by (13) and $\eta K=\eta$. This proves the first line of (6), including absolute convergence of the averaged PGF on the closed bidisk. The second follows by performing just the optional queue-2 service and the switch to queue 1. In particular $F_2(z,w)=S_1[z,w] F_1(h(z,w),w)$, as required by the standard polling equations.

## 7. Evaluation and tail control

Here are details on the distinction between an exact transform solution and its numerical cost. At a fixed starting phase $x$ and level $j$, the portion of the row sum of (3) at indices $\ell\ge L\ge1$ is bounded, respectively, by
$$
\begin{aligned}
B\,\mathbb P(H_x+Z_1+\cdots+Z_L+W\ge L+j),\\
B\,\mathbb P(H_x+Z_1+\cdots+Z_L+W\ge L+j-1),
\end{aligned}
\tag{15}
$$
using independent variables in these probabilities. Indeed a visit at or after $L$ requires the scalar upper walk (8), respectively its translate by one, to reach that level or higher at or after $L$. The supremum of subsequent increments has the law (9), independent of the first $L$ clans and the initial families. Conditional on the first actual visit at or after $L$, expected subsequent occupations including that visit are bounded by $B$ because all further steps are ordinary. The probabilities in (15) tend to zero by the strong law and $a<1$, without a variance assumption. Their upper tails are one minus a finite sum of coefficients of
$$
\phi(w)^x P(w)^L\,\frac{d(1-w)}{P(w)-w}.
$$

In particular each row in (3) can be approximated in absolute row-sum norm: truncate the time using (15), and for each retained time the finite expected phase bounds its phase tail by Markov's inequality. Finite-step PGFs and coefficients use only the input transforms. For example, composition of PGFs with nonnegative coefficients can always be evaluated by finite offspring truncation and bounding omitted mass, or by coefficient extraction on interior circles. In a finite product of kernels one needs only finitely many starting phases to a given tolerance: truncate the first row in absolute mass, then the finitely many requested subsequent rows, bounding propagated errors by the uniform kernel norms. The geometric bounds in §§4–5 control the outer operator and invariant-row truncations, even though (4) has signed summands. Finally truncate the level sum in (6) by subtracting computed level masses at $z=1$ from one. The omitted total mass tends to zero and controls the error throughout the closed bidisk. This gives certified arbitrary-accuracy evaluation when the input probabilities or transforms and means are supplied with effective enclosures. No assertion of numerical efficiency is intended.

## 8. Further transforms and conventions

With the ordinary positive-mean switch-over convention of (1), put
$$
G_1=F_1(h(z,w),w),\qquad
G_2=F_2(z,0)+B_2[z,w]\frac{F_2(z,w)-F_2(z,0)}{w}.
$$
These are the joint PGFs at the ends of the two visits. Let $u=\lambda_1(1-z)+\lambda_2(1-w)$ and $\ell_T=(1-T[z,w])/u$, with the limiting value $\mathbb ET$ at $u=0$. The mean cycle duration is $\bar C=s/(1-\rho)$. Indeed one cycle serves $\mathbb E X_{\rm gate}=\lambda_1\bar C$ queue-1 customers and $1-p_0=\lambda_2\bar C$ queue-2 customers on average by arrival balance. The gate mean is finite by the phase bound in §6 and the finite mean of the intervening arrivals. Equivalently, if $L$ denotes that gate mean, the next gate has mean $\rho_1 L+\lambda_1(s+b_2(1-p_0))$ by the cycle recursion, giving the same identities.

The stationary arbitrary-time PGF counting customers in service is
$$
\frac1{\bar C}\left[
\ell_{B_1}\,z\frac{F_1(z,w)-F_1(h(z,w),w)}{z-h(z,w)}
+\ell_{B_2}\big(F_2(z,w)-F_2(z,0)\big)
+\ell_{S_1}G_1+\ell_{S_2}G_2
\right].
\tag{16}
$$
This is the cycle occupation integral. At a gate of size $x$, the successive queue-1 service beginnings have queue-1 factors $z^{x-i+1}h^{i-1}$, $1\le i\le x$, accounting jointly for arrivals to both queues in the preceding services. Integrating during the current service gives the multiplier $\ell_{B_1}$. The one-limited term requires a nonempty queue and the switch terms start from the corresponding end-of-visit PGF. Averaging the occupation integrals under the embedded stationary law and dividing by the mean duration gives the stationary time law.

For FCFS order within each queue and positive arrival rates, let $\widetilde W_i$ denote the waiting-time Laplace transform, excluding service. Write $h_1(z)=B_1[z,1]$. Then
$$
\widetilde W_1(\lambda_1(1-z))
=\frac{F_1(z,1)-F_1(h_1(z),1)}{\lambda_1\bar C\,(z-h_1(z))},
\qquad
\widetilde W_2(\lambda_2(1-w))
=\frac{F_2(1,w)-F_2(1,0)}{w(1-p_0)}.
\tag{17}
$$
Indeed at service start the customers of the same queue waiting behind the tagged customer are exactly those arriving during its wait. The wait does not depend on these subsequent same-queue arrivals: they neither overtake it nor alter any visit before it starts service. These counts thus give the displayed Laplace transforms by the Poisson law. Summing the service-start PGFs with the customer in service removed gives (17), normalized by the numbers served per cycle. Values on the real unit intervals determine the transforms.

If $\lambda_2=0$ and $s>0$ the second queue is empty in stationarity, and $F_2(z,w)=\prod_{i\ge0}D(h_i(z,1),1)$ by subcritical branching with immigration; the second line of (6) still applies. If $s=0$, equations (2) with no idling correction have the trivial embedded stationary law at the empty state under $\rho<1$. This does not represent a physical stationary polling convention with infinitely many instantaneous empty visits. For example, the following specifies an alternative explicitly: at an empty queue-2 polling epoch, count that epoch once, wait for the next arrival, and begin the cycle with that arrival, not counting an extra queue-2 polling epoch. First take $\lambda_2>0$. Put $r_i=\lambda_i/(\lambda_1+\lambda_2)$. In (3) keep $U_j$ unchanged but replace the row $x=0$ of $D_j$ by
$$
r_1 D_j(1,\cdot)+r_2 U_{j-1}(0,\cdot)-r_2\mathbf 1_{\{j=1\}}\delta_0.
$$
Here $D_j(1,\cdot)$ denotes the **phase-one** row before replacement. The first possibility starts with one gated customer; the second uses a busy service from level one, omitting time zero. All bounds persist: (12) for the new row follows by the same comparisons, and the common-atom bound uses the smaller of $p_h^{M_1}$ and $r_1p_h+r_2p_E$ in place of $D(0,0)p_h^{M_1}$. In (6) use $p_0=[1+\eta(0)(r_1 c+r_2 a)/d]^{-1}$ by the same boundary drift, since at that special start the mean next $Y+cX$ is $r_1 c+r_2 a$. In $F_1$ add $p_0\eta(0)(r_1 z+r_2 B_2[z,w]-1)$ to account for the first arrival replacing the empty visit. The optional time and waiting formulas (16)–(17) were given for (1), not this altered convention.

For completeness, in that last idling convention with $s=0$, $\lambda_2=0<\lambda_1$, every post-idle gate starts with one customer. The phase evolves as a subcritical Galton–Watson process until extinction. Thus at queue-2 epochs the boundary cycle occupation gives
$$
F_2(z,w)=\frac{1+\sum_{l\ge1}(h_l(z,1)-h_l(0,1))}
 {1+\sum_{l\ge1}(1-h_l(0,1))},\qquad
F_1(z,w)=F_2(z,w)+F_2(0,1)(z-1).
$$
The positive-generation masses are bounded by $m^l$. With neither arrivals nor switch-overs there is no nontrivial polling clock.
