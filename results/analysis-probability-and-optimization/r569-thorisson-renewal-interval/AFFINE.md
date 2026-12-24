# Arbitrary affine normalizations of a total renewal lifetime

Research draft. This strengthens the multiplicative classification and uses its elementary profile setup only. It needs no conclusion of the multiplicative theorem. It uses the two already established endpoint quantile obstructions.

Use the setting of [the multiplicative-scale paper](MULTIPLICATIVE.md): strictly positive i.i.d. interarrival times of infinite mean, a possibly zero finite independent nonnegative initial delay, and total lifetime $D_t$ of the interval containing the deterministic time $t$. Use $D_t=0$ before the initial delay. The increments may have atoms or be arithmetic.

**Theorem.** Let $a_t>0$ and $b_t\in\mathbb R$ be any deterministic functions. Then
\[
                         (D_t-b_t)/a_t\ \Rightarrow\ Y
\]
for some proper nondegenerate real limit if and only if there are $0<\alpha<1$, $0<c<\infty$ and $d\in\mathbb R$ such that
\[
       \overline F\in {\rm RV}_{-\alpha},\qquad a_t/t\to c,\qquad b_t/t\to d .
\]
In that case $Y$ has the law of $(W_\alpha-d)/c$, where $W_\alpha$ is the classical limit of $D_t/t$. In particular the existence of any proper nondegenerate affine limit already forces convergence of the relative age. No monotonicity of the normalizers or convergence of any individual recurrence time is assumed.

Sufficiency is the classical Dynkin–Lamperti limit and Slutsky. In [Dynkin's original formulation, Theorems 2–4](https://www.mathnet.ru/eng/im3572), the normalizer discussion begins with the forward excess, and the total-length limit is a consequence of that forward hypothesis. The necessity below starts only with convergence of the total length after arbitrary deterministic centering and scaling.

## 1. Affine coordinates and profiles

Suppose the affine limit exists. Fix two continuity levels $0<p_1<p_2<1$ of its lower quantile function with distinct finite quantiles $y_1<y_2$. Write $L_t,R_t$ for the corresponding lower quantiles of $D_t$. Eventually $0<L_t<R_t$: the mass at zero tends to zero, and $(L_t-b_t)/a_t\to y_1$, $(R_t-b_t)/a_t\to y_2$. Thus
\[
  Z_t=\frac{D_t-L_t}{R_t-L_t}\Rightarrow Z=\frac{Y-y_1}{y_2-y_1},\qquad
  \frac{D_t}{R_t}=\eta_t+(1-\eta_t)Z_t,\qquad \eta_t=L_t/R_t\in[0,1].
\tag{A}
\]
In particular the laws of $D_t/R_t$ are tight, and $\Pr(D_t\ge R_t)\ge1-p_2$. Each weak subsequential limit is nonnegative and gives positive mass to $[1,\infty)$.

Use (1)–(5) of [the multiplicative-scale paper](MULTIPLICATIVE.md), which require no convergence hypothesis on $D_t$ or any scale. In brief, every sequence has a subsequence $t_n\to\infty$ along which
\[
 \Psi_n(q)=\frac{\Phi(q/t_n)}{\Phi(1/t_n)}
       \to \Psi(q)=A+Bq+\int_{(0,\infty)}(1-e^{-qx})N(dx),\quad \Psi(1)=1,
\tag{B}
\]
where $A,B\ge0$, $\int(1\wedge x)N(dx)<\infty$. Capital $A,B$ here denote killing and drift coefficients, not the renewal age or residual time. The measures $Q_n(dv)=\Phi(1/t_n)U(t_n\,dv)$ converge vaguely on $[0,\infty)$ to $Q$ with transform $1/\Psi(q)$. Zero is in the support of $Q$, and $Q(s)=Q([0,s])>0$ for $s>0$. On $(0,\infty)$, $F(t_n\,dx)/\Phi(1/t_n)\to N(dx)$ vaguely. Put $J(x)=N((x,\infty))$ for $x>0$. At continuity points of $Q(s)$ and $J(x)$ with $0<s<x$,
\[
                   \Pr(D_{t_n s}>t_n x)\to Q(s)(A+J(x)).          \tag{C}
\]
The two measure identities in (9) of that paper become
\[
 B Q(dv)+\left(AQ(v)+\int_{[0,v)}J(v-u)Q(du)\right)dv=dv,
 \qquad
 v Q(dv)=Q*Q*\big(B\delta_0+xN(dx)\big)(dv).                      \tag{D}
\]
The added $AQ(v)$ follows by dividing $\Psi(q)$ by $q$ before multiplying by $1/\Psi(q)$; differentiation for the second identity is unchanged.

## 2. There is no mixed killing profile

Suppose $A>0$ and $B>0$ or $N\ne0$, with $A>0$ required in either case. Then $Q([0,\infty))=1/A$ and $Q$ has unbounded support. Indeed, if $N\ne0$, for $x>0$ in its support, (D) puts $u+x$ in the support of $Q$ whenever $u$ is there, by using $u,0,x$ in the convolution. Otherwise $B>0$ and $Q(dv)=e^{-Av/B}dv/B$. Choose two continuity points $s_1,s_2$ with $0<Q(s_1)<Q(s_2)<1/A$.

For either $s=s_j$ we must have $R_{t_n s}/t_n\to\infty$, since a bounded subsequence would imply tightness of $D_{t_n s}/t_n$ by (A), whereas (C) gives a positive limiting tail floor $A Q(s)$ as $x\to\infty$. Pass to a common further subsequence along which both $\eta_{t_n s_j}$ converge. Write the corresponding subsequential limits of $D_{t_n s}/R_{t_n s}$ as $W_s=\eta_s+(1-\eta_s)Z$. For every positive continuity point $z$ of $W_s$ and arbitrarily large fixed continuity points $x$ of $J$, the event $D_{t_n s}>zR_{t_n s}$ implies $D_{t_n s}>x t_n$ eventually. Send $x\to\infty$, then $z\downarrow0$, to obtain
\[
                  0<\Pr(W_s>0)\le A Q(s)<1.
\]
The strict lower bound follows from (A). Thus $\eta_s<1$ and the essential infimum of $W_s$ equals zero. This determines $\eta_s$ uniquely from the common essential infimum of $Z$ by $0=\eta_s+(1-\eta_s)\operatorname{ess\,inf}Z$. Hence the two $W_s$ have the same law, denoted by $W$.

Put $R_{n,j}=R_{t_n s_j}$. Applying the exact renewal tail identity at the threshold $zR_{n,j}>t_n s_j$ gives
\[
 \frac{\overline F(zR_{n,j})}{\Phi(1/t_n)}
            \longrightarrow \frac{\Pr(W>z)}{Q(s_j)}              \tag{E}
\]
for every $z>0$ at continuity. Extract a limit $\rho$ of $R_{n,2}/R_{n,1}$ on $[0,\infty]$. If $\rho=\infty$, fix $z>0$ with $\Pr(W>z)>0$ at continuity and compare the left side for $j=2$ to the left side for $j=1$ at an arbitrarily large fixed continuity point. Its upper bound tends to zero as that point increases, impossible. Exchanging indices excludes $\rho=0$. For $0<\rho<\infty$ monotonic squeezing in (E) gives
\[
             \Pr(W>z)/Q(s_2)=\Pr(W>\rho z)/Q(s_1)
\]
when both arguments are continuity points. Letting $z\downarrow0$ through such points contradicts $Q(s_1)<Q(s_2)$. This proves that $A>0$ permits only $\Psi(q)=1$.

## 3. The profiles with no killing

Suppose $A=0$. If $N=0$ then $\Psi(q)=q$. Otherwise write $M=\sup\operatorname{supp}N\in(0,\infty]$. For every continuity point $0<s<M$ of $Q$, (C) gives tightness of $D_{t_n s}/t_n$ and positive limiting probability above some positive threshold. Therefore $R_{t_n s}/t_n$ is bounded above and bounded away from zero, by (A) and the quantile probability bound. On a further subsequence for each $s$ we obtain
\[
                 D_{t_n s}/t_n\Rightarrow W_s=l_s+h_s Z,
                 \qquad h_s\ge0.                                \tag{F}
\]
The limit tail at $x>s$ is $Q(s)J(x)$ by (C) and right continuity. These conclusions concern only the chosen subsequential law for each $s$, not convergence of the location and scale on the entire sequence.

If for some collection of times the limits $W_s$ are nondegenerate with the same finite essential infimum $\ell$, then $h_s>0$, $z_*=\operatorname{ess\,inf}Z$ is finite, and
\[
                 W_s=\ell+h_s(Z-z_*).                            \tag{G}
\]
We will use this to recover multiplicative comparisons after recentering at a common support edge.

### A scaling observation

Suppose for pairs $r_i<s_i$ in such a collection that $s_i\ge\ell$, $s_i-\ell\to0$, $\beta_i=Q(s_i)/Q(r_i)>1$ and $\beta_i\to1$. Suppose also $s_i<M$. By (G) and comparison of the tails at $s_i<x<M$, we have $d_i=h_{s_i}/h_{r_i}>1$. For $K(y)=J(\ell+y)$ the paired tail identities at $\ell+y$ and $\ell+d_i y$ give
\[
                  K(d_i y)=K(y)/\beta_i \qquad(y>s_i-\ell).       \tag{H}
\]
As in (10) of the multiplicative argument, iteration forces $M=\infty$ and $d_i\to1$. In detail, bounded support contradicts iteration starting with a positive tail, and a subsequence with $d_i\ge1+\epsilon$ contradicts $K(d_i^j y)\to K(y)$ for a fixed large enough $j$ since $K$ vanishes at infinity. For fixed $0<x<y$, taking the floor and ceiling of $\log(y/x)/\log d_i$ gives
\[
 \left|\log(K(x)/K(y))-\frac{\log\beta_i}{\log d_i}\log(y/x)\right|
      \le\log\beta_i
\]
for all large $i$. One strict drop forces the ratio of logs to converge to a positive exponent $\alpha$, hence $K(y)=C y^{-\alpha}$ for every $y>0$.

### A gap below the possible jump sizes

Suppose $B=0$ and $\ell=\inf\operatorname{supp}N>0$. Put $\rho=N((0,\infty))<\infty$ and let $P=N/\rho$ be a probability law. Then $Q=\rho^{-1}\sum_{j\ge0}P^{*j}$. For any $0<r<\ell$, the law of $W_r$ is $P$ by (C). If $P$ is a point mass the profile is
\[
              \Psi_\ell(q)=\frac{1-e^{-\ell q}}{1-e^{-\ell}},     \tag{I}
\]
which we retain for now.

Otherwise take continuity points $\ell<s<\min(2\ell,M)$ of $P$. The straddling identity gives
\[
                \mathcal L(W_s)=P|_{(s,\infty)}+P((0,s])P.        \tag{J}
\]
Indeed the product $Q_n(dv)F(t_n\,dx)/\Phi(1/t_n)$ restricted to $v\le s<v+x$ converges when tested on continuous length functions compactly supported in $(0,\infty)$. There is no boundary mass because $Q(\{s\})=0$ and $(Q*N)(\{s\})=0$ by the renewal expansion and the choice of $s$. In the limit the renewal at zero contributes the first term and the first jump at most $s$ contributes the second, since no two jumps sum to at most $s$. The displayed measure already has total mass one.

Consequently $W_r$ and $W_s$ are both nondegenerate with lower edge $\ell$. If $P(\{\ell\})>0$, (J) strictly reduces the mass at that edge, impossible for two laws related as in (G). Otherwise choose such $s_i\downarrow\ell$, with $r_i=r$. Then $\beta_i=1+P((0,s_i])>1$ tends to one, and (H) forces $J(\ell+y)=C y^{-\alpha}$ for $y>0$, impossible as $N$ is finite.

### Arbitrarily small accessible lengths

It remains to consider $B>0$ or $\inf\operatorname{supp}N=0$. We show that for all sufficiently small positive continuity points $s$ of $Q$, every law in (F) has lower edge zero and is nondegenerate.

If $B>0$, (D) gives $Q(dv)\le dv/B$. Testing the straddling identity on compactly supported continuous functions of $x\in(0,\infty)$, the two boundaries have zero product mass by absolute continuity of $Q$. The positive mass of the limiting length law is
\[
               \Pr(W_s>0)=\int_{[0,s)}J(s-v)Q(dv)
                       \le B^{-1}\int_0^s J(v)\,dv \to0
                       \quad(s\downarrow0).
\]
It is positive at each $s<M$ by (C). Thus the lower edge is zero and the law is nondegenerate for small $s$. If $B=0$ and $\inf\operatorname{supp}N=0$, (D) makes the support of $Q$ all of $[0,\infty)$ by adding arbitrarily small support points of $N$ repeatedly to zero. Choose $x$ in the support of $N$ arbitrarily small in $(0,s)$ and $v\in(s-x,s)$. Small open intervals around $v,x$ lie in the straddling region and have positive product mass in the limit. By vague convergence of both factors, their contribution has positive lower limit, so $W_s$ gives positive mass to arbitrarily small closed neighborhoods of such lengths. Together with (C) this proves the same lower-edge and nondegeneracy conclusions.

We can now take $\ell=0$ in (G). In the drift case $Q$ is atomless and $Q(0)=0$, while $Q(s)>0$ for $s>0$, so pairs as in (H) exist by continuity. In the second case $Q(s)$ is strictly increasing; choose continuity points $s_i\downarrow0$ and continuity points $r_i$ sufficiently close to $s_i$ from below. In each case (H) forces $J(y)=C y^{-\alpha}$ for $y>0$, $0<\alpha<1$ by integrability. The drift case is actually impossible: (G) makes $\Pr(W_s>0)$ constant and positive, in contradiction with its displayed decay. Hence $\Psi(q)=q^\alpha$. Also by (C) and (G) the tail of $Z-z_*$ is exactly a positive constant times $z^{-\alpha}$ for all large $z$. So all stable-power profiles have the same exponent, determined solely by the common $Z$.

## 4. Eliminating the single-jump profiles and oscillations

Our only candidate profiles are $1$, $q$, $q^\alpha$ for at most one $\alpha\in(0,1)$, and (I). The last family could fill an interval of values at $q=2$, so connectedness alone does not suffice. Consider the differentiable bounded function
\[
                f(u)=\Phi(2e^{-u})/\Phi(e^{-u}).
\]
Along any extracted profile at $t_n=e^{u_n}$ the derivatives satisfy
\[
                   f'(u_n)\to -2\Psi'(2)+\Psi(2)\Psi'(1).
\]
Indeed derivative convergence in (B) follows from testing the same probability measures used there against $x e^{-qx}/(1-e^{-x})$, which extends boundedly and continuously at zero and infinity. For (I) the displayed limit is $\ell e^{-\ell}>0$.

If $\liminf_{u\to\infty} f(u)<\limsup_{u\to\infty} f(u)$, pick a level strictly between the two, different from $2^\alpha$ if that candidate exists. There are arbitrarily late crossings of that level from above to below, and choosing the first hit after a time strictly above gives points $u_n\to\infty$ on that level with $f'(u_n)\le0$. Every extracted profile there must be of type (I), contradicting the strictly positive derivative limit. Thus $f$ has a limit. Along any profile it follows for every fixed $q>0$ that $\Psi(2q)/\Psi(q)$ must be constant, by considering $f(u_n-\log q)$. This excludes (I), for which the ratio is $1+e^{-\ell q}$. The remaining profiles are distinguished by their values at two, so compactness gives regular variation of $\Phi$ at zero.

The indices zero and one are impossible by [the endpoint affine obstruction](TOTAL-LIFE.md), which uses the separation of all positive quantile levels at those indices. We must have $0<\alpha<1$. Karamata and the monotone density theorem give the interarrival tail condition, and [the classical joint limit](PROOF.md) gives $D_t/t\Rightarrow W_\alpha$ with a strictly positive density on $(0,\infty)$. Thus $L_t/t,R_t/t$ tend to finite distinct quantiles of $W_\alpha$. Comparing their difference to $(R_t-L_t)/a_t\to y_2-y_1$ gives $a_t/t\to c\in(0,\infty)$, and $(L_t-b_t)/a_t\to y_1$ then gives $b_t/t\to d\in\mathbb R$. This proves necessity. $\square$
