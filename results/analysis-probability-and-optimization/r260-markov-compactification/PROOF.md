# Sampled heat kernels: a Polish Feller realization and the trace defect

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r260.md)

Proposed proof. The review is internal, not peer review or formal verification.

## 1. Statement and conventions

Let $Q_n$ be finite reversible continuous-time generators with full-support stationary probabilities $\pi_n$. Write
$$
 p^n_t(x,y)=\frac{(e^{tQ_n})_{xy}}{\pi_n(y)},\qquad
 G_n(t)=\operatorname{Tr}(e^{tQ_n})
       =\int p^n_t(x,x)\,d\pi_n(x).
$$
Sample $V^n_1,V^n_2,\ldots$ independently from $\pi_n$, and consider the array of functions $t\mapsto p^n_t(V^n_i,V^n_j)$, **including** $i=j$. Assume
$$
 B_a:=\sup_n G_n(a)<\infty\qquad(a>0).
 \tag{1}
$$
This is the positive-time trace bound in [Aldous's original compactification note](https://www.stat.berkeley.edu/~aldous/Talks/MCcompact.pdf), equation (4). See also [his open-problem page](https://www.stat.berkeley.edu/~aldous/Research/OP/compact.html) and the [2018 Feller conjecture, final slide](https://www.stat.berkeley.edu/~aldous/Research/OP/talk_towsner_2018.pdf#page=5). We address existence of a Polish Feller realization on the space of distinguishable states, not the validity of the particular metric suggested there. The distinction between that space and a literal atomless state space is addressed in §6.

**Theorem.** Under (1) the sampled arrays are relatively compact in distribution, for locally uniform convergence of each entry on $0<t<\infty$. Every limit is realized by a Polish space $E$, a full-support probability $\pi$, and symmetric probability densities $p_t(x,y)$ with the following properties.

1. The densities are jointly continuous on $(0,\infty)\times E\times E$, and Chapman–Kolmogorov holds for all points and positive times, including on the diagonal. Independent samples from $\pi$ give the prescribed limiting array.
2. With $P_0(x,\cdot)=\delta_x$, the probability kernels $P_t(x,dy)=p_t(x,y)\pi(dy)$ vary continuously in total variation at positive times and weakly jointly in $(t,x)$ down to time zero. From every point they have a càdlàg strong Markov realization. Thus we get the Feller property on a Polish space in the sense of bounded continuous test functions, even strong Feller for $t>0$. We are not asserting local compactness or a sup-norm $C_0$ theorem.
3. On any further subsequence where the ordered eigenvalues of $-Q_n$ have limits in $[0,\infty]$, the trace has the decomposition
$$
 \lim_n G_n(t)=\int p_t(x,x)\,d\pi(x)+
        \sum_{\lambda<\infty} d_\lambda e^{-\lambda t},\qquad t>0 .
 \tag{2}
$$
Here $d_\lambda$ are nonnegative **integers**, at most the multiplicities of the finite limiting rates. The defect vanishes at all positive times if and only if the sampled diagonal at one positive time is uniformly integrable along that subsequence.

There are two qualifications. First, the space in the theorem separates states distinguishable at positive times. If this space has atoms, one cannot in general insist on stochastic continuity on a literal atomless copy of $([0,1],\mathrm{Leb})$. Second, a finite normalization $G_n(1)=2$ need not persist in a weak array limit. We give explicit examples in §6. These issues matter when comparing to [Towsner, *Limits of sequences of Markov chains*, EJP 20 (2015), paper 77](https://doi.org/10.1214/EJP.v20-4188), [preprint v3](https://arxiv.org/abs/1404.3815v3). The spectral method and sampling question are not new; the proof below controls lost norms and constructs an everywhere-defined topological version, without using a normalized-limit theorem.

## 2. Spectral sampling

Write $0=\lambda_{n,1}\le\lambda_{n,2}\le\cdots$ for the rates, padding with infinity if necessary. Choose a real orthonormal eigenbasis $u_{n,j}$ in $L^2(\pi_n)$, starting with 1; take padded coordinates zero. Then
$$
 p^n_t(x,y)=\sum_j e^{-\lambda_{n,j}t}u_{n,j}(x)u_{n,j}(y).
$$
Extract a subsequence so that $\lambda_{n,j}\to\lambda_j$ for every $j$ and the law of the coordinate vector $(u_{n,j}(V^n_1))_j$ converges in the countable product of real lines. Tightness follows from the second-moment bound 1 in every coordinate, choosing a compact interval for each with summable error probabilities. Pass to the marginal on the set $J$ of finite limiting rates; denote this probability by $\nu$ and the coordinate functions by $u_j$. The first is 1 almost surely. For each finitely supported real vector $b$,
$$
 \int\left|\sum_j b_j u_j\right|^2\,d\nu\le \|b\|_2^2
 \tag{3}
$$
by lower semicontinuity. Equality is **not** assumed. In particular $T b=\sum_j b_j u_j$ defines a contraction from $\ell^2(J)$ to $L^2(\nu)$. Put $M=T^*T$, so $0\le M\le I$.

For every $a>0$ the spectral tails satisfy
$$
 \sum_{j>k}e^{-a\lambda_{n,j}}\le
   \frac{B_{a/2}^2}{k+1}
 \tag{4}
$$
by taking out the largest remaining factor $e^{-a\lambda_{n,j}/2}$. The same bound holds in the limit. In particular each finite rate has finite multiplicity. For the sampled kernel entries the expected supremum of the absolute tail over $t\ge a$ is bounded by the same number, even on the diagonal, by Cauchy–Schwarz. This also holds for the limiting series by (3). Fixed finite partial sums converge in distribution locally uniformly, jointly with the sampled feature coordinates, with infinite limiting rates contributing zero. Approximation by (4) proves convergence of finite sampled matrices in this topology to the series
$$
 p_t(x,y)=\sum_{j\in J} e^{-\lambda_j t}u_j(x)u_j(y)
 \tag{5}
$$
sampled at iid $\nu$-points. This gives convergence in the countable product as well, by coordinatewise tightness. Along the same subsequence $G_n(t)\to\sum_{j\in J}e^{-t\lambda_j}$.

For $\nu$-almost every $x$ we have $\sum_j e^{-a\lambda_j}u_j(x)^2<\infty$ simultaneously for all $a>0$ by first using rational $a$. Hence (5) is locally uniformly absolutely convergent at all pairs of such points. The resulting kernels are nonnegative almost everywhere for every fixed positive time, by the sampling convergence. They have row mass one: the coordinate means converge by uniform integrability of the individual coordinates, so all but the first have mean zero, and $p_t(x,\cdot)=T v_t(x)$ in $L^2(\nu)$ for
$$
 v_t(x)=(e^{-t\lambda_j}u_j(x))_{j\in J}.
$$
The mean-zero assertion uses that every $j\in J$ is eventually unpadded. We have $\mathbb E[p^n_t(V^n_1,V^n_2)^2]=G_n(2t)\le B_{2t}$ for independent samples.

## 3. Recovering the semigroup and classifying lost modes

For fixed $s,t>0$ and bounded continuous $\varphi$ of two sampled coordinate vectors, the finite chains satisfy
$$
 \mathbb E[\varphi(X,Y)p^n_{s+t}(X,Y)]
 =
 \mathbb E[\varphi(X,Y)p^n_s(X,Z)p^n_t(Z,Y)] ,
 \tag{6}
$$
where $X,Y,Z$ denote independent states and $\varphi$ is evaluated on their features. The left side passes to the limit by the preceding $L^2$ bound. On the right truncate both nonnegative factors at $L$. The expected product error before multiplication by $\varphi$ is at most $(B_{2s}+B_{2t})/L$: bound it by the sum of each removed tail times the other untruncated factor, integrate out the other endpoint using stochasticity, and use the square bounds. The same argument applies to the limiting kernels by lower semicontinuity and the row identity. Thus (6) passes to the limit. Since continuous bounded tests determine finite measures on the product, Chapman–Kolmogorov holds off the sampled diagonal, that is, for $\nu\otimes\nu$-almost every pair. No convergence of products at a repeated endpoint was used.

Now take $s=t$. Comparing (5) with this identity yields
$$
 \langle v_t(x),(I-M)v_t(y)\rangle=0
 \quad\text{for }\nu\otimes\nu\text{-almost every }(x,y).
$$
The random vector $Z=(I-M)^{1/2}v_t(X)$ has finite second moment. For an independent copy $Z'$,
$$
 0=\mathbb E\langle Z,Z'\rangle^2
 =\sum_{j,k}(\mathbb E Z_j Z_k)^2,
$$
by finite-coordinate approximation in $L^2$ of the inner product. Thus $Z=0$ almost surely. Write $D_t=\operatorname{diag}(e^{-t\lambda_j})$. Integrating $(I-M)v_t(x)=0$ against any $L^2$ test gives
$$
 (I-M)D_t T^*=0 .
$$
Letting $t\downarrow0$ and multiplying by $T$ gives $M^2=M$. Further, $(I-M)D_t M=0$, so $M$ commutes with $D_t$ by self-adjointness. This proves that $M$ is an orthogonal projection which splits into finite blocks of equal rate.

Rotate the coordinates orthogonally within each equal-rate block to diagonalize $M$, keeping the constant function first. The zero-eigenvalue coordinates of $M$ vanish $\nu$-almost surely. Delete them; denote the remaining coordinates by $\phi_j$ with their corresponding rates $\lambda_j$, now indexed just by the survivors. The sampled series (5) is unchanged, also at coinciding samples. The survivors are orthonormal, and no information in the original coordinates is lost modulo null sets. Their series now has Chapman–Kolmogorov also on the diagonal by orthonormality. Integration of that diagonal proves (2), with $d_\lambda$ the number of deleted coordinates in the block. The distributional convergence of the nonnegative diagonals and the criterion that convergence of their means is equivalent to uniform integrability give the final assertion of (2), since all defect terms are nonnegative.

For completeness the $\phi_j$ span $L^2(\nu)$. The series operators $P_t$ are Markov and converge strongly as $t\downarrow0$ to the orthogonal projection $\Pi$ onto the closed span. Thus $\Pi$ is positive, preserves constants and integrals, and its range is a vector lattice: if $\Pi f=f$ then $\Pi|f|\ge|f|$ and equality follows by integration. A closed vector lattice containing constants and the coordinates contains indicators of their finite-dimensional rectangles, by truncation, minimum and $L^2$ limits. These generate all measurable sets modulo null sets, proving the claim. Consequently $P_t$ is strongly continuous on $L^2$ down to zero.

## 4. Building the topology by excessive coordinates

The remaining work applies to any symmetric Markov semigroup with an orthonormal spectral basis as above and $\sum_j e^{-t\lambda_j}<\infty$ for all $t>0$. We use extra coordinates to control both spectral tails and the behavior at time zero. All Hilbert space statements initially refer to the measure space just constructed.

Let $\mathcal V$ be the Hilbert space with norm
$$
 \|f\|_{\mathcal V}^2
   =\sum_j(1+\lambda_j)|\langle f,\phi_j\rangle|^2
   =\|f\|_2^2+\lim_{t\downarrow0}\frac{\langle f-P_t f,f\rangle}{t}.
$$
The second term before taking the limit is $(2t)^{-1}\iint(f(x)-f(y))^2 p_t(x,y)\,d\nu(x)d\nu(y)$. Thus absolute value does not increase this norm; Lipschitz compositions vanishing at zero preserve $\mathcal V$. Finite spectral sums are dense in it.

**Majorants.** For any $f\in\mathcal V$ there is $g\in\mathcal V$ with
$$
 g\ge |f|,\qquad \|g\|_{\mathcal V}\le\|f\|_{\mathcal V},\qquad
 e^{-t}P_tg\le g\quad(t>0)
 \tag{7}
$$
as almost-everywhere inequalities. Indeed minimize the $\mathcal V$-norm over the nonempty closed convex set of such majorants of $|f|$ (imposing just $g\ge|f|$). The minimizer satisfies $\langle g,v\rangle_{\mathcal V}\ge0$ for all nonnegative $v\in\mathcal V$. Use $v=\int_0^t e^{-s}P_s h\,ds$ for $0\le h\in L^2$. Its spectral coefficients are those of $h$ multiplied by $(1-e^{-(1+\lambda_j)t})/(1+\lambda_j)$, so $v\in\mathcal V$ and the pairing is $\langle g-e^{-t}P_tg,h\rangle$. This proves (7). We call such a $g$ 1-excessive.

Choose weights $w_j>0$ with
$$
 \sum_j w_j\sqrt{1+\lambda_j}<\infty,\qquad
 e^{-a\lambda_j}/w_j^2\longrightarrow0\quad(a>0)
 \tag{8}
$$
when the basis is infinite. For example sum $2^{-\ell}e^{-\lambda_j/\ell}/C_\ell$ over positive integers $\ell$ with $C_\ell=1+\sum_j e^{-\lambda_j/\ell}\sqrt{1+\lambda_j}$. Each constant is finite by the trace bound at time $1/(2\ell)$, and for the second assertion take a term with $2/\ell<a$. Then $\sum_j w_j|\phi_j|\in\mathcal V$.

Enumerate the test functions $\arctan\phi_j$ and $(\arctan\phi_j)^2$ as $f_r$, with a finite list allowed. They belong to $\mathcal V$. For each $r,k\ge1$ choose finite spectral sums $h_{r,k}$ approximating $f_r$ in $\mathcal V$ within $2^{-r-2k}$. Use (7) to choose a nonnegative 1-excessive $g_0\in\mathcal V$ dominating
$$
 \sum_j w_j|\phi_j|+\sum_{r,k}2^k|f_r-h_{r,k}|.
$$
The series converges in $\mathcal V$ by the norm bounds. Inductively choose finite spectral sums $b_{m,k}$ approximating $g_m$ within $2^{-2k}$ in $\mathcal V$, and a nonnegative 1-excessive $g_{m+1}\in\mathcal V$ dominating $\sum_k 2^k|g_m-b_{m,k}|$.

Push forward $\nu$ by the countable real coordinates
$$
 x\mapsto\big((\phi_j(x))_j,(g_m(x))_{m\ge0}\big)
$$
using measurable representatives. Let $E$ be the closed support in the product of real lines, and $\pi$ the resulting probability on $E$. It is a Polish space with a full-support measure. Reuse the symbols for the coordinate functions there. The $\phi_j$ remain a complete orthonormal basis: pullback is an isometry whose range contains the original basis. By continuity of finite-coordinate expressions, on **all** of $E$ we have
$$
 \sum_j w_j|\phi_j|\le g_0,\qquad
 |f_r-h_{r,k}|\le2^{-k}g_0,\qquad
 |g_m-b_{m,k}|\le 2^{-k}g_{m+1}.
 \tag{9}
$$
For the first bound use finite partial sums. In particular points with the same spectral coordinates have the same $g_m$ by passage to the limit in the last bounds.

For $t>0$ define $p_t$ on $E^2$ by the surviving spectral series. For $t\ge a>0$ its absolute tail beyond $N$ is bounded by
$$
 g_0(x)g_0(y)\sup_{j>N}\frac{e^{-a\lambda_j}}{w_j^2}.
$$
By (8)–(9) the series is jointly continuous for positive times and the rows vary continuously in $L^2(\pi)$, since $g_0\in L^2$. The full-support property extends nonnegativity from almost every pair to every pair. Orthonormality and the constant coordinate give row mass one and Chapman–Kolmogorov for every pair and all times. We have the required array law, and positive-time total variation continuity. For every $m$ and $t>0$,
$$
 P_tg_m(x)\le e^t g_m(x)
 \tag{10}
$$
holds everywhere, by (7), the row continuity and full support. Likewise $P_t\phi_j=e^{-t\lambda_j}\phi_j$ holds pointwise.

Suppose $x_n\to x$ in $E$ and $t_n\downarrow0$, and draw $Y_n$ from $P_{t_n}(x_n,\cdot)$. Equations (9)–(10) show
$$
 |P_{t_n} f_r(x_n)-P_{t_n} h_{r,k}(x_n)|
       \le 2^{-k} e^{t_n} g_0(x_n).
$$
For fixed $k$ the second term converges to $h_{r,k}(x)$ by the finite spectral formula. Letting $k\to\infty$ gives convergence of both the first and second moments of $\arctan\phi_j(Y_n)$ to the corresponding powers of $\arctan\phi_j(x)$. Thus $\phi_j(Y_n)\to\phi_j(x)$ in probability. For each fixed $m,k$, $b_{m,k}(Y_n)\to b_{m,k}(x)$ in probability while
$$
 \mathbb E |g_m(Y_n)-b_{m,k}(Y_n)|\le 2^{-k}e^{t_n} g_{m+1}(x_n).
$$
Hence $g_m(Y_n)\to g_m(x)$ in probability too. This proves convergence in the product topology to the point $x$, i.e. weak continuity at time zero. The same proof works for arbitrary sequences of positive times tending to zero, and $P_0$ is the identity.

## 5. Càdlàg realization from every state

For any $x\in E$ construct the Markov law on nonnegative rational times from the kernels, starting at $x$. Along these times,
$$
 e^{\lambda_j t}\phi_j(X_t)\ \text{is a martingale},\qquad
 e^{-t}g_m(X_t)\ \text{is a nonnegative supermartingale}.
$$
Integrability follows from the $L^2$ rows at positive times, and the assertions follow from the eigenfunction identities and (10). On every finite rational horizon these processes almost surely have finite one-sided limits along the rational set. Indeed use the usual upcrossing bounds on increasingly fine finite sets exhausting that set, and maximal bounds for nonnegative supermartingales and for martingales closed by their terminal values. A countable intersection handles all coordinates and integer horizons.

At every rational time the right limit agrees almost surely with the given value, since weak continuity at zero and the Markov property give convergence in probability from the right conditional on the present state. Taking right limits yields a càdlàg process in $E$: coordinatewise one-sided limits belong to $E$ by closedness and imply the same limits in the countable product metric. Its finite-dimensional laws at arbitrary real times are the prescribed ones. For instance approximate times from above by rationals and pass to bounded continuous tests; the kernel laws converge jointly in time and starting point, hence the finite iterated integrals converge by successive weak convergence. For the latter step one may couple converging marginal laws to converge almost surely in the Polish space and apply bounded convergence to the continuous kernel integrals.

Finally the Markov property extends to the right-continuous completed natural filtration by approximating the conditioning time from above, using càdlàg paths and joint continuity of $P_t f$ for bounded continuous $f$. Approximate a bounded stopping time from above by finite-valued dyadic stopping times. The identity
$$
 \mathbb E_x[1_H f(X_{\tau+t})]=
 \mathbb E_x[1_H P_t f(X_\tau)],\qquad H\in\mathcal F_\tau ,
$$
passes to the limit by the same argument. A monotone-class argument and localization give the strong Markov property at all finite stopping times. This proves the realization claim.

## 6. Which qualifications are essential?

### The literal atomless space

For $t>0$, Chapman–Kolmogorov and symmetry give
$$
 \|p_t(x,\cdot)-p_t(y,\cdot)\|_2^2
  =p_{2t}(x,x)+p_{2t}(y,y)-2p_{2t}(x,y).
 \tag{11}
$$
Under stochastic continuity at zero, simultaneous vanishing for $t=1/k$, $k\ge1$, forces $x=y$: the equal row measures converge to the corresponding point masses. Hence the probability of equality of two sampled states is determined by the array itself. It is the sum of squared atom masses. In particular no atomless model with stochastic continuity and the stated density identities can represent an atomic such limit. If these identities hold only almost everywhere, the same test works provided the diagonal identity also holds for almost every sampled state, as in the definition of a pseudofinite chain.

When $\pi$ is atomless, one can transport the topology and kernels to $([0,1],\mathrm{Leb})$ by a Borel probability isomorphism (using standardness; extend an isomorphism of conull sets by matching uncountable Borel null complements if necessary). If one wants only positive-time Feller continuity on an atomless space, even with atoms in $\pi$, take $E\times[0,1]$ with product measure and density $p_t((x,u),(y,v))=p_t(x,y)$. This is an atomless standard probability space with the same sampled array and continuous positive-time kernels, but it does not retain continuity at time zero within duplicated fibers. These distinctions explain why the separated state space in the theorem is important.

### Normalization can disappear

For $n\ge4$ take uniform measure on $n$ states, with a bulk of $n-2$ states and two singleton blocks. Let $U$ average over all states and $H$ average within these three blocks. Define
$$
 Q_n=c_n(U-I)+n(H-I),\qquad
 c_n=\log(2+(n-3)e^{-n}).
$$
These are irreducible symmetric generators. The projections $U,H-U,I-H$ are orthogonal with ranks $1,2,n-3$. Hence
$$
 e^{tQ_n}=U+e^{-c_nt}(H-U)+e^{-(n+c_n)t}(I-H),
 \qquad G_n(t)=1+2e^{-c_nt}+(n-3)e^{-(n+c_n)t}.
$$
Thus $G_n(1)=2$ exactly, (1) holds, and $G_n(t)\to1+2e^{-(\log2)t}$. Nevertheless for every pair of bulk states, including equal ones, $p^n_t(x,y)\to1$ uniformly on compact positive-time intervals. Indeed the middle term in the density has coefficient $n/(n-2)-1$, and the final one is bounded absolutely by $n e^{-nt}$. Every fixed iid sample is entirely in the bulk with probability tending to one. The limiting array is therefore identically one. Its only stochastically continuous separated realization has one state by (11), and its trace is one. Both rates $\log2$ are lost. For example the unit eigenvector $\sqrt{n/2}(\mathbf1_{\{a\}}-\mathbf1_{\{b\}})$ on the singletons converges in law to zero at a stationary sample.

In [Towsner's 2015 preprint version](https://arxiv.org/pdf/1404.3815#page=3), Definitions 2.4–2.6 and 2.15 specify the finite trace normalization, boundedness and normalized limiting objects. The example rules out any reading of Theorem 3.4 in which ordinary weak convergence of the arrays **alone** ensures a normalized pseudofinite limit. If convergence there presupposes a limit satisfying the density-array axioms, normality is already part of that hypothesis; the example then shows why that hypothesis cannot be omitted when asserting compactness. In particular one cannot infer preservation of all eigenfunction norms as in the argument immediately after Lemma 5.3 from finite orthonormality and bounded $L^2$ norms alone. The extra uniform integrability in (2) is necessary and sufficient for preservation of the time-one trace. The topological construction does not use this preservation.

### The atom obstruction does not require trace loss

For $n=3m$ with $m\ge2$ use the same $U,c_n,Q_n$ and block averaging rule $H$ as above, now with **three equal blocks** of size $m$. The three projection ranks are unchanged, so $G_n(1)=2$ and the same trace limit holds. The sampled density is
$$
1+e^{-c_n t}(3\mathbf1_{\rm same\ block}-1)
 +e^{-(n+c_n)t}(n\mathbf1_{\rm same\ state}-3\mathbf1_{\rm same\ block}).
$$
The final term vanishes uniformly away from zero. Thus the sampled limit is the uniform three-state refresh chain of rate $\log 2$, with time-one trace 2. The row-coincidence test (11) has probability $1/3$ for two independent samples. Duplicating these states on atomless fibers preserves the positive-time array but cannot retain stochastic continuity at zero on such a space.

### Non-cutoff alone need not imply (1)

For clarity, the trace cutoff convention in the original note is divergence to infinity for $t<1$ and convergence to one for $t>1$ after normalizing $G_n(1)=2$. The negation of this pair of statements is weaker than a subsequential bound (1). For example take a product of the uniform three-state refresh chain at rate $b_m$ and the uniform $m$-state refresh chain at rate $2\log m$, with independent clocks. Its trace is
$$
 G_m(t)=(1+2e^{-b_m t})(1+(m-1)m^{-2t}).
$$
Choose $b_m$ by $G_m(1)=2$, giving $b_m\to\log2$. The traces diverge at each $t<1/2$ but converge to $1+2e^{-(\log2)t}>1$ at every $t>1/2$. This is not the stated cutoff and admits no subsequence satisfying (1). Indeed every diagonal density equals the trace by transitivity, so ordinary finite-valued sampled convergence on all positive times also fails. The theorem uses the actual trace bound, not a purported dichotomy for arbitrary normalized sequences.

The [converse and identification companion](CONVERSE.md) realizes all permissible lost-rate multisets by irreducible uniform finite chains and proves uniqueness up to measure-preserving Borel isomorphism on conull subsets for separated realizations.

## December 15 companion

[General Measures](GENERAL-MEASURES.md) · [Paths](PATHS.md) · [No Compact](NO-COMPACT.md)

Canonical Polish Feller realization for a given symmetric measurable heat-kernel semigroup with positive-time strong L¹ continuity, together with càdlàg quasi-left-continuous paths in that very row topology and a normalized uniformly stationary array limit that has no compact Feller realization even after freely relabeling points. Attach to R260. Copy this source PROOF.md as ROW-SEMIGROUP.md; do not overwrite R260 PROOF.md. Rewrite PATHS/NO-COMPACT references to ROW-SEMIGROUP.md. Existing R260 already proves Polish Feller + càdlàg for sampled limits and trace defects. New scope is the direct arbitrary L¹ kernel regime, quasi-left continuity/topology compatibility, and no compact relabeling—not the older atomless-label obstruction on its own.
