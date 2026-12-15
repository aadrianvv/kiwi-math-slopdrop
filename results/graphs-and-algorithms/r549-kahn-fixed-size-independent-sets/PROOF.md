# Independent sets of each size in regular graphs: a residual-state argument

**Research manuscript.** This elementary proof has no computational dependency.

**Theorem.** Let $d\ge1$ and $2d\mid n$. Every simple $d$-regular graph $G$ on $n$ vertices satisfies
\[
 \sum_{t\ge0} i_t(G) z^t\ \preceq\ \left(2(1+z)^d-1\right)^{n/(2d)} ,
\]
where $i_t$ counts independent sets of size $t$, and $\preceq$ denotes coefficientwise comparison. Equality of the polynomials is attained by the disjoint union of $n/(2d)$ copies of $K_{d,d}$.

This is Kahn's fixed-size independent-set conjecture as stated in [Carroll, Galvin and Tetali, Conjecture 1.5](https://academicweb.nd.edu/~dgalvin1/pdf/journal/matchings_indsets_J.pdf#page=3) and [Davies, Jenssen and Perkins, Conjecture 1](https://arxiv.org/pdf/2004.06695v2#page=1). The latter's Theorem 3 proves the claim for sufficiently large $n$ as a function of $d$. Here there is no size cutoff beyond $2d\mid n$. This addresses independent sets, not the separate Upper Matching Conjecture.

## 1. Exposing an independent set

Write $F_S$ for the independence polynomial of the vertices still available after choosing an independent set $S$: these are the vertices in $R=V(G)\setminus(S\cup N(S))$. Put
\[
 m=n/2-|S|,\qquad r=|R|,\qquad x=r-m=n/2-|N(S)|.
\]
Every independent set has at least as many neighbors as vertices, by counting its incident edges. Thus $0\le m$, $-m\le x\le m$, and $\deg F_S\le m$. For $v\in R$ let $\ell_v$ be its degree inside $R$. Passing to $S\cup\{v\}$ changes $(m,x)$ to $(m-1,x-\ell_v)$.

Two relations drive the proof:
\[
 F'_S=\sum_{v\in R} F_{S\cup\{v\}},\qquad
 \sum_{v\in R}\ell_v = 2dx+2e(G[N(S)])\ \ge\ 2dx.
 \tag{1}
\]
The first marks one selected vertex in an extension. For the second, all $d|S|$ edges out of $S$ go to $N(S)$, so the edges between $N(S)$ and $R$ number $d|N(S)|-d|S|-2e(G[N(S)])$. Subtract this from $dr$.

Use the polynomials $u=1+z$ and $B=2u^d-1$. For $0\le jd\le m$ define
\[
 P_{m,j}=u^{m-jd}B^j,\qquad
 Q_{m,j}=P_{m,j}-P_{m,j-1}=u^{m-jd}B^{j-1}(u^d-1)\quad(j\ge1).
\]
At the lattice state $x=jd$, $P_{m,j}$ is the polynomial for $j$ untouched complete bipartite blocks together with $m-jd$ available isolates.

## 2. The envelope

At $x\le0$ simply use $F_S\preceq u^{m+x}$. For $m\ge d$, $0\le x\le m$ we claim $F_S\preceq H_m(x)$, defined as follows:

* At every $x=jd\le m$ take $H_m(jd)=P_{m,j}$. Interpolate linearly between successive lattice points.
* On the final short interval $jd<x\le m<(j+1)d$, put
\[
 H_m(x)=P_{m,j}+\frac{2(x-jd)}d\,Q_{m,j}.
 \tag{2}
\]
Here $j=\lfloor m/d\rfloor\ge1$. This choice is needed when the number of remaining slots is not a multiple of $d$.

For each coefficient the envelope is nondecreasing and convex. In fact, suppressing the first subscript when fixed, $Q_j\succeq0$ and
\[
 Q_j\preceq Q_{j+1}\preceq 2Q_j \quad(1\le j,\ (j+1)d\le m).
 \tag{3}
\]
Subtracting $Q_j$ from $Q_{j+1}$ gives $u^{m-(j+1)d}B^{j-1}(u^d-1)^2$. Subtracting $Q_{j+1}$ from $2Q_j$ gives $u^{m-(j+1)d}B^{j-1}(u^d-1)$. Both have nonnegative coefficients. Also
\[
 P_{m,j}-2Q_{m,j}=u^{m-jd} B^{j-1}\succeq0\qquad(j\ge1).
 \tag{4}
\]

For use at negative arguments, extend $H_m$ linearly from $0$ down to $-d$ with slope $Q_{m,1}/d$. It then joins $u^{m-d}$ to $u^m$ and dominates $u^{m+x}$ at every integer $x$ there: for each $t$, $\binom{a}{t}$ is convex in nonnegative integer $a$ by its second differences. This extension preserves coefficientwise monotonicity and convexity.

## 3. Base range $m\le d$

For $1\le m\le d$ and all $1\le t\le m$ we have
\[
 [z^t]F_S\le \frac{r}{m}\binom mt .
 \tag{5}
\]
If $r\le m$ this follows from $\binom rt\le(r/m)\binom mt$. The case $t=1$ is equality. For $r>m$ and $t\ge2$, induct on $m$. The mean of $\ell_v$ is at least $2dx/r\ge x$ because $r\le2m\le2d$. Thus the average number $r-1-\ell_v$ of available vertices in a child state is at most $m-1$. The induction hypothesis at the child states and (1) give
\[
 t[z^t]F_S\le \binom{m-1}{t-1}\sum_{v\in R}\frac{r-1-\ell_v}{m-1}
 \le r\binom{m-1}{t-1}.
\]
This proves (5), and at $m=d$ it is exactly the claimed bound at $x\ge0$ because $H_d(x)=u^d+(x/d)(u^d-1)$. The constant coefficient is always one; $m=0$ is trivial.

## 4. The one-step inequality

Let $m>d$ and assume the envelope bound for $m-1$. It suffices to consider $0\le x\le m$. Because $0\le\ell_v\le d$, the possible child arguments lie in $[x-d,x]$. For $x\le m-1$, apply the chord inequality to each coefficient of $H_{m-1}$ on that interval, including the linear extension on $[-d,0]$. Using (1) and monotonicity gives
\[
 F'_S \preceq (m-x)H_{m-1}(x)+2xH_{m-1}(x-d).
 \tag{6}
\]
Indeed the total weight on the lower endpoint is $\sum_v\ell_v/d\ge2x$, and $r=m+x$. When $x=m$, (1) forces every $\ell_v=d$, so (6) still holds with its first term omitted. No value at $x=m$ is needed from the child envelope.

We show that the right side of (6) is at most $H'_m(x)$, where the prime always differentiates in $z$. The constant terms of $F_S$ and $H_m(x)$ are one, so this suffices.

### First interval

For $0\le x\le d$ both child values are on the same extended line of slope $Q_{m-1,1}/d$. Substitute $H_m(x)=u^m+(x/d)(u^m-u^{m-d})$ in (6). The difference of $H'_m(x)$ and its proposed lower bound on the right of (6) is
\[
 \frac{x(d-x)}{d}\,Q_{m-1,1}\succeq0.
\]

### Later intervals

Write $x=jd+y$ with $j\ge1$, $0\le y\le d$, and $b=m-jd\ge1$. At a positive lattice point one can take the interval to its left. In particular these choices cover all remaining integer $x$. Put
\[
 A=P_{m-1,j},\qquad C=P_{m-1,j-1},\qquad Q=A-C.
\]
We have $H_{m-1}(x-d)=C+(y/d)Q$. Write $H_{m-1}(x)=A+yT$ when its coefficient $m-x$ in (6) is nonzero. If $b>d$, then $T=Q_{m-1,j+1}/d$; if $b\le d$, then $T=2Q/d$. When $x=m$ take the latter value of $T$ as a purely formal placeholder in the term multiplied by zero.

Write $H_m(x)=P_{m,j}+yV$. Since $P'_{m,j}=bA+2jd C$, the difference between $H'_m(x)$ and the right side of (6) is
\[
 y\bigl[A-2C+V'-(b-y)T-2(j+y/d)Q\bigr].
 \tag{7}
\]

**Full interval, $b\ge d$.** Here $V=Q_{m,j+1}/d$. Differentiating its explicit product gives
\[
 V'= A+2jQ+(b-d)T.
\]
When $b=d$ the last term is zero, even though the child uses the short-interval slope. Formula (7) becomes
\[
 y(d-y)(2Q/d-T)\succeq0
\]
by (3) or by $T=2Q/d$.

**Short interval, $1\le b<d$.** Now $V=2Q_{m,j}/d$ and $T=2Q/d$. Its derivative is
\[
 V'=2bQ/d+4(j-1)Q_{m-1,j-1}+2C,
\]
where the middle term is omitted for $j=1$. Substitution into (7) yields
\[
 y\bigl[A-2jQ+4(j-1)Q_{m-1,j-1}\bigr]
 \succeq y(A-2Q)\succeq0.
\]
The first comparison uses (3) for $j>1$ and is equality when $j=1$. The last is (4).

This finishes the induction. At $S=\varnothing$ one has $m=x=n/2$, a lattice point because $2d\mid n$. The resulting envelope is $P_{n/2,n/(2d)}=B^{n/(2d)}$, proving the theorem.


## Comparison with prior work

[Kahn’s 2001 paper](https://doi.org/10.1017/S0963548301004631) established the total-count bound in the bipartite case, and [Zhao](https://web.mit.edu/yufeiz/www/papers/indep_reg.pdf) extended the bound to all regular graphs, including the generating function at every positive fugacity. Pointwise comparison of generating functions does not give coefficientwise comparison. [Alexander and Mink, Theorem 1.9](https://arxiv.org/html/1308.3242v2) handle small set sizes, including size four for triangle-free graphs. [Watanabe](https://arxiv.org/abs/2610.14892) treats prescribed counts on fibers of bipartite covers under structural restrictions; that does not imply a coefficientwise bound for every regular graph. The present proof uses only residual degree counting and a coefficientwise convex envelope.

## Equality and a finite replay

The [rigidity companion](RIGIDITY.md) gives equality at every set size, with strictness for every nonextremal graph at sizes $4\le t\le n/2$, and explicit deficits in terms of local witnesses. Run `python3 check.py` from this folder for an optional exact replay of the envelope comparisons and selected small graph families. The analytic proof does not rely on those finite tests.

The [edge-budget companion](EDGE-BUDGET.md) extends the same envelope to graphs with maximum degree at most $d$. It gives exact coefficientwise extremizers at edge budgets $kd^2$ and a sharp endpoint at budgets $da$. Its optional finite replay is `python3 check_edge_budget.py`.
