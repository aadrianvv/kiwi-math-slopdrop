# A collective first-hit gap in the equality fork

This is a reduction for the **strict improvement / equality** question, not a proof of the general $1/3$–$2/3$ conjecture. The distinction matters: [Hexagon 2612.02085v2](https://www.stevenheilman.org/~heilman/papers/one_third_two_third.pdf#page=1), a proposed computer-assisted proof of the inclusive conjecture, uses a strict counterexample hypothesis in the last step of its Appendix B, p.68. It explicitly leaves the case of just one child at equality. Our statement below applies directly to that fork, without relying on the rest of its computer-assisted proof. The new comparison is between **sets**; only under the stated conditions do we get an actual pair.

Let $\prec$ denote the order in a finite poset $P$, $D_v$ the strict predecessor set, and $\triangleleft$ the order in a uniformly random linear extension. Suppose the only minima are $x,y$, and $z$ is the unique point with $D_z=\{x\}$. Assume
\[
 \Pr(y\triangleleft x),\ \Pr(z\triangleleft y)\le 1/3+\epsilon .
\]
Use either $\epsilon=0$ without further assumptions, or $0\le\epsilon\le10^{-8}$ assuming that $y$ and all points with predecessor set $\{y\},\{x,y\}$ or $\{x,z\}$ have mean rank at most 100.

Write $T=P\setminus\{x,y,z\}$ and put
\[
 A=\{v\in T:z\not\prec v\},\qquad B=\{v\in T:y\not\prec v\}.
\]

**Proposition.** Either $P$ begins with the ordinal summand $\{x\prec z\}\sqcup\{y\}$, or $A,B$ are nonempty disjoint downsets of $T$, and in a random extension of $P$,
\[
  1/3+0.0007 < \Pr(\text{first }A\triangleleft\text{first }B)
                   <2/3-0.0007.                                  \tag{1}
\]
In particular, if both downsets have unique minimal points, those two points give the strict comparison (1). If just one has a unique minimal point $b$, and there is no pair with both orientation probabilities $>1/3+\epsilon$, then $b$ must precede **every** member of the other downset with probability at least $2/3-\epsilon$ in each comparison. Thus if even one member of the other downset is earlier in the majority order, a strict pair exists. The minimal points of $A,B$ are exactly the points with $D_v=\{x,y\},\{x,z\}$ respectively.

## 1. The fork measure

The starts $y,\ xy,\ xz$ partition all extensions. The first and third probabilities are at most $1/3+\epsilon$ by hypothesis, the second at most the first by interchange. Thus each probability is at least $1/3-2\epsilon$, and starting with y but not yx has probability at most $3\epsilon$. There is no $v$ with $D_v=\{y\}$: otherwise yv could start an extension, impossible at $\epsilon=0$. In the quantitative version at least half the extensions have both these ranks at most 400 by Markov's inequality. The order outside yv and both ranks determine the extension, so the probability of yv is at least $1/(2\cdot400^2)>3\epsilon$. Thus y and x starting in either order account for two of the three classes.

Every $v\in T$ is above both $x,y$ or above $z$ (possibly both alternatives). This follows by taking a minimal point of $T$ below or equal to $v$: neither a new minimum nor either sole predecessor x or y is possible. Hence A and B are disjoint downsets as claimed, with the specified minimal points.

For an extension of T let U and V denote the lengths of its initial runs in A and B, with expectations $u,v$ in the uniform law of T. For a fixed such extension there are $1+U$ ways to start yx and insert z, the same number starting xy, and $1+V$ ways to start xz and insert y. Thus
\[
 q=e(P)/e(T)=3+2u+v,\qquad
       \Pr_P(xy)=(1+u)/q,\quad\Pr_P(xz)=(1+v)/q .                  \tag{2}
\]

For any downset C of T and $p_C=\Pr_T(\text{start in }C)$, the expected length of the initial C-run lies in $[p_C,p_C/(1-p_C)]$, allowing infinity. Indeed, while this run continues, each original minimal point outside C remains minimal and its probability to be next does not decrease. The latter fact follows by deleting one other minimal point at a time: for different minima $a,b$ of R,
\[
 e(R)e(R-\{a,b\})\ \ge\ e(R-a)e(R-b).
\]
In the exponential spacing representation of $R-\{a,b\}$ the insertion lengths for a and b are increasing functions (the first successor time, or ceiling), and integrating their product counts both insertions. Apply FKG as in [the prefix proof, §2.1](https://www.stevenheilman.org/~heilman/papers/one_third_two_third.pdf#page=4). The distribution used here, also below, has density proportional to $e^{-R_0}$ on ordered coordinates $0\le Z_i\le R_0$, with ceiling $R_0$ integrated too: every extension cone has integral one, with independent exponential gaps of mean one. The order constraints are closed under coordinatewise minima and maxima. This proves the run estimate by a geometric tail.

Since $p_A+p_B\le1$, at least one of $u,v$ is at most one. By (2), $q\le2/(1/3-2\epsilon)<7$ and $|u-v|\le21\epsilon$. If either downset is nonempty, a minimal member $a$ of it has $\Pr_T(a\text{ first})>0$. In the quantitative setting this probability is at least $1/1400$: conditional on the specific prefix xyz, of probability $1/q$, the remaining order is uniform on T. Thus the mean rank of a in T is at most 700. Each possible rank of a minimal point has probability at most its first probability by moving it to the front; summing the lower bounds $(1-jp)_+$ on the rank tail gives mean at least $1/(2p)$ if its first probability is p. It follows that either both downsets are empty, giving the indicated ordinal summand, or both are nonempty. In the latter case each of $u,v$ lies within a factor $1.001$ of the other, by the same estimate (at exact equality the means agree). In particular for either ordering $(C,D)$ of $(A,B)$, with $a=p_C,\ b=p_D$, the run bounds give
\[
                 b/a\ge0.999(1-b).                                \tag{3}
\]

## 2. The first-hit ratio test

We extend the insertion calculation of [Bai–Chan, Lemmas 12.2 and 12.5](https://hexagonmath.org/pdf/2612.01981v2#page=26) from individual minima to the first hit of two disjoint nonempty downsets $C,D$ in T. Let N and L be their first ranks under $\Pr_T$, and let $a=\Pr(N=1)$, $b=\Pr(L=1)$. We claim
\[
  \Pr(N<L)\le\frac{a}{b}\{1-(1+b)^{-1/a}\}.                         \tag{4}
\]
Use their first times $X=\min_{i\in C}Z_i,\ Y=\min_{i\in D}Z_i$ in the exponential spacing representation. Put
\[
 G(s,t)=\mathbb E\min(X-s,Y-t)_+,\quad m=G(0,0)=\mathbb E\min(N,L),
 \qquad \eta=\Pr(L<N)/m.
\]
Here the positive part is applied to the minimum. The same deletion monotonicity as above gives $\eta\ge b$: at every step before either downset has been hit, the probability of hitting D next is at least b, and summing over these steps gives the bound.

For $s,t\ge0$ the function $G(s,t)$ is log-supermodular. Indeed append a variable $w\ge0$ and integrate over $Z_i\ge s+w$ for $i\in C$ and $Z_i\ge t+w$ for $i\in D$. Translate all coordinates and the ceiling by $-w$, writing the new floor as $l=-w\le0$. The integrand is now proportional to $e^{l-R_0'}$ on a sublattice specified by the original order inequalities with floor l and ceiling $R_0'$, and the further inequalities $Z_i'\ge s$ or $Z_i'\ge t$ for the appropriate sets. Hence it is log-supermodular in **all** coordinates including $s,t$; marginalization preserves this property (equivalently the FKG four-functions inequality, first on bounded grids and then by approximation). This is why passing to first hits is allowed.

With $g(s)=G(s,0)$, log-supermodularity gives $-\partial_t G(s,0)\le\eta g(s)$ by comparing the right logarithmic derivatives at $(s,0)$ and $(0,0)$. The derivatives follow by dominated convergence, since all the relevant time differences have no atoms. Consequently
\[
 g'(s)=-\Pr(X>s)-\partial_tG(s,0)\le-\Pr(X>s)+\eta g(s).
\]
Integrate after multiplying by $e^{-\eta s}$. Conditional on N, $X$ is a sum of N independent exponential gaps; thus
\[
 \Pr(L<N)=\eta m\ge1-\mathbb E(1+\eta)^{-N}
                     \ge 1-\mathbb E(1+b)^{-N}.
\]
The probability of any given first C-rank is at most a: move that first element to the front (it is minimal since C is a downset); given the old rank, this is injective. Therefore
\[
 \mathbb E(1+b)^{-N}\le
 a\sum_{i=1}^k (1+b)^{-i}+(1-ka)(1+b)^{-k-1},\qquad k=\lfloor1/a\rfloor .
\]
This is the bound from placing a mass a at each earliest rank until the residual. With $\xi=1/a-k$ the right side is $(a/b)[1-(1-\xi)(1+b)^{-k}-\xi(1+b)^{-k-1}]$. Convexity of $j\mapsto(1+b)^{-j}$ proves (4).

Under (3), $\Pr(N<L)<0.665$. For $b\ge0.34$ use $\Pr(N<L)\le1-b$. Otherwise the right side of (4) is $(1-e^{-t\log(1+b)/b})/t$ at $t=b/a$, decreasing in t. Put $z=0.999(1-b)$ and $c=0.665$. For $0\le b\le0.34$,
\[
 \frac{-\log(1-cz)}z\ \ge\ \sum_{j=1}^{5}\frac{c^j z^{j-1}}j
                 \ >\ 1-b/2+b^2/3\ \ge\ \frac{\log(1+b)}b .
\]
For the strict polynomial inequality, on putting $b=(17/50)w$ the five degree-four Bernstein coefficients of the difference on $[0,1]$ exceed respectively $0.058,0.044,0.031,0.018,0.003$ by direct expansion. This proves the desired strict bound.

## 3. Undoing the tilt

Applying (4) in both orders gives $0.335<p<0.665$ for the probability p in T that the first A precedes the first B. The initial-run terms in (2) contribute only their own orientation. Thus the two probabilities in P are
\[
                    (3p+2u)/q,\qquad (3(1-p)+v)/q.
\]
Their deficits from $2/3$ are respectively greater than or equal to $(0.005-14\epsilon)/q$ and $(0.005-7\epsilon)/q$, both greater than $0.0007$. This proves (1). A downset with one minimal point has that point first in every extension, so the individual comparison consequences follow immediately.

**Connection with the near-extremal question.** Conditional on [the proposed prefix theorem, Theorems B.1.1–B.1.2](https://www.stevenheilman.org/~heilman/papers/one_third_two_third.pdf#page=55), after removing initial forced singletons the hypotheses concerning $x,y,z$ (apart from uniqueness of the child) hold at $\delta(P)\le1/3+10^{-30}$ with mean-rank labels $1,2,3$. The small mean ranks needed for the quantitative case follow as well: every wait $w_i=h_i-\mathbb E\max_{j\in D_i} f(j)$ is at most 26 from the adjacent rank gap and displacement bounds there ($0.43+0.092w_i\le1+3.6$ alone is not sufficient; use **both** adjacent gaps, $0.86+0.184w_i\le2+3.6$ gives $w_i<26$). One can append a chain above to supply the last neighbor if necessary; $h_2\le3.8,\ h_3\le4.8$. Hence the listed predecessor sets have mean ranks less than 100. The case of several minimal points on the later competing side is not settled by (1); nor does this argument address multiple children of x.
