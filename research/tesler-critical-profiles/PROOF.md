# A continuum dual for arbitrary Tesler height profiles

Research companion to [R495](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bf5420c06a19073eefddb28db46e9990d4a23128/results/enumerative-combinatorics/r495-tesler-asymptotics/PROOF.md). The flat and tall-profile statements there are not claimed again. This note has had an independent mathematical read, not external peer review.

## 1. Statement

For $W\ge1$ and a nonnegative integer vector $s=(s_1,\ldots,s_W)$, let $L[s]$ be the natural logarithm of the number of choices of nonnegative integer interval multiplicities $a_{ij}$, $1\le i\le j\le W$, with $\sum_{i\le k\le j}a_{ij}=s_k$ for each $k$. These are the integral hook sums, not the successive differences. Put $N=W+1$, $s_0=s_N=0$, and let $h_N$ be the continuous piecewise affine function on $[0,1]$ with knots
\[
 h_N(k/N)=s_k/N^2,\qquad 0\le k\le N.
\]
For a nonnegative bounded Borel function $h$ on $[0,1]$ put
\[
 \Phi[h]=\inf_{\mu}\left\{\int h\,d\mu+
       \int_{0<u<v<1}K\big(\mu((u,v))\big)\,du\,dv\right\},
 \qquad K(r)=-\log(1-e^{-r}),\quad K(0)=\infty ,
 \tag{1}
\]
where the infimum ranges over finite nonnegative Borel measures on $[0,1]$. Atoms are allowed, and endpoint atoms never improve the infimum.

**Uniform bound.** There is an absolute constant $C$ such that for every $s$,
\[
 0\ \le\ N^2\Phi[h_N]-L[s]\ \le\ C\left(N+\sum_{k=1}^W\log(1+s_k)\right).
 \tag{2}
\]
In particular if $s_k=\psi(k)$ with $c k^2\le\psi(k)\le C_0 k^2$ eventually, for some fixed $0<c\le C_0<\infty$, then
\[
 L[\psi(1),\ldots,\psi(W)]\sim N^2\Phi[h_N].
 \tag{3}
\]
There is no monotonicity, relative limit, or regular variation requirement in (3).

**Fixed shape.** Along any sequence of profiles, assume that $h_N$ are uniformly bounded and converge locally uniformly in $(0,1)$ to a continuous function $h$ that is strictly positive there. Define the values of $h$ at the endpoints arbitrarily subject to nonnegativity. Then
\[
 N^{-2}L[s]\longrightarrow \Phi[h]\in(0,\infty).
 \tag{4}
\]
In particular, for every $c>0$ and every $\psi(k)\sim c k^2$, the leading constant is the same positive finite number $\Phi[x\mapsto c x^2]$. This specializes at $c=1/2$ to the classical Catalan-product value $\log 2$.

The original formulation in [Balashov–Bulavenko–Molybog, 2024 preprint, “Future questions,” p. 15](https://arxiv.org/pdf/2408.01513v1#page=15) asks about extending the staircase asymptotics; the [published §5, printed p. 26 (8 May 2026)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i2p25/pdf/#page=26) gives superquadratic growth as the explicit staircase example. The comparable-to-quadratic case is a natural additional case of their broader staircase question, and is the scope of (3). The separate minimum-over-intervals equivalent for all superquadratic staircase profiles is not needed here. Neither (2) nor (3) is a relative asymptotic for the unlogged count.

## 2. Discrete dual and entropy error

Let $g(x)=(x+1)\log(x+1)-x\log x$ and $E[s]$ be the maximum of $\sum_{i\le j}g(a_{ij})$ on the feasible real polytope. It is compact and nonempty: use the singleton entries for feasibility. Label the complete acyclic graph on $0,\ldots,W$ in its natural order and identify $a_{ij}$ with flow on $i-1\to j$. Its net flow has cumulative sums $s_k$, and its ordinary net flow is $(s_1,s_2-s_1,\ldots,s_W-s_{W-1},-s_W)$. In particular ordinary net entries are allowed to be negative. [Leake–Morales, Theorem 1.5 and Eq. (1.4)](https://arxiv.org/html/2406.07838v3), applies to any integer net vector with nonempty flow polytope. The entropy in its lower bound includes the true edges and nonnegative slack-entropy terms. Dropping those terms and the favorable numerator gives the lower bound below. The upper bound follows by geometric maximum entropy and subadditivity applied to a uniform integer solution:
\[
 E[s]-2\sum_{k=1}^W g(s_k)\ \le\ L[s]\ \le\ E[s].
 \tag{5}
\]

Put $\lambda=(\lambda_1,\ldots,\lambda_W)$ for cut prices. The exact real entropy dual is
\[
 E[s]=\inf_{\lambda_k>0}\left\{
 \sum_{k=1}^W s_k\lambda_k+
     \sum_{0\le i<j\le W}K\!\left(\sum_{k=i+1}^j\lambda_k\right)
                         \right\}.                                      \tag{6}
\]
For positive heights assign a sufficiently small positive amount to all nonsingleton intervals and fill singletons. This gives an all-positive feasible point. The maximum has all coordinates positive, since the derivative of $g$ at zero from the right is infinite. Singleton columns make the constraint matrix full row rank, with $\lambda_k=g'(a_{kk})>0$ at the optimum. Then $\sup_{x\ge0}[g(x)-b x]=K(b)$ for $b>0$ verifies equality at those prices, while every positive $\lambda$ gives an upper bound on $E[s]$. If a cut has $s_k=0$, all intervals crossing it are forced to zero. Apply the positive-cut argument on the maximal positive runs and send the prices at all zero cuts to infinity, at no linear cost. The deleted interaction terms vanish and this proves (6) including the all-zero profile.

## 3. Continuum comparison in both directions

Use the vertex cells $J_i=(i/N,(i+1)/N)$ for $0\le i\le W$. First take any finite $\mu$ of finite objective in (1). Independently draw one uniform point $X_i$ from each $J_i$ and assign $\lambda_k=\mu((X_{k-1},X_k))$ to cut $k$. The draw avoids all atoms of $\mu$ almost surely, since each marginal is continuous and $\mu$ has at most countably many atoms. Thus for every $i<j$,
\[
 \sum_{k=i+1}^j\lambda_k=\mu((X_i,X_j))\quad\text{almost surely}.
\]
The expected interaction in (6) divided by $N^2$ is exactly the continuum interaction over the rectangles $J_i\times J_j$ with $i<j$, by independence and the common uniform density. This is no greater than the full integral in (1). In particular a finite objective ensures the interaction terms are finite almost surely.

For the linear cost, if $t\in J_i$ and $r=Nt-i$, a measure element at $t$ is assigned to cut $i$ with probability $1-r$, or to cut $i+1$ with probability $r$. At the first and last cells the missing choices correspond to $s_0=s_N=0$ and cost zero. An atom at a shared boundary $t=k/N$ always goes to cut $k$, and atoms at 0 or 1 are ignored. The expected cost per measure element, divided by $N^2$, is therefore exactly $h_N(t)$ for all $t$. Taking expectations and then the infimum proves $E[s]/N^2\le\Phi[h_N]$.

For the other direction place an atom of mass $\lambda_k$ at $k/N$ for any finite positive trial prices in (6). Add on each $J_i$ constant density with total mass $\rho_i=(1+s_i+s_{i+1})^{-1}$. Its linear cost multiplied by $N^2$ is
\[
 \sum_{i=0}^W (s_i+s_{i+1})\rho_i/2\ \le\ N/2.
\]
For two points in different cells, their interval contains exactly the atom sequence counted in (6), possibly with additional continuous mass. Since $K$ decreases, their continuum cost does not exceed the corresponding discrete term after integration and multiplication by $N^2$. Within a cell, a pair at normalized local positions $a<b$ sees mass $\rho_i(b-a)$. The inequality $K(r)\le\log(2/r)$ for $0<r\le1$ bounds the local energy, in the same normalization, by
\[
 \int_{0<a<b<1}\log\frac{2}{\rho_i(b-a)}\,da\,db
 =\tfrac12\log(2/\rho_i)+\tfrac34 .
\]
Since $1+s_i+s_{i+1}\le(1+s_i)(1+s_{i+1})$, summing these losses and the linear cost gives at most $C(N+\sum_k\log(1+s_k))$. Taking the infimum over positive trial prices and using (5) proves (2). All statements allow atomic $\mu$ and cuts of zero height.

## 4. Relative asymptotics and limiting profiles

For the assumption in (3), the error in (2) is $O(N\log N)$. A direct lower bound avoids any asymptotic comparison theorem. In the last half of the $W$ sites all sufficiently large profiles have height at least $cW^2/4$. Pick a consecutive subblock there of length $\ell=\left\lfloor W\min(1,\sqrt c)/8\right\rfloor$. On its nonsingleton intervals independently choose multiplicities in $\{0,1\}$ and take all other nonsingleton multiplicities zero. A site lies in fewer than $\ell^2$ chosen intervals, so singleton filling is nonnegative and unique. There are at least $2^{\binom\ell2}$ solutions, proving $L[s]\gg_c W^2$ and hence (3).

For the fixed shape claim, use $\Phi_J[h]$ for the same infimum and interaction restricted to a closed interior interval $J$. Restricting any trial measure shows $\Phi_J[h]\le\Phi[h]$. On a fixed $J$ where $\min h>0$, $\Phi_J$ is continuous under uniform approximation: bounded candidates are given by unit-density Lebesgue measure, and the positive lower bound on $h$ bounds the total mass of each near-minimizer by a constant independent of the perturbation. Integrating the difference of the cost profiles against these near-minimizers gives the corresponding Lipschitz bound. Consequently $\liminf_N\Phi[h_N]\ge\Phi_J[h]$ for every such $J$.

One has $\Phi_J[h]\uparrow\Phi[h]$ along an exhaustion of $(0,1)$ by closed intervals. Indeed extend any near-minimizing measure on $J$ by zero, and add $\eta$ times Lebesgue measure everywhere with $\eta>0$ fixed. The extra linear cost is at most $\eta\int_0^1 h$ and the interaction over pairs both in $J$ only decreases. The remaining interaction is at most the integral of $K(\eta(v-u))$ over pairs not both in $J$. It tends to zero along the exhaustion by integrability of the logarithmic singularity. Then let $\eta\downarrow0$. The opposite inequality was the restriction argument. For $\limsup_N\Phi[h_N]$, take any near-minimizer for $\Phi[h]$ and remove endpoint atoms, which never lower the objective. Its finite mass and bounded $h_N$ give convergence of its linear costs by dominated convergence on $(0,1)$, with the pair interaction unchanged. Hence $\Phi[h_N]\to\Phi[h]$.

Finiteness follows from Lebesgue measure as a candidate. Positivity follows for any fixed nontrivial $J\subset(0,1)$ with $m=\min_Jh>0$, since a trial of mass $M$ on $J$ costs at least $mM+|J|^2K(M)/2$; this has strictly positive infimum over $M>0$. The uniform error in (2) is $O(N\log N)$ under bounded $h_N$, proving (4). For $s_k\sim c k^2$, local uniform convergence of the affine interpolants away from the endpoints is immediate, even with the last mesh cell tapering to zero.

For a normalization check, $s_k=k(k-1)/2$ is the classical vector with net flows $0,1,\ldots,W-1$ and the terminal balancing sink. [Leake–Morales, Proposition 2.12](https://arxiv.org/html/2406.07838v3) recalls its Catalan product and logarithmic leading term $W^2\log 2$. This evaluates $\Phi[x\mapsto x^2/2]$; its numerical value is not a new enumeration.

The flat functional is also recovered: for $h\equiv\theta>0$ the pushforward of Lebesgue measure by $t\mapsto\mu((0,t])$ has support width at most $\mu((0,1))$ and gives the usual $K$-pair energy. Conversely take the distributional derivative of the quantile of any atomless trial probability on an interval of length $D$; it is a finite measure of mass at most $D$ and realizes its pair energy. Thus (1) reduces to the earlier flat functional, with no separate novelty claim for that restriction.

## 5. Priority and unreviewed status

BBM §5 asks about the flat critical window and, separately, extension of the staircase Theorem 36, which has subquadratic hypotheses. Its explicit staircase example is superquadratic; the comparable-to-quadratic result here is a complementary case. Leake–Morales Theorem 1.5 is the discrete input; its supremum form does not supply the width-independent variational problem (4). Their Catalan-product quadratic profile is a known special case. [Lewis–Morales, arXiv:2612.15223, §§2–3](https://arxiv.org/pdf/2612.15223) computes exact Kostant partition counts and CRY Ehrhart polynomials, a different target. A targeted search did not locate the arbitrary quadratic-profile dual or the general shape limit; independent proof verification and final priority screening should be recorded separately.

For another exact family in the same scale, the Baldoni–Vergne and Mészáros product formulas recalled in [Leake–Morales, Theorem 2.10](https://arxiv.org/html/2406.07838v3) apply to the heights $s_k=k t+\binom{k}{2}$ for nonnegative integral $t$. The resulting special constants, and the Catalan case mentioned above, are not novelty claims. The general statement here concerns the logarithm of the count and allows arbitrary critical profiles under its stated conditions.
