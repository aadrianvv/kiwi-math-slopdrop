# Optimal-order Gaussian approximation for polytopal boundary hull scores

In the setting of [the flag theorem](random-polytope-wall-fluctuations.md) and [the surface-area companion](random-polytope-wall-surface.md), write $M=(\log n)^{d-2}$ and $B_n=(\mathbf f,n\Delta V_{d-1})$. For every fixed scalar direction $\theta$ with $\operatorname{Var}(\theta\cdot B_n)/M$ tending to a positive constant, in either sampling model,
$$
 \sup_x\left|
 \Pr\left\{\frac{\theta\cdot(B_n-\mathbb EB_n)}
  {\sqrt{\operatorname{Var}(\theta\cdot B_n)}}\le x\right\}
             -\Phi(x)\right|
 \le C_\theta M^{-1/2}.
 \tag{1}
$$
This assumes only facetwise boundary density bounded above and below, with limits along individual facets at their vertices. No polynomial density or simplicity of $K$ is imposed. The power is optimal for each individual face count. The proof gives uniform constants for unit directions in the $(d-1)$-dimensional image of the limiting covariance, since their limiting variances are uniformly bounded below. This improves the approach via deletion of far label intersections, which gives extra factors of $\log M$.

## 1. Difference kernels retaining the rare-wall factor

Work first in the Poisson model, with intensity measure $\lambda=n\mu$. The auxiliary score sum $T$ for $\theta\cdot B_n$ integrates the local scores $X_A(t)$ over the frame labels $t$, up to deterministic additions, and agrees with the actual hull statistic except on an event of exponentially small probability, with exponentially small errors in every fixed moment. This is the representation of the flag and surface companions. Use their parameters $y=ne^{-T_{\rm lab}}$, $a=|t_{d-1}-t_d|$, and observation patch $P_A(t)$; the subscript in $T_{\rm lab}$ distinguishes the label parameter from the auxiliary statistic. Let $R_A(t)$ be the part of the patch off the terminal wall of the largest terminal label. Their patch estimates give
$$
 \lambda(P_A(t))\le Cy,\qquad
 \lambda(R_A(t))\le Cy e^{-a}.
 \tag{2}
$$

For $p=1,2$ and deterministic inserted points $z_1,\ldots,z_p$, write $D_{z_1,\ldots,z_p}$ for the iterated add-one difference. We claim the fixed fourth-moment norm bound
$$
\begin{split}
 \|D_{z_1,\ldots,z_p}X_A(t)\|_4
  \le Ce^{-c y}\Big[
   e^{-a/4}\prod_{i=1}^{p}{\bf1}_{P_A(t)}(z_i)
  +\sum_{i=1}^p{\bf1}_{R_A(t)}(z_i)
                 \prod_{j\ne i}{\bf1}_{P_A(t)}(z_j)
                           \Big].
\end{split}
\tag{3}
$$
The left side vanishes if any inserted point is outside the patch, by locality. Inside the patch expand the difference into its at most four score evaluations. Each is bounded by $C(1+y)(N+2)^d$, where $N$ is the original patch count: bound the oriented tuples by a power of the count, the face weights by constants and the scaled area weight by $Cy$ from §1 of the surface companion. Each nonzero mixed score also requires that its predetermined inner patch be empty in the original sample, with intensity at least $cy$. If none of the inserted points is in $R_A(t)$, the rare anchor must be an original Poisson point in $R_A(t)$. To bound the fourth moment of its count polynomial times the two events, bound the rare event by the rare count and insert that counted point by the elementary Poisson factorial moment identity. The surviving original sample avoids the inner patch independently of its count on the complement, so the bound is $C y e^{-a} e^{-cy}(1+y)^C$. If an inserted point is in the rare region, the same argument omits the rare event and gives $Ce^{-cy}(1+y)^C$. Absorb the polynomial factors into a fraction of the vacancy exponential, take fourth roots and sum. Pure wall scores require an empty inner patch in their own wall and can occur only for bounded $a$, by the dummy label convention; they are covered by the first term after increasing its constant. This proves (3), including situations where a deterministic inserted point by itself supplies all anchors on a low-dimensional pure wall. No positive power of $y$ in the derivative norm is assumed.

## 2. A connected product integration bound

For the auxiliary sum let
$$
A(x)=\|D_xT\|_4,\qquad C(x,z)=\|D_{x,z}^2T\|_4.
$$
A product of any fixed number of $A$ and $C$ factors, integrated over its inserted-point variables against copies of $\lambda$, is $O(M)$ whenever the following bipartite graph is connected: one class consists of the occurrences of $A$ and $C$, the other consists of the integration variables, and incidences record which variables enter each factor. We assume every variable occurs. Constants can depend on the fixed graph. Here and below a repeated factor means a distinct occurrence in this graph.

To see the claim, use Minkowski to express each $A$ or $C$ upper bound by an integral of (3), and Tonelli for the resulting nonnegative products. In each term each score occurrence is either unmarked, with factor $e^{-a_i/4}$, or has one of its insertion incidences marked for the rare region; it also contributes $Ce^{-c y_i}$. Fix the frame labels. For each insertion variable its intensity integral is the mass of the intersection of its adjacent patch constraints, one or more of which may be rare subset constraints. Bound this mass by a weighted geometric mean of the following bounds:
* for each adjacent score $i$, the single-patch bound $C y_i$, using $C y_i e^{-a_i}$ if that incidence is marked;
* for every pair of adjacent distinct scores $i,j$, the pair-overlap bound (8) of the flag theorem,
$$
 C\sqrt{y_i y_j}\exp[-c\|t^i-t^j\|_\infty+C'(a_i+a_j)].
$$
This is valid because the intersection is at most every one of these upper bounds. Give a sufficiently small fixed positive weight to every single-patch bound, and then much smaller positive weights to every pair-overlap bound. Spend the remaining weight on any ordinary single-patch bound. All weights may be chosen using only the fixed graph and the constants in (2), (8). Each score has at least one single-patch factor, so gains a strictly positive power of $y_i$. Each $a_i$ has a fixed negative exponent, from the unmarked factor or from its marked single-patch bound. Choose the pair weights small enough that their positive $a$ penalties leave a negative exponent for every score.

Finally, the graph on the scores joining pairs that share a variable is connected, so the sum of its edge distances bounds the full label diameter. The resulting label integrand is bounded by
$$
 C \exp[-c\operatorname{diam}\{t^i\}]
        \prod_i y_i^{\epsilon_i}e^{-c'(y_i+a_i)}
        \qquad(\epsilon_i,c,c'>0).
\tag{4}
$$
Integrate relative labels using the diameter exponential, bounding all but one of the moment envelopes by constants. The remaining label integral is $O(M)$ by (7) of the flag theorem. This also covers a graph with one score occurrence. Finitely many frame and marking choices do not change the bound. This proves the claimed connected integral estimate.

## 3. Second-order Poisson normal approximation

Standardize $F=(T-\mathbb ET)/\sigma$, where $\sigma^2=\operatorname{Var}(T)\asymp M$ by the covariance theorem and the exponentially small errors. The Poisson functional is in the add-one difference domain; for example the connected estimate with the integrand $A(x)^2$ gives the required finite integral. Apply [Last–Peccati–Schulte, Theorem 1.2](https://arxiv.org/pdf/1401.7568#page=5).

For precision, in their $\gamma_1$ bound Cauchy–Schwarz bounds the integral before the outside square root by a constant times $\sigma^{-4}$ multiplied by the integral of $A(x)A(y)C(x,z)C(y,z)$; in $\gamma_2$ use $C(x,z)^2 C(y,z)^2$. Both graphs are connected. In $\gamma_3,\gamma_4$ use the integral of $A(x)^3$ times $\sigma^{-3}$, with the extra factor $(\mathbb EF^4)^{1/4}$ for $\gamma_4$ bounded by moment convergence in the surface companion. In $\gamma_5$ use the square root of the integral of $A(x)^4$ times $\sigma^{-4}$ inside. In $\gamma_6$ the two integrals inside its square root are bounded by those of $A(x)^2 C(x,y)^2$ and $C(x,y)^4$, again times $\sigma^{-4}$. Every listed product has a connected graph. Their estimates from §2 are therefore $O(M)$ before standardization, and each of the six terms after its indicated normalization is $O(M^{-1/2})$. This proves (1) for the auxiliary scalar. The actual scalar has the same bound: coupling errors are exponentially small, and the changes of centering and scale they induce are exponentially small by fixed moments and $\sigma^2\asymp M$.

The fixed-size transfer uses the exact nested-sample hull coupling of §3 in the [Gaussian moderate-deviation companion](random-polytope-wall-gaussian-moderate.md). The raw statistics (with factor $n$ on the surface component in both) agree with probability $1-O(M n^{-1/4})$, and their mean and second moment differences are smaller than any fixed power of $M^{-1}$ by Hölder and the fourth-moment bounds. Adjusting centering and scale in the normal CDF costs only the corresponding negligible shifts. This gives (1) for fixed size as well.

For a single face count, Chebyshev puts at least half the probability in an interval of $O(\sqrt M)$ integers, using its variance asymptotic. One atom has mass at least $c/\sqrt M$, and the distance from a continuous CDF is at least half that jump. This proves order optimality for all scalar face counts.

**Prior scope.** [Reitzner–Sonnleitner](https://arxiv.org/abs/2509.20058) establish optimal-order face-count Gaussian approximation on smooth positively curved boundaries. The polytopal-boundary variance and face/area model here are different. The connected mixed-insertion bound (3)–(4) supplies the optimal rate despite the anisotropic patch shapes and the thin second-wall imbalance; the latter cannot simply be dropped when deterministic anchors are inserted.

## 4. A joint convex-set rate on the covariance image

Let $L$ be the image of the limiting covariance matrix of $B_n/\sqrt M$, let $\Pi_L$ be the orthogonal projection, and put $W_n=\Pi_L(B_n-\mathbb EB_n)/\sqrt M$. Regard $L$ as Euclidean dimension $d-1$. Then in either sampling model, writing $\Sigma_n=\operatorname{Cov}(W_n)$,
$$
 d_{\rm convex}(W_n,N_{\Sigma_n})=O(M^{-1/2}),
 \tag{5}
$$
where $d_{\rm convex}$ tests all measurable convex subsets of $L$, and $N_{\Sigma_n}$ is centered normal. The projection matters: a shift in a null direction may matter to the full ambient convex-set distance even if its length is tiny. Here $\Sigma_n$ is positive definite with eigenvalues bounded above and below for large $n$. We use the finite-time covariance; replacing it by its limit adds the corresponding covariance approximation error.

Use [Schulte–Yukich, Theorem 1.2](https://www.lehigh.edu/~jey0/SY2-EJP.pdf#page=6) for the projected centered auxiliary score vector divided by $\sqrt M$, with its own covariance as target. Its $\gamma_1,\gamma_2,\gamma_3$ and $\gamma_4$ terms are componentwise versions of the connected products already bounded in §3 (their $\gamma_4$ collects the fourth-moment integrals). The two remaining terms also involve nonzero-difference probabilities, so require a small refinement.

**Discrete envelopes.** For any fixed finite exponent $q$ formula (3) holds with $4$ replaced by $q$ and $e^{-a/4}$ by $e^{-a/q}$, by the same count moment argument. Partition the labels into unit cubes at integer $t$, and split where necessary according to the identity of the larger terminal index. Upper bound the patch by the lower-corner patch and require a common smaller inner patch (multiply its side constants by $e^{-1}$). Thus all score derivative norms are bounded by sums over these integer labels of kernels of the form (3), with constants adjusted. The parameters $a$ and $T_{\rm lab}$ change by at most fixed constants in the unit cube. In (4) the resulting label sums also give $O(M)$, either by comparison to unit integrals with adjusted constants or by summing first at fixed integer $a,T_{\rm lab}$. The determinant and geometric-mean argument of §2 works for any fixed positive power of a kernel: a rare-region indicator remains an indicator and exponent constants are adjusted. For a positive sum and $0<u\le1$, use $(\sum_i b_i)^u\le\sum_i b_i^u$; a larger fixed power can first be split into a product of powers at most one. This handles fractional powers of the norms without applying a concavity inequality in the wrong direction to a continuous label integral.

For the projected auxiliary vector $T^{\rm vec}$ we also have the pointwise envelope
$$
 \Pr(D^2_{x,z}T^{\rm vec}\ne0)
 \le \sum_{A,t\in\mathbb Z^d} C e^{-c y}
  \Big[e^{-a}{\bf1}_{P_A(t)}(x){\bf1}_{P_A(t)}(z)
    +{\bf1}_{R_A(t)}(x){\bf1}_{P_A(t)}(z)
    +{\bf1}_{P_A(t)}(x){\bf1}_{R_A(t)}(z)\Big].
 \tag{6}
$$
Use the unit-cube and terminal-identity conventions just described. A nonzero global derivative requires a nonzero score difference in some frame and cube. Both inserted points must be in the enlarged patch. The original process must avoid the same predetermined small inner patch for every relevant label in the cube. For a mixed score, if neither deterministic point is rare, a rare anchor must be in the original process, giving the factor $e^{-a}$ by the count argument in §1 (absorb $y$ into the vacancy exponential). For a pure wall there is bounded $a$. Union over cells proves (6); it is intentional that a union over discrete cells replaces any uncountable-label event.

Here is the bookkeeping for the multivariate terms $\gamma_5,\gamma_6$. The integration variables are $x_1,x_2,z$. In the first integral of each term, apply Hölder inside the expectation to reserve a fixed positive power of the joint nonzero event for the differences at $(x_1,z)$ and $(x_2,z)$, and bound that probability by the geometric mean of the two marginal probabilities. Thus (6) supplies both edges of the connected insertion pattern $x_1,z,x_2$. The remaining factors are fixed powers of first and second derivative norms; expand their sums and take norms of sufficiently high fixed order (for example 32). In the second integral of each term the explicit two second derivative moments supply those same edges, without using (6). In all cases any other factors involve only these three variables and cannot disconnect the graph. Use the discrete envelopes, their fractional-power rule and (4). Each integral before its standardization is $O(M)$.

The derivatives in the two integrals defining $\gamma_5$ have total degree five, not counting the indicator probabilities; the outside power is $1/3$. For example the $3/4,3/4,3/2,3/2$ degrees under the first expectation are multiplied by $2/3$, giving degree three there, with two more in the other expectation. Both terms in the second integral also have total degree five. For $\gamma_6$ the squared norms in the first factor add one total degree, giving six, and the outside power is $1/4$. The respective standardizations are therefore $[O(M)M^{-5/2}]^{1/3}$ and $[O(M)M^{-3}]^{1/4}$, both $O(M^{-1/2})$. This verifies every term of the multivariate inequality. Its covariance mismatch vanishes by choice of target and the inverse covariance norm is uniformly bounded.

The projected true hull vector and its auxiliary version agree up to deterministic terms on the exponentially likely good event. Use the raw coupling before centering, then compare their normalized centering and Gaussian covariances, which differ by an exponentially small amount. In fixed dimension, for uniformly positive definite and bounded covariance matrices the total variation distance between their normal laws is bounded by a constant times the sum of the mean and covariance differences (for instance by the explicit Gaussian relative entropy and Pinsker's inequality). This proves (5) for Poisson size. The exact hull coupling at fixed size gives the same comparison with error smaller than any power of $M^{-1}$, completing the proof.
