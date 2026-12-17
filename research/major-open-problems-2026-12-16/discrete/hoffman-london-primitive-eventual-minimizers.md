# Fixed primitive weighted targets: eventual structure of homomorphism-minimizing trees

Research draft, 17 December 2026. All orders of a finite connected nonbipartite weighted target, including loops. The minimum-tree classification below is eventual in the source size; the finite test for the all-orders path property also checks finitely many small orders. No extension to bipartite targets in this note.

## 1. Statement

Let the target have a finite state set, positive vertex weights μ_i, and symmetric nonnegative edge weights A_ij. Assume the support is connected and nonbipartite (a loop counts as an odd cycle), so the transfer operator
$$ (Kf)(i)=\sum_j A_{ij}\mu_j f(j) $$
on $\ell^2(\mu)$ is primitive. Let λ>0 be its Perron eigenvalue and u>0 its Perron vector, normalized by $\sum_i\mu_i u_i^2=1$. Write Z(T) for the weighted homomorphism count of the finite tree T. For rooted (S,o), let $h_{S,o}(i)$ be the conditional count with root i, **omitting** the vertex weight at the root, and put
$$ f_{S,o}=\lambda^{1-|S|}h_{S,o}, \qquad
 Q(S,o)=\langle u,f_{S,o}\rangle_\mu,\qquad
 I=\inf_{(S,o)} Q(S,o), \qquad a=\langle {\bf1},u\rangle_\mu.
 \tag{1}$$

If $K{\bf1}=\lambda{\bf1}$, every n-vertex tree has the same count $\lambda^{n-1}\sum\mu_i$. Otherwise:

1. Deleting an unbranched stem starting at a degree-one root leaves Q unchanged. Among the reduced rooted trees (singleton or root degree ≥2), the set $\mathcal R$ of Q-minimizers is finite and nonempty. The proof gives an explicit search bound from the target; in particular I is a minimum.
2. For every sufficiently large n, **every** n-vertex minimizing tree arises by joining the roots of two members of $\mathcal R$ by a bare path, using enough internal vertices to reach n. Among this finite list of possible decoration pairs the eventual winners, including ties, are determined by a finite comparison of spectral coefficient vectors for each parity of n. All bounds are effective for algebraic input weights. Thus for a connected nonbipartite target with rational or real-algebraic weights, both the eventual and the all-orders Hoffman–London questions are decidable.
3. In particular, for some target-dependent $0<\theta<1$,
$$
 \min_{|T|=n}\frac{ Z(T)}{Z(P_n)}
 =\left(\frac{I}{a}\right)^2+O(\theta^n).
 \tag{2}$$
If I<a, paths lose by a limiting multiplicative factor on **both** parities; if I=a, strict differences of exponential order can still be distinguished by the spectral test. This is not a classification of bipartite targets or a uniform bound on the threshold in the number of target states.

## 2. Marked Perron–Jensen and the leaf gap

Use the Perron Markov chain
$$ P_{ij}=\frac{A_{ij}\mu_j u_j}{\lambda u_i},\qquad \pi_i=\mu_i u_i^2, \qquad H_i=\log u_i. $$
Every tree-indexed version started from π has marginal π at every vertex. For a multiset M of marked vertices, let $Z^M(T)$ insert one factor u at each mark in addition to the standard weights, and let $a_v$ be the multiplicity of marks at v. The exact change of measure is
$$ \lambda^{1-|T|}Z^M(T)=
 \mathbb E \exp\left[\sum_{v\in T}(\deg_T(v)-2+a_v)H_{X_v}\right].
 \tag{3}$$
Indeed the tree Markov law has density equal to the original weight times $\lambda^{1-|T|}\prod_v u_{X_v}^{\,2-\deg(v)}$; multiply by the displayed tilt. This identity permits repeated marks and the singleton tree.

Write $\bar H=\sum_i\pi_i H_i$ and
$$ \gamma=\sum_i\pi_i \bigl[\log(P e^{-H})_i+(PH)_i\bigr]\ge0. $$
If U is any independent set of unmarked leaves, condition on every other spin and integrate the spins at leaves in U. They are conditionally independent, with the transition law at their neighbors, since the tree-indexed chain is reversible (equivalently, read the density in (3) at a leaf). Each $e^{-H}$ then contributes in the exponent a $-PH$ term and the nonnegative conditional Jensen gap in brackets defining γ. Jensen on the remaining exponential gives
$$ \lambda^{1-|T|}Z^M(T)\ \ge\
 \exp\bigl[(|M|-2)\bar H+\gamma |U|\bigr].
 \tag{4}$$
Here $\sum_v(\deg(v)-2)=-2$, each leaf expectation was unchanged in the linear term by stationarity, and the expected conditional gap is γ per leaf. All leaves are independent when $|T|\ge3$. In the two-vertex cases used below at most one leaf is integrated, unless no leaves are needed.

The gap is zero precisely when u is constant on each state's neighbor support: this is the equality condition for Jensen in every positive-mass conditional law. In a connected nonbipartite support, any two states are linked by an even-length walk, by detouring around an odd closed walk if necessary, hence such constancy forces u constant on the entire support. This is exactly the regular case $K{\bf1}=\lambda{\bf1}$. In the other case $\gamma>0$.

For unweighted targets (4) with no marks is exactly the Perron substitution in the [Csikvári–Lin 2014 leaf entropy bound, Theorem 4.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i4p9/pdf#page=15): $H(Q)=-2\bar H$, $H(P|Q)=\log\lambda$, and $\gamma=H(D|Q)-\log\lambda$. In particular their bound already implies bounded leaf counts in minimizing trees. The additional use here is (4) on the root-side **two-marked** tree after cutting a long segment, which gives a strict gap ruling out more than one long segment in a minimizer.

## 3. Uniform segment replacement

Suppress degree-two vertices in a tree, except those carrying marks. Each resulting skeleton edge is a path of positive integral length ℓ, devoid of marks in its interior. If the tree has L leaves and at most two marks, there are at most $2L$ retained vertices (with singleton separate). The vertex count follows from at most L−2 vertices of degree ≥3 plus the leaves and at most two retained degree-two vertices. In the normalized count $\lambda^{1-|T|} Z^M(T)$, the edge factor for this path, with its endpoint weights excluded, is the kernel of $(K/\lambda)^\ell$ relative to μ. This follows by summing all internal spins on the segment; multiplication of the normalization over segments works because their lengths sum to $|T|-1$. At each skeleton vertex multiply its vertex weight and its mark factors.

As the target is primitive and self-adjoint, choose a fixed $0<\rho<1$ strictly above the maximum modulus of its non-Perron normalized eigenvalues. The kernel of $(K/\lambda)^\ell$ is bounded entrywise in absolute value by $\mu_{\min}^{-1}$, and its distance from $u_i u_j$ in the same norm is at most $\mu_{\min}^{-1}\rho^\ell$. These follow from the corresponding operator norm estimates in the orthonormal coordinates for $\ell^2(\mu)$. The Perron kernel itself satisfies the same uniform upper bound since $\sqrt{\mu_i}u_i\le1$. Consequently, for trees with bounded L and at most two marks, replacing one segment factor by $u_i u_j$ changes the normalized count by at most $C\rho^\ell$, for a constant depending only on this bound and the target. Explicitly, the sum over skeleton labels is bounded by $(\sum\mu_i)^{\#\mathrm{vertices}}$ times the product of at most $2L-1$ kernel bounds and at most two factors $\max(1,u_{\max})$. One may replace each of these constants by its maximum with 1 and each exponent by the skeleton bound, so the same C works for all lengths and shapes. On replacing a segment by the Perron kernel, the expression factors exactly into the normalized partition functions on its two remaining endpoint components, each with one new u-mark at its endpoint. The segment's interior is removed; endpoint weights remain in their own component.

## 4. Finite rooted minimizer set

Write $J=e^{-\bar H}$, so (4) with one mark gives $Q(S,o)\ge J>0$ for every rooted tree. The singleton gives $I\le a$. If o has degree one, summing out its spin with its factor u gives $\lambda u$ at its unique neighbor by $Ku=\lambda u$. Removing o absorbs the λ in the normalization and moves the mark to the neighbor, preserving Q. Repeat until the root is a singleton or has degree ≥2.

Consider reduced rooted trees with $Q(S,o)\le a+1$ and at least three vertices. All leaves are unmarked, so (4) implies a uniform leaf bound $L_Q$; e.g. take the maximum of 2 and the ceiling of $(\log(a+1)+\bar H)/\gamma$, increased by one if desired. Mark the root when choosing the skeleton. Take any segment of length ℓ, and split into the root-containing side C and the away side D, with endpoint c in C and endpoint d in D. The normalized Perron replacement of Q is
$$ R(C;o,c)\,Q(D,d), $$
where R is the normalized two-marked count. The side C has an unmarked leaf. If c≠o, the degree of o in C is unchanged and at least two, so at most one of the at least two leaves can be marked. If c=o, the two marks coincide, o still has degree at least one (it lost only this segment), and some other vertex is an unmarked leaf. In particular C cannot be a singleton. For C of size two one such leaf is enough. By (4) with two marks, $R(C;o,c)\ge e^\gamma$. Thus
$$ Q(S,o)\ge e^\gamma I-C_Q\rho^\ell,\tag{5}$$
where $C_Q$ is obtained in §3 from $L_Q$.

Choose B_Q such that $C_Q\rho^{B_Q}< (e^\gamma-1)J/4$, and $\varepsilon=\min(1/2,(e^\gamma-1)J/4)$. Every reduced rooted tree with $Q\le I+\varepsilon$ lies in the $a+1$ budget and has every segment shorter than B_Q, since (5) would give $Q>I+3(e^\gamma-1)J/4$ if any segment were long. Its size is bounded, e.g. by $1+2 L_Q B_Q$. Thus the infimum is attained within this finite list (take a minimizing sequence and suppress its unary stems). All reduced minimizers are in it. Let Δ be the smallest positive difference of Q from I on the finite list, or $+\infty$ if there is no such difference. There is no requirement that two different rooted trees have different Q values.

## 5. Eventual two decorations and the exact spectral decision

For any source n≥3 which is no worse than the path, the normalized $Z(T)$ is at most $\langle{\bf1},{\bf1}\rangle_\mu=\sum\mu_i$: the normalized path expression is $\langle{\bf1},(K/\lambda)^{n-1}{\bf1}\rangle_\mu$, and the normalized operator norm is at most one. Applying (4) with no marks and all leaves gives a target-dependent bound $L_Z$ on the number of leaves of any such T. Choose a longest segment of the unmarked skeleton; its length ℓ is at least $(n-1)/(2L_Z)$, with harmless rounding. Its endpoints are either branch vertices or leaves. Thus both resulting endpoint components S_1,S_2, rooted at the cut endpoints, are reduced: a former leaf gives the singleton, and a former branch loses one edge, leaving degree ≥2. With $\bar Z(T)=\lambda^{1-n}Z(T)$, §3 gives
$$ \big|\bar Z(T)-Q(S_1)Q(S_2)\big|\le C_Z\rho^\ell. \tag{6}$$

This bounds every minimizing T below by $I^2-C_Z\rho^{(n-1)/(2L_Z)}$. Conversely join two fixed rooted minimizers by a bare path of length $n-|S_1|-|S_2|+1$, which is positive for large n. Their normalized count is $I^2+O(\rho^{\,n-|S_1|-|S_2|+1})$. So the product $Q(S_1)Q(S_2)$ in (6) for any minimizing T differs from $I^2$ by a uniform error tending exponentially to zero. Since both factors are at least I≥J, each differs from I by at most that error divided by J. At sufficiently large n this is less than $\min(\varepsilon,\Delta)$, so each belongs to the finite list and then actually has Q=I. This proves the claimed eventual structure for **all** minimizing trees, not just existence of one path-like competitor. The denominator $\bar Z(P_n)$ tends exponentially to $a^2$ by the same Perron estimate; (2) follows.

For exact ties and choices, take any ordered pair of rooted decorations from $\mathcal R$ (reversing the pair just gives the same unoriented tree). Its normalized count at length ℓ is
$$ \left\langle f_{S_1},(K/\lambda)^\ell f_{S_2}\right\rangle_\mu
 = I^2+\sum_{\beta\ne1}\beta^\ell\langle f_{S_1},E_\beta f_{S_2}\rangle_\mu,\qquad
 \ell=n-|S_1|-|S_2|+1,
$$
with $E_\beta$ the orthogonal spectral projection for normalized eigenvalue β. Omit β=0 when ℓ>0. At fixed parity of n, group β=±η, and put the constant factor $\eta^{1-|S_1|-|S_2|}$ and the corresponding sign into their coefficients. This leaves a sum $\sum_{\eta>0} c_\eta\eta^n$ over a finite ordered list of strictly decreasing positive bases. The eventual minimizers are precisely the decoration pairs with lexicographically least coefficient vector on that parity. The first nonzero coefficient of any comparison dominates all later terms eventually; identical vectors give exact ties.

For algebraic μ and A, u, λ, Q, every spectral coefficient and all eigenvalue comparisons are algebraic and can be computed exactly, including eigenvalue multiplicities via projections onto eigenspaces. Regularity and positivity of γ are separated by the exact constant-u test in §2. In the nonregular case numerical intervals with certified increasing precision supply positive rational lower bounds on γ and J, upper bounds on leaf budgets and C, and a rational ρ<1, so B_Q and the finite rooted enumeration are effective. After finding I and Δ exactly, (6) and the fixed upper comparison give an effective bound from which all minima occur in the finite decoration list. The finite set of exponential-polynomial comparisons has an effective stabilization cutoff, by bounding each tail by its largest base and the sum of absolute coefficients relative to the first nonzero term. If I<a the path is not eventually minimal; if I=a its singleton pair is in the list and the two parity comparisons decide eventual minimality. Checking all smaller n by any finite tree enumeration decides the all-orders question. This is a finiteness/decision theorem, not a practical complexity claim.

## 6. Prior and scope

[Csikvári–Lin (2014), Theorem 4.1 and §6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i4p9/pdf) give the unmarked leaf estimate and the exponential-rate lower comparison, and pose the tree path-minimality question. [Galvin–McMillon–Nir–Redlich (2025), Theorem 1.4 and Problems 4.1–4.2](https://arxiv.org/pdf/2510.18770#page=15) build specific long-tree counterexamples and ask for characterization of path-minimal targets, including the eventual version and the diameter range. In their connected looped nonbipartite example the eventual optimizing source was left unidentified. The result here gives a finite effective full eventual structural determination for every fixed primitive target, though it does not carry out the potentially very large finite enumeration for that example. [Galvin–Marmorino–McMillon–Nir–Redlich](https://arxiv.org/abs/2512.23828) give important structural sufficient conditions for path minimization; their all-orders graph families are a different question from this finite algorithm and minimum-tree structure. No claim is made about bipartite/disconnected targets or the sharp diameter cutoff of all counterexamples. Focused searches did not locate the eventual two-decoration theorem or decision consequence for primitive targets; this is not certified novelty.
