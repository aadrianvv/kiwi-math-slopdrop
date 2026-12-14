# Corrected spine weights: a superpolylogarithmic obstruction

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r280.md)

Proposed proof. The review is internal, not peer review or formal verification.

This is a strengthening of the lower bound in the [accompanying elementary proof](PROOF.md), for the same two chains and the same open question of [Aldous, 2003](https://www.stat.berkeley.edu/~aldous/Research/OP/clad-mix.pdf). No sharp order is claimed.

**Theorem.** For the uniform diagonal-flip chain of a convex $n$-gon and the local branch-rotation chain on $n$-leaf cladograms there is a constant $c>0$ such that, for all sufficiently large $n$,
$$
 (1-\lambda_2)^{-1}
 \ge n^{3/2}\exp\!\big(c\sqrt{\log n\,\log\log n}\big).
$$

We first construct a sequence of functions of unconditioned binary trees for which two costs simultaneously become small. We then transfer the costs and variance to finite trees. Notation for the two chains, spine and tree enumeration is as in the elementary proof; we recall the necessary details below.

## 1. Two costs on unconditioned trees

Let $T$ be a critical binary Galton–Watson tree: with probability $1/2$ it is a leaf and otherwise it is the ordered join $A\vee B$ of independent copies. It is finite almost surely (the extinction probability solves $p=(1+p^2)/2$). For a specific ordered full binary tree with $m$ leaves its probability is $2\cdot4^{-m}$. Thus $\Pr(|T|=m)=2 C_{m-1}4^{-m}\asymp m^{-3/2}$, where $|T|$ counts leaves and $C_i$ are Catalan numbers. All the functions below are invariant under exchanging children at any vertex.

For any such function $g$ define
$$
 D_g(A,B)=g(A)+g(B)-g(A\vee B),\qquad
 J_g(T)=\sum_{\rho}(g(\rho T)-g(T))^2.
$$
Here the sum takes **both** alternative pairings at **every** edge joining two internal vertices of $T$, counting multiplicities. A pairing is an ordinary nearest-neighbor interchange: around an edge from the root of $A\vee B$ to its parent, with sibling $C$, the three possible rooted subtrees are $(A\vee B)\vee C$, $A\vee(B\vee C)$ and $B\vee(A\vee C)$. We can evaluate these with arbitrary orders on the children. In particular duplicates due to equal subtrees do not affect the definition.

Use independent copies $A,B,C$ of $T$ in expectations, and set
$$
 a_g=E D_g(A,B)^2,\quad b_g=E J_g(T),\quad e_g=a_g+b_g,\quad v_g=E g(T)^2.
$$
The first cost controls merging adjacent side branches on the distinguished spine, the second rotations strictly inside a side branch.

**Construction lemma.** There are nonnegative functions $g_k$, $k\ge0$, with $E g_k=1$ and absolute constants $C_0,C_1$ such that
$$
 e_{g_k}\le C_0^k/k!,\qquad v_{g_k}\le \exp\big(C_1 k^2\log(k+1)\big). \tag{1}
$$

### 1.1. A family of size functions

For real $M\ge1$ put $f_M(T)=\min(|T|,M)/\sqrt M$. Then
$$ c\le E f_M\le C,\quad E f_M^2\le C\sqrt M,\quad
 0\le D_{f_M}(A,B)\le \min(f_M(A),f_M(B)),\quad E D_{f_M}=M^{-1/2}.
$$
The moments follow by summing the leaf-count law above; the last identity follows from $2E f_M= f_M(\text{leaf})+ E f_M(A\vee B)$. In estimates below $c,C>0$ are absolute and may change from line to line.

Fix an integer $K\ge1$ and $0<t\le1$. Use $M=(K/t)^2$ and let $f$ be the average of $f_{4^j M}$ for $0\le j<K$. For $j\le l$, bounding the first defect by its maximum and taking the expectation of the second gives
$$ E[D_{f_{4^jM}}D_{f_{4^l M}}]\le 2^{j-l}. $$
Consequently
$$ c\le E f\le C,\quad E f^2\le C K2^K/t,\quad
 E D_f\le t/K,\quad E D_f^2\le 3/K,\quad 0\le D_f(A,B)\le f(B). \tag{2}$$
The averaging over scales makes the squared defect small, a property not supplied by a single cutoff.

### 1.2. The correction

Suppose $g$ is nonnegative, $E g=1$, $e_g,v_g<\infty$ and $tv_g\le1$. Put $U(T)=e^{-t g(T)}$, so
$$ E(1-U)\ge t-t^2 v_g/2\ge t/2,\quad
 1-E[U^2]\ge t/2,\quad E(1-U)^2\le t^2 v_g.$$
In particular $|U(A\vee B)-U(A)U(B)|\le t|D_g(A,B)|$ and $J_U(T)\le t^2 J_g(T)$.

Define the nonnegative correction $R$ recursively:
$$ R(\text{leaf})=0,\qquad
 R(A\vee B)=D_f(A,B)+U(B)R(A)+U(A)R(B),\qquad V=f+R.$$
We claim
$$ E R\le1/K,\qquad E R^2\le C/(K t). \tag{3}$$
Indeed $(1-EU)E R=\tfrac12 E D_f$. Squaring and using independence gives
$$
 (1-E[U^2])E R^2=\tfrac12 E D_f^2+
 2E[D_f(A,B)U(B)R(A)]+(E[UR])^2.
$$
The middle term is bounded by $2(E f)(E R)$ by (2). Both moment bounds can be proved first with the correction recursion cut off at depth $h$, setting $R_0=0$ and using $R_{h-1}$ in the children. The displayed recursions then bound both moments uniformly by geometric sums; pass by monotone convergence. In particular $E V\ge c$ and $E V^2\le C K2^K/t$.

### 1.3. Controlling all rotation costs

First,
$$ D_V(A,B)=(1-U(B))R(A)+(1-U(A))R(B),\qquad
 a_V\le4t^2 v_g E R^2\le (C/K)t v_g. \tag{4}$$

For a rotation at an internal edge incident to the root, put
$$ Z=V((A\vee B)\vee C)-V(A\vee(B\vee C)).$$
Expanding the recursion, the unweighted sums of the three size functions cancel, as do the terms containing $R(B)$. Exactly
$$
\begin{aligned}
 Z={}&-(1-U(C))D_f(A,B)+(1-U(A))D_f(B,C)\\
 &+(U(B)U(C)-U(B\vee C))R(A)\\
 &+(U(A\vee B)-U(A)U(B))R(C).
\end{aligned}
$$
Therefore
$$ E Z^2\le C t^2\big(v_g/K+a_g E R^2\big). \tag{5}$$
The expected contribution of **all** root-incident internal edges and both alternatives to $b_V$ is precisely $E Z^2$: there are two child positions with probability $1/4$ each that the root and this child are internal, and two alternatives of the same expected square for each.

For a rotation inside $A$ in $A\vee B$, no subtree changes size. The exact increment is
$$ \Delta V(A\vee B)=U(B)\Delta V(A)+R(B)\Delta U(A). \tag{6}$$
In particular there is no derivative cost from the original size function. If all moments are finite, summing over the two children with the $1/2$ probability of an internal root yields the identity
$$ b_V=E Z^2+E[U^2] b_V+ E[R^2] b_U+
 2 E[UR]\,E\!\sum_{\rho} \Delta_\rho V(T)\Delta_\rho U(T). $$
To justify a bound without assuming finiteness, let $x_h=E[J_V(T)\mathbf1_{\{|T|\le h\}}]$. In (6) keep the restriction $|A|\le h$ for the child being rotated and discard all other size restrictions to bound the squares and the absolute cross terms. Independence and Cauchy–Schwarz give
$$
 x_h\le E Z^2+E[U^2]x_h+ E[R^2]t^2 b_g+
 2 E[R]\,t\sqrt{x_h b_g}.
$$
Subtract $E[U^2]x_h$, use (3), (5), and divide by $t/2$:
$$
 x_h\le (C/K)(t v_g+a_g+b_g)+(C/K)\sqrt{x_h b_g}.
$$
Absorb the last term by $2uv\le u^2+v^2$, keeping at most $x_h/2$ on the right, and pass to the limit. Together with (4), after normalizing $\widehat g=V/(E V)$ we have
$$ e_{\widehat g}\le \frac C K (t v_g+e_g),\qquad
 v_{\widehat g}\le C K2^K/t. \tag{7} $$

### 1.4. Iteration

Begin with $g_0=1$, so $v_{g_0}=e_{g_0}=1$. At step $k\ge1$ take $K=k$ and $t=1/((k!)^2 v_{g_{k-1}})$ and apply (7). Thus
$$ e_{g_k}\le (C/k)((k!)^{-2}+e_{g_{k-1}}),\qquad
 v_{g_k}\le C k 2^k(k!)^2 v_{g_{k-1}}.$$
Multiplying the first inequality by $k!$ and iterating, and taking logarithms in the second, proves (1).

## 2. Passing to finite trees

As in the elementary proof, a uniform plane tree with $N+1$ leaves and a uniform distinguished leaf describes the spine distribution of a uniform labeled unordered cladogram with that many leaves and one fixed label marked. For polygon flips the tree is the plane dual of an $(N+2)$-gon with fixed root boundary edge; each position of the mark in the ordered leaves must be treated as a separate test function. Write $T_1,\ldots,T_\ell$ for the side branches along the stem-to-mark path, and use
$$ F=\sum_i g(T_i), $$
where $g\ge0$, $Eg(T)=1$ on the unconditioned tree, and $v_g\le N^{1/4}$. It may depend on $N$. Below $\mathbb E$ averages over both the uniform plane tree and a uniform mark; $\mathbb E_a$ fixes the mark at position $a+1$, $0\le a\le N$.

Put $u_N=4^{-N}\binom{2N}{N}$, $c_N=u_N/(N+1)$ and
$$ H(x,y)=\frac{2}{\sqrt{1-x}+\sqrt{1-y}},\qquad H(z,z)=(1-z)^{-1/2}. $$
These are the spine-series quantities of the elementary proof: a branch $T_i$ of size $m$ at a specified side contributes $4^{-m}$, half its unconditioned tree probability. Thus the series for an arbitrary sequence of branches is $H$, its coefficient $[x^a y^{N-a}]H=c_N$, and $[z^N]H(z,z)=u_N$. Marking a single branch or two consecutive branches contributes the sequence factor $H(z,z)^2=(1-z)^{-1}$ for the two arbitrary surrounding sequences.

### 2.1. Dirichlet form

A merge of adjacent branches $T_i,T_{i+1}$ now has squared change $D_g(T_i,T_{i+1})^2$. Swaps of adjacent branches still cost zero, and splits are the reverses of merges. Inside an off-spine branch $T_i$ each possible squared change is included in $J_g(T_i)$. Using the single-edge probability bounds from the elementary proof (at most $1/(N-1)$ per edge for either chain), the Dirichlet form averaged over marks for polygons or for a fixed label for cladograms is at most
$$ \frac{1}{N-1}\mathbb E\left[\sum_{i<\ell} D_g(T_i,T_{i+1})^2+\sum_i J_g(T_i)\right]
 \le \frac{e_g}{(N-1)u_N}=O(e_g/\sqrt N). \tag{8}$$
Indeed the two summed expectations before division by $u_N$ are coefficients of $(1-z)^{-1} E[D_g(A,B)^2 z^{|A|+|B|}]$ and $(1-z)^{-1} E[J_g(T)z^{|T|}]$, respectively, hence bounded by the unrestricted costs. This deals with the full conditioned-tree energy, without assuming independent side trees after conditioning.

### 2.2. Variance for fixed marks

Write $q_j=E[g(T)\mathbf1_{\{|T|=j\}}]$ and $Q(z)=\sum q_j z^j$. The $q_j$ form a probability law. For every fixed $\delta>0$,
$$ \sum_{j>\delta N} q_j\le\sqrt{v_g\Pr(|T|>\delta N)}=o(1). \tag{9}$$
Counting ordered pairs of distinct marked branches in $F^2$ gives the lower bound
$$ u_N\mathbb E F^2\ \ge\ 2[z^N] (1-z)^{-3/2} Q(z)^2 .$$
For $t_j=[z^j] (1-z)^{-3/2}\sim 2\sqrt{j/\pi}$, restrict both branch sizes to at most $\delta N$, use (9) and the minimum $t_{\lfloor(1-2\delta)N\rfloor}$, then let $\delta\downarrow0$. This gives $\liminf_N \mathbb E F^2/N\ge4$.

We bound the fixed-position means sharply enough to leave strictly positive within-position variance. With $b=N-a$ and $h_{p q}=[x^p y^q]H^2$ (zero for negative indices), one marked branch gives
$$ \frac{\mathbb E_a F}{\sqrt N}
 =\frac{1}{2c_N\sqrt N}\sum_{j=1}^N q_j
 \big(h_{a-j,b}+h_{a,b-j}\big). \tag{10}$$
By the elementary identity (4) of the companion proof,
$$ h_{p q}=\frac{2t_p t_q}{(p+q+1)(p+q+2)}\le \frac{C}{p+q+1}.$$
View the left side of (10) as a step function on $[0,1)$, with $a=\lfloor (N+1)\theta\rfloor$. It converges in $L^2$ to $(8/\sqrt\pi)\sqrt{\theta(1-\theta)}$:

* For $j\le N/2$ the normalized summands without $q_j$ are uniformly bounded. For each $\theta\in(0,1)$ they converge to the stated limit whenever $j=o(N)$ by Stirling's formula. By (9) their weighted sum therefore converges pointwise in the interior, and bounded convergence applies.
* For $j>N/2$ there are only $N-j+1$ positions per side with nonzero coefficient. Using the displayed bound on $h$ and $1/(c_N\sqrt N)=O(N)$, the $L^2$ norm of the normalized $j$-summand without $q_j$ is at most $C\sqrt{N/(N-j+1)}$. The triangle inequality and Cauchy–Schwarz bound the entire tail in $L^2$ by
$$ C\sum_{j>N/2} q_j\sqrt{\frac{N}{N-j+1}}
 \le C\left(v_g\sum_{j>N/2}^{N}\Pr(|T|=j)\frac{N}{N-j+1}\right)^{1/2}
 \le C\left(\frac{v_g\log N}{\sqrt N}\right)^{1/2}=o(1). $$

Accordingly
$$ \liminf_N\frac{1}{N(N+1)}\sum_{a=0}^N\operatorname{Var}_a F
 \ \ge\ 4-\frac{32}{3\pi}>0. \tag{11}$$
The same lower bound applies to the fixed-label cladogram variance by total variance.

### 2.3. Choice of the correction

For sufficiently large $N$ take $k=\lfloor c_0\sqrt{\log N/\log\log N}\rfloor$ with $c_0>0$ an absolute constant small enough that (1) gives $v_{g_k}\le N^{1/4}$. Stirling's formula in (1) then gives
$$ e_{g_k}\le\exp\!\big(-c_2\sqrt{\log N\,\log\log N}\big) $$
for some $c_2>0$. Apply the spectral-gap inequality to each fixed mark in the polygon model and average, or to the fixed labeled leaf in the cladogram model. Equations (8) and (11) give the theorem, reducing the absolute constant in the exponent if necessary.

## Finite replay

Run [`python3 -B check_correctors.py`](check_correctors.py) beside `check.py`. The check uses rational test weights for the exact recursive identities, independent of the analytic estimates for the exponential weights.
