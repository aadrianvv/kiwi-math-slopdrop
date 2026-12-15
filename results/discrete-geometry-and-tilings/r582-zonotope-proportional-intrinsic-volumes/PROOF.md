# An unrestricted variational limit for proportional intrinsic volumes at fixed circumradius

This concerns the proportional-index regime of [Joós–Lángi, *Isoperimetric problems for zonotopes*, §5, Problem 2](https://arxiv.org/pdf/2206.03204#page=22). The closest preceding result is the [FlareZ123/sniper regular-circuit envelope, §2](https://github.com/FlareZ123/sniper/blob/d587f186e9615d18b03c75d1afda0ee2dc8dc296/problems/zonotope-few-generator-isoperimetry/im-results/rank-rigidity-and-proportional-circuits-agent20.md). Its limit is for products of a **regular** simplex circuit and perpendicular equal axes. Here the limit is for the unrestricted optimum. It is a variational characterization, not a classification of optimizing circuits. A separate dimension reduction supplies a uniform power error.

## 1. Normalization and theorem

Set $d=N-1$, take $1\le k\le d$ and define
$$
 M_{N,k}=\max_{Z}
 \frac{V_k(Z)}{\binom Nk(4\operatorname{cr}(Z)^2/N)^{k/2}},
\tag{1}
$$
where $Z$ ranges over all zonotopes in $\mathbb R^{N-1}$ with at most $N$ generators and positive circumradius. Up to translation write $Z=\sum_i[-x_i/2,x_i/2]$, with zero generators allowed. Its generator Gram matrix $G$ is positive semidefinite and singular; conversely every such matrix of size $N$ is realizable. We use
$$
       B(G)=\max_{\epsilon_i=\pm1}\epsilon^T G\epsilon
             =4\operatorname{cr}(Z)^2,\qquad
       A_j(G)=\binom Nj^{-1}\sum_{|J|=j}\sqrt{\det G_{JJ}}
             =V_j(Z)/\binom Nj .
\tag{2}
$$
The first identity is central symmetry and the cube representation; the second is [Joós–Lángi, Corollary 1](https://arxiv.org/pdf/2206.03204#page=5). Thus (1) maximizes $A_k$ at $B(G)=N$, a compact constraint since $\operatorname{tr}G\le B(G)$. Put $A_0=1$.

For arbitrary finite size $m$, positive semidefinite $G$ and $0<a<1$, let
$$
 W_a(G)=\mathbb E_{J\sim{\rm Bern}(a)}\sqrt{\det G_{JJ}},
 \qquad
 F_a(G)=\exp\!\left(\frac a2(m-B(G))\right)W_a(G),
\tag{3}
$$
where each index is included independently with probability $a$ and the empty determinant is one. Include all scales, including $G=0$. Define
$$
 \Lambda_D(a)=\max_{1\le m\le D}\quad
   \max_{\substack{G\succeq0,\ G\in\mathbb R^{m\times m}\\\det G=0}} F_a(G),
 \qquad
 \Lambda(a)=\sup_{D<\infty}\Lambda_D(a).
\tag{4}
$$

**Variational theorem.** If $N\to\infty$ and $k/N\to a\in(0,1)$, then $M_{N,k}\to\Lambda(a)$. The function $\Lambda$ is locally Lipschitz. For every compact interval $K\subset(0,1)$, uniformly in $a=k/N\in K$ and $1\le D\le N/2$,
$$
        \Lambda_D(a)-O_K(N^{-1/2})\le M_{N,k}
                    \le\Lambda(a)+O_K(N^{-1/2}).
\tag{5}
$$
There is no assumption of regularity, a fixed number of circuit labels, or one-dimensional kernel in the finite optimizations. The supremum over all finite sizes in (4) is taken **after** optimizing the independent-subset functional for each size. The theorem does not assert attainment at any finite size. The proof below alone gives convergence without a two-sided power rate. The dimension-reduction companion bounds $\Lambda-\Lambda_D$ by $O_K(D^{-1/4})$.

## 2. Bounded defects

For any positive semidefinite $G$ of size $m$, independence and expansion in principal minors give
$$
 W_a(G)^2\le \mathbb E\det G_{JJ}=\det((1-a)I+aG).
$$
If the eigenvalues of $G$ are $\lambda_i$, it follows that
$$
 2\log F_a(G)\le-a(B(G)-\operatorname{tr}G)
  -\sum_i \big[a(\lambda_i-1)-\log(1+a(\lambda_i-1))\big]\le0.
\tag{6}
$$
Consequently on any fixed positive superlevel of $F_a$, uniformly for $a\in K$,
$$
             B(G)-\operatorname{tr}G=O_K(1),\qquad
             \|G-I\|_{\rm F}=O_K(1).
\tag{7}
$$
Indeed the nonnegative scalar summands grow to infinity and on bounded intervals dominate a positive constant times $(\lambda_i-1)^2$. For singular matrices (6) also gives $F_a\le e^{a/2}\sqrt{1-a}$ from a single zero eigenvalue. The finite maxima in (4) exist by continuity and (7) since the size-one zero matrix gives $e^{a/2}(1-a)$, bounded below on $K$.

The same estimates (7) hold at the fixed-size maximum (1) with $B(G)=N$. The regular matrix $I-\mathbf1\mathbf1^T/N$ has $B\le N$ and $A_k=\sqrt{1-a}$, giving a uniform positive benchmark. Write $l_i=\sqrt{G_{ii}}$. Hadamard and Maclaurin give
$$
          A_k\le\left(N^{-1}\sum_i l_i\right)^k.
$$
Thus $\sum_i l_i\ge N-O_K(1)$ and $\sum l_i^2\le N$, implying $\sum(l_i-1)^2=O_K(1)$, $\sum(l_i^2-1)^2=O_K(1)$ and $N-\operatorname{tr}G=O_K(1)$. For the off-diagonal entries use the known cut-polytope inradius bound of [Cala](https://github.com/information-composition/research/blob/f1f1f1232f96b31505b18b18e7b84353bc7cbcb9/release-003/triangle_facets.tex) and [*The inradius of the cut polytope*, shalunov/math](https://github.com/shalunov/math/blob/810c65cc8df4f3ecf840046bf6421ab7281089d0/cut-polytope-inradius/The-inradius-of-the-cut-polytope.tex):
$$
             B(G)-\operatorname{tr}G
                   \ge\frac{2}{\sqrt3}\left(\sum_{i<j}G_{ij}^2\right)^{1/2}.
$$
This yields (7).

## 3. Changing the subset size

Let $G$ satisfy (7) in size $m$ and let $x_i$ be Gram vectors. For $J\subset[m]$, let $P_J$ be orthogonal projection onto their selected span and put $r_i(J)=|(I-P_J)x_i|$. We claim uniformly in $J$ that
$$
                    \sum_{i\notin J}(l_i-r_i(J))=O_K(1).
\tag{8}
$$
In fact $\sum_{i\notin J}|P_Jx_i|^2$ is bounded. For the directions of the selected span corresponding to Gram eigenvalues at least $1/2$, the sum is at most $2\|G_{J,J^c}\|_{\rm F}^2$ by singular value decomposition. The number of remaining directions is at most $4\|G_{JJ}-I\|_{\rm F}^2$, and each contributes at most $\|G\|_{\rm op}$. This proves the squared projection bound. Use $l_i-r_i(J)=|P_Jx_i|^2/(l_i+r_i(J))$ for $l_i\ge1/2$; there are only boundedly many smaller columns.

First suppose $B(G)=m$. For uniform $j$-sets write $w_J=\sqrt{\det G_{JJ}}$. Then $\mathbb E w_J^2\le1$ by Maclaurin and $\operatorname{tr}G\le m$. Also $\sum(l_i-1)=O_K(1)$ since $2\sum(l_i-1)=\operatorname{tr}G-m-\sum(l_i-1)^2$; the sum on the complementary random set has bounded second moment by sampling without replacement and $\sum(l_i-1)^2=O_K(1)$. Adjoining an index multiplies $w_J$ by $r_i(J)$, also valid for a dependent set since both volumes vanish. By (8) and Cauchy–Schwarz,
$$
 \left|A_{j+1}-A_j\right|=
 \frac1{m-j}\left|\mathbb E w_J\sum_{i\notin J}(r_i(J)-1)\right|
                \le \frac{C_K}{m-j}.
\tag{9}
$$
For $a=k/m\in K$, averaging over a binomial size of mean $k$ and standard deviation $O(\sqrt m)$ gives
$$
                      W_a(G)=A_k(G)+O_K(m^{-1/2}).
\tag{10}
$$
Indeed restrict first to sizes below $(1+\max K)m/2$, using (9); the complementary probability is exponentially small and $0\le A_j\le1$. This proves the upper bound in (5).

## 4. Optimizing the scale and padding

A useful uniform improvement of (7) is that
$$
                 B(G)=m+O_K(1)
\tag{11}
$$
for any finite maximizer in (4), including its optimizing scale. To see this, tilt the Bernoulli subset law by $w_J/W_a(G)$, calling the tilted law $\nu$. Its density has bounded second moment: by (6) and the determinant identity this moment is at most $1/F_a(G)^2$. Differentiating $\log F_a(t^2G)$ at $t=1$ gives $\mathbb E_\nu |J|=a B(G)$; for $G=0$ this identity is automatic. The exact one-index extension identity also gives
$$
       \mathbb E_\nu |J|=\frac{a}{1-a}\mathbb E_\nu\sum_{i\notin J}r_i(J).
$$
Subtracting the constant-length part yields
$$
 B(G)-m=\mathbb E_\nu\sum_{i\notin J}(r_i(J)-1)
       =(1-a)\sum_i(l_i-1)+O_K(1)
       =\tfrac{1-a}{2}(\operatorname{tr}G-m)+O_K(1).
$$
Here (8) bounds projection losses, and the independent-subset variance of $\sum_{i\notin J}(l_i-1)$ is bounded; use Cauchy–Schwarz against the tilted density. Combining with (7) proves (11).

For $m\le D\le N/2$, take a maximizer of (4) for $\Lambda_D(a)$ and append $N-m$ orthogonal axes of common squared length $b^2=(N-B(G))/(N-m)>0$, for large $N$. The enlarged Gram matrix $\widehat G$ is still singular, $B(\widehat G)=N$, and (7) persists by (11). Moreover
$$
 W_a(\widehat G)=W_a(G)(1-a+ab)^{N-m}=F_a(G)(1+O_K(1/N))
$$
by (11) and Taylor expansion at $b=1$. Equation (10) now gives the lower bound in (5).

For continuity, at any scale-optimized finite maximizer the partial derivative with respect to $a$ is
$$
             \partial_a\log F_a(G)=
        (m-B(G))/2+(\mathbb E_\nu |J|-am)/(a(1-a))
        =-\frac{1+a}{2(1-a)}(m-B(G)).
$$
It is uniformly bounded on $K$ by (11). For each fixed $D$, the optimizing family can be restricted to a compact set by (7). The one-sided envelope slopes therefore obey this same bound in absolute value: compare values at the two endpoint optimizers of a shrinking interval and take convergent subsequences. More explicitly each finite envelope is Lipschitz by compactness of the derivative family, and wherever differentiable its derivative is that of any active function. Integrating the uniform bound and using $F_a\le1$ gives a Lipschitz constant independent of $D$. Taking the supremum gives the same for $\Lambda$. With $D$ fixed, (5) gives $\liminf M_{N,k}\ge\Lambda_D(a)$ if $k/N\to a$; now take the supremum. The upper bound and continuity give the reverse inequality.

## 5. Normalization checks and scope

For a regular $m$-circuit with Gram matrix $t^2(I-\mathbf1\mathbf1^T/m)$, set $c_m=m-1/m$ for odd $m$, $c_m=m$ for even $m$. Its contribution to (4) is exactly
$$
      e^{a(m-c_m t^2)/2}
          \mathbb E_{J\sim{\rm Bin}(m,a)}t^J\sqrt{1-J/m}.
\tag{12}
$$
At $t=1$ this tends to $\sqrt{1-a}$ with $m\to\infty$, so $\sqrt{1-a}\le\Lambda(a)\le e^{a/2}\sqrt{1-a}$. In the normalization $U=\sqrt{\binom Nk\binom{N-1}k}(B/(N-1))^{k/2}$ used in the cited regular-circuit result, multiply our limit by $e^{-a/2}/\sqrt{1-a}$. This transforms (12) into their equation (3).

In particular, on the initial interval covered by the [earlier low-index theorem](https://github.com/FlareZ123/sniper/blob/d587f186e9615d18b03c75d1afda0ee2dc8dc296/problems/zonotope-few-generator-isoperimetry/im-results/low-rank-linear-window-agent20.md), that theorem gives exactly the supremum in (12) for $m=3$: the finite product after rescaling the perpendicular axes to length one has the hypergeometric version of (12), converging uniformly on bounded $t$. Maximizing scales stay bounded by its quadratic radius cost and degree-two numerator (or the explicit product optimizer). On the final interval covered by the earlier [even](https://github.com/FlareZ123/sniper/blob/059b6241dd5e4797e971aa10925e8df2f5ccd083/problems/zonotope-few-generator-isoperimetry/im-results/near-top-uniform-agent29.md) and [odd](https://github.com/FlareZ123/sniper/blob/d587f186e9615d18b03c75d1afda0ee2dc8dc296/problems/zonotope-few-generator-isoperimetry/im-results/near-top-uniform-odd-agent20.md) high-index theorems, the full regular model on odd $N$ yields $\Lambda(a)=\sqrt{1-a}$ by (1) and the already proved existence of the limit. The even-$N$ product agrees: for $m=N-1$ the optimizing axis-to-simplex ratio is the positive root of $(k-1)t^2+\sqrt{h(h-1)}t-(m-1/m)=0$ with $h=N-k$, hence $t=1+O_K(1/N)$, giving the same limit.

The preceding comparisons with the December drafts use their stated conclusions as checks, not inputs to the proof. In the middle range (4) includes all finite singular Gram matrices, not just regular circuits. No reduction of that supremum to regular circuits is asserted.
