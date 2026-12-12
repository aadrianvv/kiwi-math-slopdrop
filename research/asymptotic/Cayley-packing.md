# Disjoint Cayley trees through the sublinear range and at positive density

**Research draft, 12 December 2026.** Proposed proof, unrefereed. This extends [Wave 43.5](../../partials/wave-43-5-disjoint-cayley-trees-uniform-asymptotics/PROOF.md) on question 1 of [MathOverflow 280443](https://mathoverflow.net/q/280443). We retain the ordered convention. A [subsequent expansion](cayley/PROOF.md) supplies a relative equivalent at each fixed density strictly below saturation. The other questions remain outside the scope.

Let $T_k(n)$ count ordered lists of $k$ edge-disjoint spanning trees on $[n]$, and put $p_k=T_k(n)/n^{k(n-2)}$.

**Theorem.** For every fixed $0<c<1/2$, uniformly for $1\le k\le cn$,
$$
\log p_k=\sum_{i=0}^{k-1}\left[(n-1)\log(1-2i/n)
-\frac{i}{n-2i}-\frac{in}{2(n-2i)(n-i)}\right]+O_c(k^2/n^2).
\tag{1}
$$
In particular, exponentiating the sum gives a relative equivalent for every $k=o(n)$, extending the previous $o(\sqrt n)$ window. For fixed $k$ this recovers the previous correction $-k(k-1)(8k-7)/(12n)$ to $-k(k-1)$.

For the entire range $0\le k\le \lfloor n/2\rfloor$, writing $x=2k/n$ and $0\log0=0$,
$$
\log p_k=-\binom n2 [x+(1-x)\log(1-x)]+O(n\log n).
\tag{2}
$$
In particular, at the maximal packing size $\log p_k\sim -n^2/2$. The endpoint estimate uses only a classical capacity inequality. The main work is the variance correction in (1).

## 1. Stable polynomials and the whole range

Write $m=\binom n2$, $r=m-k(n-1)$, and $\tau(z)=\sum_T\prod_{e\in T}z_e$ for the spanning-tree polynomial of $K_n$. It is real stable by the matrix-tree theorem, since the reduced weighted Laplacian has positive definite imaginary part when all variables are in the upper half-plane. The homogeneous polynomial
$$
F=(\tau(z)/n^{n-2})^k\left(m^{-1}\sum_e z_e\right)^r
$$
is stable of degree $m$, normalized to one at the all-ones vector. Its expected exponent of every variable under the coefficient distribution equals one by symmetry. Weighted AM–GM gives $F(z)\ge\prod_e z_e$ for positive $z$, with equality at one. Thus its capacity is one. By [Gurvits, Corollary 2.5](https://arxiv.org/abs/0711.3496), using homogeneity to rotate half-planes, the squarefree coefficient is at least $m!/m^m$. This coefficient is $p_k r!/m^r$. Hence
$$
\frac{m!}{r!m^{m-r}}\le p_k
\le\prod_{i<k}(1-2i/n)^{n-1}.
\tag{3}
$$
The upper bound follows by exposing each new tree. After $i$ trees the unused graph has $(n-1)(n-2i)/2$ edges, and AM–GM on its $n-1$ Laplacian eigenvalues on $\mathbf1^\perp$ gives the bound by matrix-tree. The lower bound has logarithm equal to the main term in (2) up to $O(\log n)$ by Stirling. The upper log is the left Riemann sum for $m\int_0^x\log(1-t)\,dt$ with mesh $2/n$, with error $O(n\log n)$ by monotonicity (integrate the last interval separately at $x=1$). This proves (2).

Now choose a uniform ordered disjoint list of $i$ trees, $1\le i\le cn$, and let $H$ be their union. All subsequent constants may depend on $c$. The generating polynomial of $H$ is proportional to the multiaffine part of $\tau(z)^i$. To see stability, polarize each edge variable into $i$ copies, specialize all but one copy to zero, and scale the remaining copy by $i$. Use [Borcea, Brändén and Liggett, Corollary 4.7 and Theorem 4.9](https://arxiv.org/abs/0707.2340) for polarization and negative association. The specialization is nonzero by (3). We will use the following consequences.

* The edge indicators are negatively associated, also after fixing any indicator. Counts on fixed edge sets have the law of a sum of independent Bernoulli variables by real-rootedness of the univariate generating function.
* For every function $f$ of the edge set, with any extension to sets one edge smaller,
$$
\operatorname{Var} f(H)\le \mathbb E\sum_{e\in H}(f(H)-f(H-e))^2 .
\tag{4}
$$
Indeed the down-up walk dropping a uniform edge and resampling conditionally has spectral gap at least $1/[i(n-1)]$ by [Anari, Liu, Oveis Gharan and Vinzant, Theorem 1.1](https://arxiv.org/abs/1811.01816). Homogeneous stable polynomials with nonnegative coefficients are strongly log-concave. Each nonzero partial derivative remains homogeneous stable, so along a real line in any direction through a positive point its restriction is real-rooted by homogeneity and stability in the positive direction. This gives nonpositive second derivative of the logarithm there. The walk's Dirichlet form is the expected conditional variance given the dropped set, bounded above using the extension to predict $f$.

Except with probability $e^{-\Omega_c(n)}$, the unused graph has Laplacian gap at least $b_c n$ for a fixed $b_c>0$. Indeed each cut of size $s\le n/2$ on the smaller side has mean unused count $(1-2i/n)s(n-s)$ and hence a lower-tail probability $e^{-\Omega_c(sn)}$ at half its mean, by the Bernoulli property. Sum over cuts and apply the graph Cheeger inequality $\lambda_2\ge h_{\rm edge}^2/(2\Delta_{\max})$ with expansion measured per vertex. Adding edges preserves the gap. In what follows negligible exceptional sets may be discarded in expectations of polynomially bounded quantities.

## 2. Centered moments of the used graph

Set $p=2i/n$, $h=n-2i$, $\Pi=I-\mathbf1\mathbf1^t/n$ and write
$$
Y_{uv}=\mathbf1_{uv\in H}-p\quad(u\ne v),\qquad Y_{vv}=0,
\quad d=Y\mathbf1,\quad D=\operatorname{diag}(d),\quad
A=L_H-2i\Pi=D-Y,\qquad V=\|d\|^2 .
$$
Here $p$ is the edge marginal, and $\sum d_v=0$. We record the estimates
$$
\begin{aligned}
\mathbb E V&=O(ni), & \operatorname{Var}V&=O(ni^2),\\
\mathbb E\operatorname{tr} A^4+\mathbb E\sum_v d_v^4+\mathbb E\|A d\|^2&=O(ni^2),\\
|\mathbb E\operatorname{tr} A^3|+|\mathbb E d^t A d|
 +|\mathbb E\operatorname{tr}(D A^2)|&=O(ni).
\end{aligned}
\tag{5}
$$
Degrees are Bernoulli sums with means $O(i)$, giving second and fourth centered moments $O(i)$ and $O(i^2)$ and signed third moment $O(i)$ by independence. For (4) applied to $V$, the squared change on removing $uv$ is $O(1+d_u^2+d_v^2)$. Summing costs $O(ni^2)$ in expectation since $\mathbb E[\deg_H(v)d_v^2]=O(i^2)$.

For the fourth trace, it suffices by the Schatten norm triangle inequality to bound $\mathbb E\operatorname{tr}Y^4=\sum_{uv}\mathbb E[(Y^2)_{uv}^2]$. Diagonal entries are $O(\deg_H(v)+np^2)$, with second moments $O(i^2)$. Off the diagonal the common-neighbor count has variance at most $np^2$ by negative association of the products on disjoint pairs of edges. Centering the factors adds a constant and two degree sums with coefficients $-p$, so the variance remains $O(np^2)$. Any two distinct adjacent edges have covariance of magnitude $O(p/n)$, and disjoint edges $O(p/n^2)$: all covariances are nonpositive and their sum against any fixed edge, excluding itself, equals $-p(1-p)$ by the fixed total. Use permutation symmetry within each class. Thus $|\mathbb E (Y^2)_{uv}|=O(p)$ off the diagonal, as needed.

To bound $\mathbb E\|Y d\|^2$, its mean vector has constant coordinate $\mathbb E V/n=O(i)$ by symmetry. Apply (4) coordinatewise. Removing $uv$ replaces $Y$ by $Y-E_{uv}-E_{vu}$ and $d$ by $d-e_u-e_v$ with centering held fixed, where $E_{uv}$ is a matrix unit. The squared norm of the change in $Yd$ is
$$
O(1+d_u^2+d_v^2+(Y^2)_{uu}+(Y^2)_{vv}).
$$
Summing over occupied edges costs $O(ni^2)$ in expectation as above. Together with the degree fourth moments this bounds $\mathbb E\|A d\|^2$.

For the signed cubic terms, write $Y_e=X_e-p$ with $X_e$ the indicator. For distinct $e,f,g$ we have
$$
|\mathbb E Y_e Y_f Y_g|\le |\operatorname{Cov}(X_e,X_f)|
+2\frac{|\operatorname{Cov}(X_e,X_g)\operatorname{Cov}(X_f,X_g)|}{p(1-p)}.
\tag{6}
$$
Indeed condition on $X_g$. The conditional covariance of $X_e,X_f$ is nonpositive. Their conditional centered means are $Y_g$ times the respective regression coefficients $\operatorname{Cov}(X_e,X_g)/(p(1-p))$ and similarly for $f$. The bound follows from total covariance and $|Y_g|\le1$. The bound is $O(p/n)$ generally and $O(p/n^2)$ when $e,f$ are disjoint.

Now $\mathbb E\operatorname{tr}Y^3=O(n^3p/n)=O(ni)$ by (6). In $d^t Y d$ each term is a centered product along a walk of length three. Those with four distinct vertices have disjoint outer edges, totaling $O(n^4 p/n^2)=O(ni)$. For three vertices the distinct-edge estimate or $Y_e^2=(1-2p)Y_e+p(1-p)$ gives $O(p/n)$ per term, and for two vertices $O(p)$ suffices. Finally $\operatorname{tr}(DY^2)=(1-2p)V$. Expanding the cubics in (5) now proves all the claims.

## 3. Identifying the degree variance by deleting one tree

Let $T$ be the final tree, $R=H-T$, $B=L_R-2(i-1)\Pi$, $a=\operatorname{diag} B$ (the vector of diagonal entries), $s=h+2$, and $t=d-a$. Conditional on $R$, $T$ is uniform among spanning trees of $G=K_n-R$ since each admissible last tree has the same number of ordered completions of $R$. In particular $L=L_G=s\Pi-B$. On the good event that $L$ has gap at least $b_c n$, write $L^+$ for its inverse on $\mathbf1^\perp$, zero on constants.

The number of tree edges at $v$ is a Bernoulli sum with parameters the eigenvalues on $\mathbf1^\perp$ of
$$
(L^+)^{1/2} L_{S_v}(L^+)^{1/2},
$$
where $S_v$ is the star of available edges at $v$. This follows by giving those edges weight $z$ in the matrix-tree determinant. One eigenvalue is one because $L_{S_v} e_v=L e_v$. All others are $O(1/n)$ by min-max since the second largest star eigenvalue is at most one. Thus conditional degree moments up to every fixed order are uniformly bounded, and the sum of conditional degree variances is $n-2+O(1)$: the sum of all means is $2(n-1)$, and after the $n$ unit parameters the sum of remaining squared parameters is $O(1)$.

Write $u=\operatorname{diag}L^+$. Summing the effective resistance of available edges at each vertex gives
$$
\mathbb E[t\mid R]=-Lu .
\tag{7}
$$
In fact the mean degree at $v$ is $\sum_{w\sim v}(u_v+u_w-2L^+_{vw})=2(1-1/n)-(Lu)_v$ by $LL^+=\Pi$. On the good event,
$$
\|Lu\|^2\le n^2\|L^+-\Pi/s\|_F^2=O(\operatorname{tr} B^2/n^2).
$$
Here the diagonal of $\Pi/s$ is constant and $\|L\|\le n$. For $C=L_T-2\Pi=A-B$, the degree bounds and the exponentially rare bad event give $\mathbb E\sum_v t_v^4+\mathbb E\operatorname{tr} C^4=O(n)$, using $0\preceq L_T\preceq 2\operatorname{diag}(\deg_T)$ and eigenvalue monotonicity. Hence $\mathbb E\operatorname{tr} B^2=O(ni)$ by (5) and $\operatorname{tr}Y^2=2i(n-1)(1-p)$. Combining (7) with the variance calculation gives
$$
\mathbb E\|t\|^2=n+O(1).
\tag{8}
$$

We detail the transfer of moment estimates from $H$ to $R$ because $R$ need not be uniform among unions of $i-1$ trees. We have
$$
\begin{aligned}
\mathbb E(\operatorname{tr}B^4+\sum a_v^4+\|Ba\|^2)&=O(ni^2),\\
|\mathbb E a^t B a|+|\mathbb E\operatorname{tr}(\operatorname{diag}(a) B^2)|&=O(ni).
\end{aligned}
\tag{9}
$$
The fourth powers follow by triangle inequalities. To bound $Ba=A d-A t-C a$, first use
$$
\|L_H t\|^2\le 2\sum_v \deg_H(v)^2t_v^2+
 2\sum_{v}\sum_{w\sim_H v}\deg_H(v)t_w^2.
$$
The first sum on the right is $O(ni^2)$ in expectation by fourth moments. For the second, Cauchy–Schwarz over directed edges bounds it by
$$(\sum_v \deg_H(v)^3)^{1/2}(\sum_w \deg_H(w)t_w^4)^{1/2}.$$
The expectations of the squares of the two factors are $O(ni^3)$ and $O(ni)$, respectively, using Cauchy–Schwarz and the eighth moment bound on $t_w$. The same calculation with $T,a$ instead of $H,t$ bounds $\mathbb E\|L_T a\|^2=O(ni^2)$, using $\mathbb E a_v^8=O(i^4)$ from the centered Bernoulli sums for $d_v$ and the tree moments. Thus the first line follows.

For the signed terms in (9), $\mathbb E|a^t C a|=O(ni)$ by the degree bound on $L_T$ and fourth moments. In comparing $a^t A a$ with $d^t A d$, use $\mathbb E|t^t A d|=O(ni)$ by (5), and $\mathbb E|t^t A t|=O(ni)$ by Cauchy–Schwarz and the preceding norm bound. Finally in the difference between $\operatorname{tr}(\operatorname{diag}(a)B^2)$ and $\operatorname{tr}(D A^2)$ every term contains a factor $C$ or $\operatorname{diag}(t)$. Use Schatten Hölder with exponents $2,4,4$, assigning the 2 to this factor, then the same Hölder inequality in expectation. This proves (9).

We now evaluate the cross term. Expanding the inverse on $\mathbf1^\perp$ gives, on the good event,
$$
L^+=\Pi/s+B/s^2+B^2/s^3+J,
\qquad J=B^3 L^+/s^3 .
$$
By (7),
$$
\mathbb E[a^t t]=-\mathbb E\|a\|^2/s+O(1).
\tag{10}
$$
Indeed in $-a^t L u$ the next two terms are $(a^t B a-a^t\operatorname{diag}(B^2))/s^2$, bounded in signed expectation by (9). The term $(Ba)^t\operatorname{diag}(B^2)/s^3$ is $O(ni^2/s^3)=O(1)$ in absolute expectation by (9). For the remainder, Schatten Hölder gives
$$
s|a^t\operatorname{diag}J|\le O(n^{-3})(\sum a_v^4)^{1/4}(\operatorname{tr}B^4)^{3/4}.
$$
Also $\|J\|_F\le O(n^{-3})\sqrt{\operatorname{tr}B^4}$ since $\|B\|=O(n)$, bounding the term $(Ba)^t\operatorname{diag}J$ in the same order in expectation. Exceptional contributions to the polynomial terms are exponentially small.

By exchangeability $\mathbb E[t\mid H]=d/i$. Thus $\mathbb E\|a\|^2=(1-2/i)\mathbb E V+\mathbb E\|t\|^2=\mathbb E V+O(n)$. Equations (8) and (10) imply
$$
\frac{\mathbb E V}{i}=\mathbb E[d^t t]=n-\frac{\mathbb E V}{h}+O(1),
\qquad
\boxed{\mathbb E V=\frac{in(n-2i)}{n-i}+O(i).}
\tag{11}
$$

## 4. Averaging the determinant

The exact ratio $p_{i+1}/p_i$ is the expectation, under the uniform disjoint list law above, of the fraction of trees avoiding $H$. By matrix-tree it equals
$$
(h/n)^{n-1}\,\mathbb E\det(I-A/h).
$$
Set $W=\operatorname{tr}A^2/(2h^2)$, $U=\operatorname{tr}A^3/(3h^3)$, $Q=\operatorname{tr}A^4/h^4$. On the good cut event of §1 all eigenvalues of $A/h$ lie in a fixed compact subinterval of $(-\infty,1)$. Since $\operatorname{tr}A=0$, the log determinant $z$ is at most $-bW$ for some $b>0$. Scalar Taylor bounds give $|z+W+U|=O(Q)$ and $|z+W|=O(\sqrt{WQ})$ by Cauchy–Schwarz. Expanding the exponential between $-W$ and $z$ now yields
$$
\det(I-A/h)=e^{-W}(1-U)+O(Q),
$$
since $W e^{-\min(b,1)W}$ is bounded. The determinant lies in $[0,1]$ even off this event by AM–GM.

By (5), $\mathbb E W=O(1)$, $\mathbb E Q+\operatorname{Var} W=O(i^2/n^3)$ (only $V$ varies in $\operatorname{tr} A^2$), and $\mathbb E U=O(i/n^2)$. Taylor expansion about $\mathbb E W$ costs $O(\operatorname{Var}W)$ for $\mathbb E e^{-W}$. For the cubic term use $|U|=O(\sqrt{WQ})$ and $\sqrt W |e^{-W}-e^{-\mathbb E W}|=O(|W-\mathbb E W|)$, the latter by the mean value theorem for bounded $W$ and directly for large $W$. Therefore
$$
|\mathbb E[(e^{-W}-e^{-\mathbb E W})U]|=O(\sqrt{\operatorname{Var} W\,\mathbb E Q}).
$$
It follows that
$$
\log\mathbb E\det(I-A/h)
=-\mathbb E W+O(i/n^2)
=-\frac{i}{h}-\frac{in}{2h(n-i)}+O(i/n^2)
$$
by (11) and $\operatorname{tr} A^2=V+2i(n-1)h/n$. Summing the log ratios proves (1), with the $i=0$ ratio equal to one.

**Credit and limits.** [Open Math Agents, 11 December](https://github.com/lefttosolve2/open-math-agents/blob/1aa5760b0ec80854494bc917fa93e8d2258635f8/proofs/mo-280443.lean) gives exact coefficient formulas for the MathOverflow questions, including the tree count. Our claim concerns growing-list asymptotics. When $n=2d$, $T_d(2d)$ counts the homogeneous cycle-free partitions of [Lippold, Staic and Stancu](https://arxiv.org/abs/2102.09422). It is also the arboricity polynomial of [Breuer and Klivans](https://arxiv.org/abs/2505.02822) evaluated at $d$ for $K_{2d}$, since each forest in such an edge coloring must have $2d-1$ edges. The earlier Wave 43.5 argument used sequential tree sampling and matrix-tree bounds. Here the multiaffine truncation gives concentration under the actual conditional law. The specific calculation is the variance identity (11) and the uniform determinant expansion using signed third moments. The capacity argument at the endpoint is a direct application of Gurvits's inequality. We claim neither a full exact enumeration nor mathematical priority beyond the literature checked.
