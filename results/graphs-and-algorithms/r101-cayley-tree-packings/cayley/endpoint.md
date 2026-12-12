# Disjoint Cayley trees up to a diverging residual degree

This continues the [packing estimate](../Cayley-packing.md). Only its fixed-density estimate through bounded logarithmic error is needed. The new steps are a capacity comparison between two packing sizes and a determinant bound for sparse unused graphs. In particular we allow their average degree to grow arbitrarily slowly, even when connectivity cannot be assumed.

Let $P_k$ be the probability that $k$ independent uniform spanning trees on $[n]$ are edge-disjoint. Put
$$
m=\binom n2,\quad p=2k/n,\quad h=n-2k,\quad r=m-k(n-1),\quad
B_k=\frac{m!}{r!m^{m-r}},\qquad
F(p)=\frac p4+\frac12\log\frac{2}{2-p}.
$$

**Theorem.** For every sequence $0\le k\le\lfloor n/2\rfloor$ with $h\to\infty$,
$$
\log(P_k/B_k)=nF(p)+o(n).
$$
Uniformly through the endpoint,
$$
nF(p)-o(n)\le\log(P_k/B_k)\le O(n).
$$
In particular at maximum packing the logarithmic gain over $B_k$ has order $n$, with liminf after division by $n$ at least $1/4+(\log 2)/2$. The companion [saturation argument](saturation.md) determines the same linear coefficient for bounded $h$.

For fixed $0<\delta<1$, the first formula with $O_\delta(1)$ error holds for $p\le1-\delta$ by the earlier estimate. Indeed the left Riemann sum for $(n-1)\log(1-2i/n)$ differs from $\log B_k$ by $-(n/2)\log(1-p)+O_\delta(1)$ by the trapezoid rule and Stirling. The remaining summand is
$$
-1/(1-x)+1/2+1/(2-x),\qquad x=2i/n,
$$
which integrates to give the stated formula after cancellation.

## 1. Transferring a lower bound

For any $0<i<k$ let $H$ be the union of a uniform ordered packing of $i$ trees, $U=K_n-H$, and temporarily write $h=n-2i$, $q=h/n$, $r_i=m q$. The generating polynomial $A(z)=\mathbb E\prod_{e\in H}z_e$ is multiaffine real stable by polarization as in the earlier proof. With $\tau$ the tree polynomial set
$$
D(y)=\left(\tau(y)/n^{n-2}\right)^{k-i}\left(\sum_e y_e/m\right)^r .
$$
This too is stable. The capacity of $A(z)D(y)$ for exponent $1-q$ on each $z_e$ and $q$ on each $y_e$ is one. Here capacity is the infimum over positive inputs of the polynomial divided by the specified monomial. Use weighted AM–GM and the mean exponents from symmetry.

The following bound is a special case of [Anari and Oveis Gharan, Theorem 1.1, equation (3)](https://arxiv.org/abs/1702.02937), applied to the generating polynomial of the complement $U$ and $D$ with every coordinate of $\alpha$ equal to $q$. We give the short specialized argument for clarity.

We show directly that applying $\partial_{z_e}+\partial_{y_e}$ and then setting those two variables to zero loses at most a factor $(q/e_{\rm nat})^q$ in capacity, with $e_{\rm nat}=\exp(1)$, meaning the new capacity is at least this factor times the old one. Stability persists by identifying the variables, differentiating and specializing. The remaining $z$ variables are still multiaffine.

Indeed freeze all other inputs at positive values and write the bivariate polynomial $a(y)+zb(y)$. For positive $y$, $a'b-ab'\ge0$ since $a/b$ maps the upper half-plane into its closure by stability (the root in $z$ is $-a/b$). Thus the logarithmic derivative of $b$ is at most that of $a$. Both are real-rooted with nonnegative coefficients, by specialization and differentiation. First assume $a_0=a(0)>0$, $b_0=b(0)>0$ and $t=a'(0)/a_0>0$. Concavity of their logarithms bounds the polynomial above by $(a_0+zb_0)\exp(ty)$. Consequently its bivariate capacity is at most
$$
\frac{a_0^q b_0^{1-q}}{q^q(1-q)^{1-q}}(e_{\rm nat}t/q)^q
\le (e_{\rm nat}/q)^q (b_0+a'(0)).
$$
The last inequality is weighted AM–GM. Zero constant terms are treated by translating $y$ by a positive amount and then passing to the limit, since translation can only increase capacity. If $a$ or $b$ vanishes identically the capacity is zero by varying $z$. If $a$ is constant then $b$ is constant by the derivative inequality and capacity is zero by varying $y$. Dividing by the remaining monomial and taking infima proves the claim.

After all coordinates this gives the squarefree coefficient
$$
\frac{P_k}{P_i}\frac{r!}{m^r}\ge (q/e_{\rm nat})^{r_i}.
$$
By Stirling,
$$
\log(P_k/B_k)\ge \log(P_i/B_i)-O(\log n).
\tag{1}
$$

## 2. Sparse degree variance without a spectral gap

For the rest of the proof $n/4\le i<n/2$ and $h=n-2i\ge2$. Use $H,U$ as above. Write $d_x=\deg_U(x)-h$ and $V=\sum d_x^2$. We prove
$$
\mathbb E V\ge nh-O(nh^{3/5}+h^2).
\tag{2}
$$
The unused edge set is homogeneous strongly Rayleigh by complementation (invert and negate the variables and multiply by their product, correcting the global sign). Thus its degrees are Bernoulli sums with mean $h-h/n$. In particular $\mathbb E|d_x|^j=O_j(h^{j/2})$ for each fixed $j\ge2$, and the tails at $K=h^{3/5}$ beat every power of $h$. We also use
$$
\mathbb E\sum_x |(U d)_x|=O(nh)
\tag{3}
$$
where $U$ denotes adjacency. To verify it, the mean coordinate is $\mathbb E\sum_x (d_x+h)d_x/n=O(h)$ by symmetry and $\sum d_x=-h$. Apply the down-up Poincaré inequality (4) of the earlier estimate to $Ud$ coordinatewise under the unused law. Removing an edge $xy$ changes this vector by squared norm
$O(1+d_x^2+d_y^2+\deg_U x+\deg_U y)$, since $d$ loses two unit vectors. Summing over occupied edges costs $O(nh^2)$ in expectation by the degree moments. Cauchy–Schwarz gives (3).

Let $T$ be the last tree and $G=U+T$. Conditionally on $G$, $T$ is uniform in $G$, which is connected. Set $t_x=\deg_T(x)-2$, $a=d+t$ and $\mu_x=\mathbb E[\deg_T(x)\mid G]$. We claim
$$
\mathbb E\sum_x |\mu_x-2-d_x/h|=O(n/h).
\tag{4}
$$
In fact the mean degree is the sum of effective resistances over incident edges of $G$. On constants-perpendicular, the scalar tangent inequality gives
$$
L_G^{-1}\succeq 2I/h-L_G/h^2.
$$
Keep only edges of $U$. For $xy\in U$ their resistances are at least
$$
2/h-(d_x+d_y+2+\deg_T(x)+\deg_T(y))/h^2.
$$
Summing first at $x$ gives $2+d_x/h$ up to an error bounded in absolute value by
$$
h^{-2}\left(d_x^2+|(Ud)_x|+(2+\deg_T(x))\deg_U(x)+
\sum_{y\sim_U x}\deg_T(y)\right).
$$
Its expected sum is $O(n/h)$ by (3) and $\mathbb E[\deg_T(x)\mid U]=(n-1-\deg_U(x))/i\le4$ by exchangeability. This controls the negative part in (4), and the signed sum equals $-1$.

We need a lower bound on the conditional variances. Given $G$, each tree degree is a Bernoulli sum with parameters the eigenvalues of
$$
K_x=L_G^{-1/2}L_{S_x}L_G^{-1/2}
$$
on constants-perpendicular, where $S_x$ is the available star, by weighted matrix-tree. One eigenvalue is one because $L_{S_x}e_x=L_G e_x$. Let $P$ project onto the eigenspaces of $L_G$ there with eigenvalue at least $h/2$. Then
$$
\mathbb E\operatorname{rank}(I-P)=O(n/h)
$$
by $L_G\succeq L_U$ and $\mathbb E\operatorname{tr}(L_U-hI)^2=O(nh)$ even on the full space. The compression $P K_x P$ has second eigenvalue at most $2/h$ by min-max and the star spectrum. For a positive contraction $K$,
$$
\operatorname{tr} K^2-\operatorname{tr}(P K P)^2\le2\operatorname{tr}((I-P)K)
$$
by block expansion. Since $\sum_x K_x=2I$, the sum of expected traces of the squares is at most $n+O(n/h)$. Subtracting from the total mean gives
$$
\mathbb E\sum_x\operatorname{Var}(t_x\mid G)\ge n-O(n/h).
\tag{5}
$$

Let $\phi$ clip to $[-K,K]$. We have
$$
\mathbb E\sum_x (\phi(a_x)-\phi(d_x))t_x\ge n-O(n/h).
\tag{6}
$$
Indeed every summand is nonnegative, and equals $t_x^2$ if $|d_x|,|t_x|\le K/2$. Ignore vertices with $\mu_x>4$. Their expected total conditional variance is $O(n/h)$, since their means sum to this order in expectation by (4) and $\mathbb E d_x^2=O(h)$. Explicitly on this event $\mu_x\le 4|\mu_x-2-d_x/h|+4(|d_x|/h-1)_+$. On the remaining vertices the conditional Bernoulli sums have bounded moments of every fixed order. The loss of $t_x^2$ on the two tail events is therefore $O(1/h)$ per vertex by Cauchy–Schwarz and the degree tail bound. Apply (5).

Since $a_x=\deg_G(x)-h-2$ is fixed given $G$, (4) gives
$$
\mathbb E\sum_x\phi(a_x)t_x
\le \mathbb E V/h+O(nK/h+n/\sqrt h).
$$
Here $\phi(a_x)d_x\le d_x^2+|d_xt_x|$, and conditioning on $U$ bounds the conditional absolute first moment of $t_x$ by six. Conversely
$$
\left|\mathbb E\sum_x\phi(d_x)t_x\right|\le
\frac1i\mathbb E\sum_x |d_x|\,|d_x+1|=O(h)
$$
by exchangeability. Combining with (6) proves (2).

## 3. Averaging the determinant

We claim, with absolute implied constants, that for $n/4\le i$ and $2\le h=n-2i$,
$$
\log(P_{i+1}/P_i)\le(n-1)\log(h/n)-n/h+O(1+n/h^{6/5}).
\tag{7}
$$
The ratio divided by $(h/n)^{n-1}$ equals the expected determinant of $I+X/h$, with $X=L_U-hI+(h/n)\mathbf1\mathbf1^t$, by matrix-tree. The matrix $I+X/h$ is positive semidefinite and $\operatorname{tr}X=0$. Let $S$ consist of vertices with $|d_x|\le K$, and write $X_S$ for the principal submatrix. By Fischer's determinant inequality on $S$ and singleton blocks elsewhere, followed by $\log(1+t)\le t$ outside $S$ and $\log(1+t)\le t-t^2/2+t^3/3$ on $S$,
$$
\log\det(I+X/h)\le-\operatorname{tr} X_S^2/(2h^2)+\operatorname{tr} X_S^3/(3h^3).
$$
The singular case is automatic. In either trace of degree $j=2,3$ removing the rank-one term costs $O(h^j)$, since it has norm at most $h$ and the remaining matrix $Z=\operatorname{diag}(d_x:x\in S)-U_S$ has norm $O(h)$ by row sums. We have
$$
\operatorname{tr} Z^3\le nK^3+3nK(h+K)
$$
by expansion, since the adjacency cube has nonnegative trace. Also
$$
\operatorname{tr} Z^2\ge h(n-1)+\sum_{x\in S}d_x^2-2\sum_{x\notin S}\deg_U(x)
\ge h(n-1)+\sum_x\psi(d_x).
$$
Take $\psi(z)=z^2$ on $|z|\le K/2$, $-2(h+|z|)$ on $|z|\ge K$, with linear interpolation in $|z|$ between. Its Lipschitz constant is $O(K)$ since $K^2\ge h$. The expected sum differs from $\mathbb E V$ by $O(n)$ by the degree tails.

By [Pemantle and Peres, Proposition 2.2 and Theorem 3.1](https://arxiv.org/abs/1108.0687) applied to the homogeneous strongly Rayleigh unused law of rank $h(n-1)/2$, the statistic $W=\sum_x\psi(d_x)/(2h^2)$ has centered two-sided Gaussian tails at scale $O(\sqrt{nh}\, K/h^2)$, as changing one edge affects only two degrees. Integrating the tail gives
$$
\log\mathbb E\exp(-W)\le -\mathbb E W+O(1+nK^2/h^3).
$$
Combining these inequalities with (2) gives (7).

Finally
$$
\log(B_{i+1}/B_i)=(n-1)\log(h/n)+
\sum_{j=0}^{n-2}\log(1-2j/(h(n-1)))
=(n-1)\log(h/n)-n/h+O(1+n/h^2).
$$
Taylor expansion suffices for $h\ge3$, and Stirling handles $h=2$. Therefore from $i_0=\lfloor (1-\delta)n/2\rfloor$ with fixed $0<\delta<1/2$ to any $k>i_0$, the total increase in $\log(P_k/B_k)$ is at most
$$
O\left(\delta n+n/(1+n-2k)^{1/5}\right).
$$
Equation (1) bounds any decrease by $O(\log n)$. The fixed-density estimate at $i_0$, continuity of $F$, and then $\delta\downarrow0$ prove all assertions.
