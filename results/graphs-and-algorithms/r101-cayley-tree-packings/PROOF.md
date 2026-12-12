# Disjoint Cayley trees at positive density to every order

**Research draft, 12 December 2026.** Proposed proof, unrefereed. This continues [the earlier packing estimate](Cayley-packing.md) on [MathOverflow 280443, question 1](https://mathoverflow.net/questions/280443/). The earlier logarithmic estimate left a bounded error at fixed positive density. Here we determine the resulting multiplicative factor. Our general expansion is analytic. We include an exact symbolic check of the small rational identities giving the explicit formula.

Let $T_k(n)$ count ordered lists of $k$ pairwise edge-disjoint spanning trees on $[n]$, and $P_k=T_k(n)/n^{k(n-2)}$. Define
$$
f_0(p)=-\frac{p}{2(1-p)}\left(1+\frac{1}{2-p}\right),\qquad
f_1(p)=-\frac{p(3p^4-21p^3+45p^2-37p+8)}{3(p-2)^3(p-1)^2}.
$$

**Theorem.** For any fixed $\epsilon>0$ and integer $b\ge 0$, uniformly for $0\le k\le (1-\epsilon)n/2$,
$$
\log P_k=\sum_{i=0}^{k-1}\left[(n-1)\log(1-p_i)+
\sum_{j=0}^b n^{-j}f_j(p_i)\right]+O_{b,\epsilon}(k n^{-b-1}),
\qquad p_i=2i/n.
$$
All $f_j$ are effectively computable rational functions regular on $[0,1)$. In particular taking $b=1$ gives a relative equivalent with relative error $O_\epsilon(k/n^2)$. When $2k/n\to x<1$ the multiplier missing from the $b=0$ estimate tends to $\exp(\tfrac12\int_0^x f_1(p)\,dp)$. The theorem does not cover the approach to saturation.

## 1. Random matrices

Throughout fix $1\le i\le(1-\epsilon)n/2$, $p=2i/n$, $q=1-p$, $h=nq$, and $\Pi=I-\mathbf1\mathbf1^t/n$. Take a uniform ordered packing of $i$ trees, with union $H$, last tree $T$ and remainder $R=H-T$. Existence follows, for example, from Nash-Williams and Tutte's packing theorem applied to $K_n$. Indeed a partition into $s$ classes has at least $(s-1)(n-s/2)$ crossing edges. Use graph letters also for adjacency indicators. Write $Y_e=H_e-p$, $Z_e=R_e-p$ with **the same centering**. The associated symmetric matrices have diagonal zero. Put
$$
d=Y\mathbf1,\quad D=\operatorname{diag}(d),\quad
A=D-Y=L_H-2i\Pi,\qquad B=A-L_T=L_R-2i\Pi.
$$
Thus $B$ is the Laplacian with weights $Z_e$. All constants below may depend on $\epsilon$ and fixed orders and patterns.

As in the earlier estimate the law of $H$ is strongly Rayleigh. Its generating polynomial is proportional to the multiaffine part of the $i$th power of the spanning-tree polynomial, stable by the matrix-tree theorem (the reduced Laplacian has positive definite imaginary part when all variables are in the upper half-plane). Polarize each variable into $i$ copies and set all but one copy to zero, scaling the survivor by $i$. This preserves stability by [Borcea, Brändén and Liggett, Corollary 4.7](https://arxiv.org/abs/0707.2340) and real specialization. Thus edge indicators are negatively associated by their Theorem 4.9. Their common mean is $p$.

We record two consequences. In estimates below, overwhelming probability means failure $O_L(n^{-L})$ for every fixed $L$.

* With overwhelming probability $\|A\|+\|B\|=O(\sqrt n\log n)$ in operator norm. For $D$ use the usual Hoeffding bound on each centered degree. For $Y$, every unit vector $x$ gives a centered sum $x^tYx$ with coefficients of squared sum at most two. Splitting positive and negative coefficients gives a tail bounded by $4e^{-c t^2}$ at $t>0$. Indeed on either group, products of nonnegative increasing functions, or of nonnegative decreasing functions, have expectation at most the product of means by negative association, so the independent Hoeffding argument applies. Use a $1/4$-net of size at most $9^n$. For $B$, condition on $R$. The tree $T$ is uniform in $G=K_n-R$, whose Laplacian on $\mathbf1^\perp$ is $hI-B$. Its smallest eigenvalue there is at least $h/2$ with overwhelming probability since $L_G\succeq L_{K_n-H}$. On this event the probability of containing any $r$ given edges is at most $(4/h)^r$ by the determinant formula below and Hadamard. Thus a union bound over vertices and sets of $\lceil\log n\rceil$ incident edges gives maximum tree degree $O(\log n)$ with overwhelming probability, and $\|L_T\|$ is at most twice that degree.
* For every fixed simple graph $F$ without isolated vertices put $\mu_F=\mathbb E\prod_{e\in F}Y_e$ and $\nu_F=\mathbb E\prod_{e\in F}Z_e$, with arbitrary distinct vertex labels. If $F$ contains an independent set of $a$ vertices, then $\mu_F=O_F(n^{-a/2})$. To see this, fix labels outside that set and average injectively over the remaining $a$ labels using permutation invariance. Each variable label $x$ contributes a factor $\prod_{y\in U}Y_{xy}$ for a fixed nonempty neighbor set $U$ amongst the fixed labels. Its sum over allowed $x$ has every fixed $L^r$ norm $O_r(\sqrt n)$. Indeed expand in products of $H_{xy}$. For a fixed subset of $U$ the uncentered products at different $x$ are negatively associated on disjoint edge sets, so their sum fluctuates on this scale by Hoeffding. The centered product itself has mean $O(1/n)$ because, by symmetry, the probability of a $t$-edge star is $\mathbb E[(\deg_H(x))_{\underline t}]/(n-1)_{\underline t}=p^t+O(1/n)$ by the degree variance bound and Taylor's formula. Impose injectivity by inclusion-exclusion on equalities. Each singleton block gives $O(\sqrt n)$ in fixed norms, each larger block gives $O(n)$ trivially. Apply Hölder, divide by the number of injections, and bound the factors on fixed labels by one.

## 2. A closed recurrence for every local pattern

Orient edges arbitrarily and let $b_e$ be the signed incidence vector. Given $R$, the probability of including $S$ in $T$ equals
$$
\prod_{e\in S}(q-Z_e)\det\left[b_e^t(hI-B)^{-1}b_f\right]_{e,f\in S}.
\tag{1}
$$
Inverses act on $\mathbf1^\perp$. This follows by adding formal weight increments to the available edges, applying the matrix determinant lemma in the matrix-tree formula and extracting their squarefree product.

**Local expansion.** Both moments $\mu_F,\nu_F$ admit expansions to any fixed order $K$ in $1/n$ with uniform remainder $O(n^{-K-1})$. Coefficients are rational functions of $p$ regular on $[0,1)$. Terms of degree less than $\lceil |F|/2\rceil$ vanish, where $|F|$ counts edges.

Here are the equations and proof. For nonempty $S\subseteq F$, let $M(F,S)$ be the expectation of (1) multiplied by $\prod_{e\in F-S}Z_e$. Define
$$
C_F=\sum_{\varnothing\ne S\subseteq F}M(F,S)=\mu_F-\nu_F.
$$
The equality follows by expanding $Y=Z+T$. Mark $e\in F$. Exchangeability gives $\mathbb E[T_e\mid H]=H_e/i$, hence
$$
\mu_F+p\mu_{F-e}=i\sum_{e\in S\subseteq F}M(F,S).
$$
In the term with $S=\{e\}$ separate the constant inverse approximation $I/h$, contributing $(2i/h)(q\nu_{F-e}-\nu_F)$. Rearranging gives
$$
\mu_F=p(C_F-q C_{F-e})+qi\sum_{e\in S\subseteq F}M^*(F,S),
\tag{2}
$$
where the star deletes just this constant approximation for the singleton.

Expand each inverse as $\sum_{j=0}^J B^j/h^{1+j}$, taking e.g. $J=2K+4$. By §1 the errors in the equations are $O(n^{-K-1})$, even after multiplying by $i$. On the exceptional set the true conditional probabilities are bounded and the truncations polynomially bounded. Each matrix step from a vertex $x$ chooses $z\ne x$, multiplies by $Z_{xz}$ and either stays at $x$ or goes to $z$ with a minus sign. Group choices by equalities of labels. With $r=|S|$, total power $j$ across the determinant, and $f$ fresh distinct labels beyond the original $v$ vertices, the factor is
$$
(n-v)_{\underline f}/h^{r+j},\qquad f\le j.
$$
The other factors come from signs, availability factors $q-Z_e$, and the remaining centered edges. Reduce repeated edges by $Z_e^2=pq+(1-2p)Z_e$, obtaining a finite linear combination of $\nu_{F'}$. Each such graph has at least
$$
|F'|\ge |F|-r+j-2(j-f)
\tag{3}
$$
edges. Indeed the $f$ steps introducing labels add new edges, and each other step can erase at most one existing edge. The prefactor costs at least $r+j-f$ powers of $1/n$ in $C_F$, or $r+j-f-1$ after multiplication by $qi$.

For clarity, consider the terms of cost zero. Only $r=1$, $f=j\ge1$ in the starred sum can occur. Every step stays in place, since a move to a fresh vertex cannot return to a prescribed endpoint without a nonfresh step. Thus at cost zero (2) has precisely
$$
\frac p2\sum_{x\in e}\sum_{j=1}^J q^{-j}
\left(q\nu_{F-e+S_j(x)}-\nu_{F+S_j(x)}\right),
\tag{4}
$$
where $S_j(x)$ adds $j$ new leaves at $x$. Discard isolated vertices. Edge counts never decrease, and the total cycle rank never increases. Terms of unchanged size have sum of absolute coefficients at most $p$.

We justify solving these equations by induction in $K$, simultaneously for all fixed graphs. At order zero use boundedness in place of previous expansions. Positive-cost terms use only lower orders, including all $C$ terms. In (4) substitute $\nu=\mu-C$. For a fixed starting pattern of cycle rank $g$, only finitely many graphs need be considered at the current order. Indeed with $m$ edges and cycle rank at most $g$ a graph has at least $m-g$ vertices. Deleting at most $g$ vertices to hit the nonforest edges of a spanning forest leaves a bipartite graph, so there is an independent set of size at least $(m-2g)/2$. For sufficiently large $m$ the bound in §1 is already $O(n^{-K-1})$. Solve downwards in edge count. At each size choose one marked edge per graph. The matrix of unchanged-size terms has row norm at most $p\le1-\epsilon$, hence subtracting it from the identity gives an inverse bounded by $1/\epsilon$ in maximum row norm. This preserves the uniform error and gives the stated rationality. The empty graph has moment one.

Finally, by (3) and the induction hypothesis, a positive-cost term from the starred sum can first contribute at order at least $\lceil(|F|+r+j)/2\rceil-1\ge\lceil |F|/2\rceil$, since $r+j\ge2$. For $C_F$ omit the minus one, and for $C_{F-e}$ replace $|F|$ by $|F|-1$. The same lower bound follows. The cost-zero system (4) therefore gives zero at order $K$ whenever $|F|>2K$, by descending size. This proves the local expansion and also allows computation using only patterns with at most $2K$ edges at that order. At $p=0$ the coefficients of $\mu_F$ vanish for every nonempty $F$ by (2).

## 3. From local patterns to a determinant

Matrix-tree gives the exact next-step ratio
$$
P_{i+1}/P_i=q^{n-1}\mathbb E\Delta,\qquad
\Delta=\det(I-A/h).
$$
Here $0\le\Delta\le1$ by the arithmetic-geometric mean inequality on $\mathbf1^\perp$, since $\operatorname{tr} A=0$. Define
$$
X_j=\frac{\operatorname{tr} A^j}{jh^j}\quad(j\ge2).
$$
Every fixed polynomial moment of these variables has an expansion to all orders. Indeed expand matrix products in $Y_e$, group by equality patterns of the vertex indices, reduce repeated edges, and use §2 to sufficiently high order to absorb the fixed powers of $n$ in the label counts. The same applies with any fixed additional polynomial in summed entries such as $V=\sum d_x^2$. A priori this gives Laurent expansions. A bound $O(n^a\log^C n)$ eliminates all powers strictly above $a$, by continuity of the leading rational coefficient along sequences $2i/n$ tending to any interior density, then by rational identity.

We give the required concentration details. For each fixed $j\ge2$, in every fixed finite $L^r$ norm,
$$
X_j=O(n^{1-j/2}\log^j n),\qquad
X_j-\mathbb E X_j=O(n^{-(j-1)/2}\log^{j-1}n).
\tag{5}
$$
The first follows from §1. For the second, clip each eigenvalue of $A$ to $[-M,M]$ with $M=C\sqrt n\log n$ before taking its $j$th power. Adding an edge increases $A$ in positive semidefinite order with trace increment two, so the sum of absolute changes in ordered eigenvalues is two. Thus the clipped statistic is $2M^{j-1}/h^j$-Lipschitz in Hamming distance. Use [Pemantle and Peres, Proposition 2.2 and Theorem 3.1](https://arxiv.org/abs/1108.0687) for a homogeneous strongly Rayleigh law of rank $i(n-1)\le n^2$, which bounds each fixed centered norm by a constant times $n$ times the Lipschitz constant. Clipping has negligible effect by §1.

Consequently $\mathbb E X_2=O(1)$ and $\mathbb E X_3=O(n^{-1})$ by integral powers. For any desired order $b$, truncate $\log\Delta$ on the event in §1 at $-S=-\sum_{j=2}^{2b+6}X_j$. The omitted tail is $O(n^{-b-1})$ by the norm bound and scalar Taylor series. Expand $e^{-S}$ about $\mathbb E S$ through degree $2b+3$. The derivatives are bounded along this segment on that event because $\log\Delta\le0$ and $\mathbb E S=O(1)$. By (5) the expected remainder is $O(n^{-b-1})$, and exceptional events cost less than any power for $\Delta$ and all polynomial terms. Hence
$$
\log\mathbb E\Delta=-\mathbb E S+
\log\left(1+\sum_{r=2}^{2b+3}\frac{(-1)^r}{r!}
\mathbb E(S-\mathbb E S)^r\right)+O(n^{-b-1}).
$$
The argument of the logarithm is $1+o(1)$. This proves the claimed all-orders algorithm. Its coefficients vanish at zero since every positive-degree trace product reduces to a sum of moments of nonempty patterns or terms containing $pq$ from edge reduction. Thus the $i=0$ ratio is included. In particular
$$
\log\mathbb E\Delta=-\mathbb E(X_2+X_3+X_4)
+\tfrac12\operatorname{Var}X_2+O(n^{-2}),
\tag{6}
$$
using (5) and integral powers for the omitted terms.

## 4. Evaluation through the first correction

Set $u=pq$, $a=1-2p$, $v=u/(2-p)$,
$$
c=\frac{p q^2}{p-2},\qquad
d_* =\frac{2p(p-1)(p^3-6p^2+10p-6)}{(p-2)^3}.
$$
We record the small identities from §2. The $1/n$ coefficient of $\mu_F$ is $c$ for two adjacent edges and zero otherwise. The $1/n^2$ coefficients of $\mu_F$ are

| Pattern | Coefficient |
|---|---|
| Two adjacent edges | $d_*$ |
| Two disjoint edges | $-2p^2(p-1)/(p-2)$ |
| Three-edge star | $4p q^4/(p-2)^2$ |
| Three-edge path | $2p^2(p-1)^3/(p-2)^2$ |
| Triangle | $p(p-1)^3(p^2+2p+4)/(p-2)^2$ |
| Four edges | $c^2$ times the number of pairings into adjacent pairs |
| Other | $0$ |

For reproducibility [cayley/verify.py](cayley/verify.py) substitutes this table directly in (2) for every simple graph of one through four edges and every marking, checking rational identities in $p$ with SymPy. This finite check is part of the proof of the displayed simplification. In detail, `walk` uses each old label or the next unused label, with the two signed choices per Laplacian step. `detwalk` expands along the first row recursively, choosing endpoints with the incidence signs. `expansion` multiplies by the falling factorial for fresh labels, availability factors, and inverse powers of $h$. By (3) only $r+j\le 2K+2-|F|$ is needed for the starred sum, or $r+j\le2K-|F|$ for $C_F$. The identities suffice by uniqueness of the system in §2. The general algorithm of §§2–3 does not require the table.

Using $Y_e^2=u+aY_e$ and $u+c=v$, the degree moments give
$$
\begin{aligned}
\mathbb E V&=n^2v+n v_1+O(1),&v_1&=-u-3c+d_*,\\
\mathbb E\sum_x d_x^3&=n^2 m_3+O(n),&m_3&=au+3ac+4p q^4/(p-2)^2,\\
\mathbb E\sum_x d_x^4&=3n^3v^2+O(n^2).
\end{aligned}
$$
For the last identity the leading contributions come from multiplicity patterns $(2,2),(2,1,1),(1,1,1,1)$, giving $3u^2,6uc,3c^2$. Consequently
$$
\begin{aligned}
\operatorname{tr} A^2&=V+n(n-1)u,\\
\mathbb E\operatorname{tr} A^3&=n^2(m_3+3av)+O(n),\\
\mathbb E\operatorname{tr} A^4&=n^3(3v^2+4uv+2u^2)+O(n^2).
\end{aligned}
\tag{7}
$$
Indeed $(Y^2)_{xx}=(n-1)u+ad_x$, and $\mathbb E\operatorname{tr}Y^3=O(n)$ by the triangle estimate. In the fourth power, $\mathbb E\operatorname{tr}DYDY=O(n^2)$ by reducing the squared edge, using $\sum d_x=0$ and expanding $d^tYd$ over walks of length three. Those with four vertices cost $O(n^{-2})$ per walk, those with three vertices $O(n^{-1})$, and the rest are bounded. Also $\mathbb E\operatorname{tr}DY^3=O(n^2)$ by the triangle with an extra incident edge, costing $O(n^{-2})$ on four vertices and $O(n^{-1})$ on three. In $\operatorname{tr}Y^4$ four distinct vertices give $O(n^2)$ in total, and the two types with three vertices each give $n^3u^2+O(n^2)$ by edge reduction.

### Variance by taking one more tree

Write $\operatorname{Var}V=n^3w(p)+O(n^2)$ using (5), (7) and the Laurent expansion. Weight the law of $H$ by $\Delta/\mathbb E\Delta$, writing $\mathbb E_*$ for expectation. This is precisely the distribution of the first $i$ trees' union in a uniform packing of length $i+1$. Then
$$
\mathbb E_*V=\mathbb E V-\frac{\operatorname{Var} V}{2h^2}+o(n).
\tag{8}
$$
Indeed $\Delta/\mathbb E\Delta=1-(X_2-\mathbb E X_2)+O_{L^2}(n^{-1}\log^C n)$ by the first-order Taylor argument of §3 and (5). Multiply by $V-\mathbb E V$ and use Cauchy-Schwarz. The tilted density is bounded by a constant, so overwhelming-probability bounds persist.

Conditionally add a uniform spanning tree of the complement. Let $t$ be its degree vector minus $2(1-1/n)\mathbf1$, so $d$ becomes $d+t$. On the good event of §1, if $L=h\Pi-A$ is the available Laplacian and $z=\operatorname{diag}(L^+)$, then
$$
\mathbb E[t\mid H]=-Lz=-d/h+O_{\ell^2}(n^{-1/2}\log^2 n).
$$
The first equality follows by summing $z_x+z_y-2L^+_{xy}$ over available neighbors and using $LL^+=\Pi$. For the second use $L^+=\Pi/h+A/h^2+O_{\rm op}(\|A\|^2/h^3)$, then $\|d\|\le\sqrt n\|A\|$. Furthermore $\mathbb E[\|t\|^2\mid H]=n+O(\log^2 n)$. To see this, the degree at $x$ is a sum of independent Bernoulli variables with parameters the eigenvalues on $\mathbf1^\perp$ of $(L^+)^{1/2}L_{S_x}(L^+)^{1/2}$ for the available star $S_x$, by weighting those edges in matrix-tree. One parameter is one by $L_{S_x}e_x=Le_x$, and all the others are $O(1/n)$ by min-max since the second star eigenvalue is at most one. Sum the variances over vertices using total mean $2(n-1)$, then include the squared conditional mean.

Thus if $\mathbb E_{i+1}$ denotes the new packing law,
$$
\mathbb E_{i+1}V-\mathbb E V
=n\left(1-2v/q-w/(2q^2)\right)+o(n)
$$
by (8). On the left $V$ uses the corresponding centering for each packing. Replacing $p$ by $p+2/n$ in its expansion gives $2nv'(p)+O(1)$, allowing a slightly smaller fixed margin. Consequently $w=2q^2(1-2v/q-2v')=2v^2$ by continuity over densities.

Finally (6) and (7) give $f_0=-(v+u)/(2q^2)$ and
$$
f_1=-\frac{v_1-u}{2q^2}-\frac{m_3+3av}{3q^3}
-\frac{3v^2+4uv+2u^2}{4q^4}+\frac{v^2}{4q^4}.
$$
Simplifying gives the formula at the start. Summing the log ratios proves the theorem.

See the [source notes and replay instructions](cayley/SOURCES.md) and [joint degree limit](cayley/DEGREES.md).

The [endpoint proof](cayley/endpoint.md) and [orientation argument](cayley/saturation.md) obtain the order-$n$ correction to the logarithm relative to the factorial ratio uniformly through maximum packing, with error $o(n)$. The all-orders expansion above still requires a fixed gap from saturation.
