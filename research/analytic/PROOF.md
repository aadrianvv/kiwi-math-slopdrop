# Sums of squares for the discriminants of all derivatives

**Research draft, 12 December 2026.** Unranked method note on Conjectures 1.1 and 6.5 of [Riener and Shapiro, v3](https://arxiv.org/abs/2605.25743v3) (RS). Both conjectures and the same Gram row count already appear in [the 27 November public proof](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/riener-2605.25743-conjHermite/PROOF.md). We withdraw our previous placement for the ordinary theorem. The directional extension is considered separately.

Let $P(t)=\prod_{i=1}^n(t-x_i)$ and $2\le r\le n$. Write
$$
F(t)=e_r(t\mathbf1-x)=P^{(n-r)}(t)/(n-r)!,
\qquad c=n-r+1,
$$
where $e_j$ denotes the elementary symmetric polynomial of degree $j$. For the roots $\theta$ of $F$, counted with multiplicities, put $s_q=\sum_\theta\theta^q$, including $s_0=r$.

**Theorem.** The ordinary Hermite matrix $H=(s_{p+q})_{0\le p,q<r}$ has a polynomial Gram factorization over $\mathbb R[x_1,\ldots,x_n]$ with $\binom n{r-1}$ rows. In particular $\operatorname{disc}(P^{(n-r)})$ is a sum of squares of polynomials in the root differences, for every $n,r$. The same Gram formula works for moment matrices of arbitrary size.

The key is a two-variable identity for [Kummer's pencil](https://arxiv.org/abs/2008.13452v2). Extracting Laurent coefficients gives a single formula for all moments. The proof in Sections 1–2 is self-contained. Section 3 gives explicit factors for the centered outlier limit of RS in every degree, and Section 4 propagates their obstruction to square graphs. The [companion note](directions.md) treats the stronger directional Hermite matrices, including derivative relaxations of the positive semidefinite cone.

## 1. A two-variable identity

Index rows by the $(r-1)$-subsets $S$ of $[n]$. Let $m_S(y)=\prod_{i\in S}y_i$, let $m$ be the column of these monomials, and let $w$ be the all-ones vector of the same size. We use the pencil in Kummer, Remark 5.7,
$$
L(y)_{S,T}=\frac{\sum_{i\notin S\cup T} y_i}{r-|S\cap T|}.
$$
It satisfies $L(y)m(y)=w e_r(y)$. Indeed, in row $S$ the monomial indexed by an $r$-set $A$ occurs once for each $i\in A\setminus S$ with $T=A\setminus\{i\}$, each time with weight $1/|A\setminus S|$.

Put $m_t=m(t\mathbf1-x)$. Since $F'(t)=c w^\top m_t$, symmetry and linearity give
$$
\frac{F(t)F'(u)-F'(t)F(u)}{t-u}
=c m_t^\top L(\mathbf1)m_u. \tag{1}
$$
In fact, subtract the evaluations of $m_t^\top L(y)m_u$ at $y=t\mathbf1-x$ and $y=u\mathbf1-x$. This step uses the full pencil identity. Merely knowing the value of (1) on the diagonal would not determine its left side.

Define the polynomial columns
$$
v_q=[t^{-q-1}]\frac{m_t}{F(t)}\qquad(q\ge0),
$$
using Laurent expansion at infinity. The leading coefficient of $F$ is the constant $\binom nr$, so these entries are rational-coefficient polynomials, homogeneous of degree $q$ by scaling. Divide (1) by $F(t)F(u)$. The logarithmic derivative formula turns the left side into
$$
\sum_\theta \frac1{(t-\theta)(u-\theta)}.
$$
Comparison gives
$$
s_{p+q}=v_p^\top G v_q,\qquad G=c L(\mathbf1). \tag{2}
$$
This argument allows repeated roots.

## 2. Positive factors and the discriminant

Here is a direct proof of positivity that also prepares the limiting formula. Put $N=\binom n{r-1}$ and $\Pi=I-ww^\top/N$. For $0\le j<r$ let $U_j$ have rows indexed by $j$-sets $J$, columns by $(r-1)$-sets $S$, and entries $\mathbf1_{J\subseteq S}$. Write $(r)_h=r(r-1)\cdots(r-h+1)$ for falling factorials.

For $a=|S\cap T|$ the entry of $G$ is $c(n-2r+2+a)/(r-a)=c(c+1)/(r-a)-c$. Also
$$
\frac1{r-a}=\sum_{j=0}^a \binom aj\frac{j!}{(r)_{j+1}},
$$
by integrating $z^{r-1}(1+(1-z)/z)^a$ from zero to one. The binomial coefficients are the entries of $U_j^\top U_j$. On $w^\perp$ the constant terms disappear. On the span of $w$ we have $G w=c\binom nr w$ by the pencil identity at $\mathbf1$. Thus
$$
G=\frac{c^2}{r}ww^\top+
 c(c+1)\sum_{j=1}^{r-1}\frac{j!}{(r)_{j+1}}\Pi U_j^\top U_j\Pi. \tag{3}
$$
In particular $G$ is positive definite since $U_{r-1}=I$. A constant square root in (2) gives the claimed row bound. Alternatively, (3) supplies rational factors with positive rational weights. For $V=(v_0,\ldots,v_{r-1})$, the first term in $V^\top G V$ equals $(s_p s_q/r)_{p,q}$ since $c w^\top v_q=s_q$.

The Vandermonde determinant gives $\det H=\prod_{i<j}(\theta_i-\theta_j)^2$. Cauchy–Binet writes this as the sum of squares of maximal minors of $G^{1/2} V$. The discriminant of the actual derivative includes the further square $((n!/r!)^{r-1})^2$. Translating all $x_i$ by the same amount translates all $\theta$ equally, so replacing every $x_i$ by $x_i-x_n$ in the square factors gives the required identity in differences. This proves the theorem.

## 3. All centered outlier factors

Fix $M$ outliers $a_i$, put $A=\sum_i a_i$, $D=d/dz$, and set
$$
K_d^{(J)}(z)=\prod_{i\in[M]\setminus J}(1-a_iD)(z+A)^d,
\qquad K_r=K_r^{(\varnothing)}.
$$
For $|J|=j<r$, put $a_J=\prod_{i\in J}a_i$ and
$$
\ell_{J,q}=[z^{-q-1}]\frac{K_{r-1-j}^{(J)}(z)}{K_r(z)}.
$$
These are polynomials with $\ell_{J,q}=0$ for $q<j$ and $\ell_{J,j}=1$. Writing $b_q$ for the power sums of the roots of $K_r$, one gets
$$
 b_{p+q}-\frac{b_p b_q}{r}
 =\sum_{j=1}^{r-1} j!(r)_{j+1}
 \sum_{\substack{J\subseteq[M]\\|J|=j}}
 a_J^2\ell_{J,p}\ell_{J,q}. \tag{4}
$$
The factor $j!$ converts the subset sum to the ordered tuples of RS, Appendix B. This gives a generating function for their proposed pattern and finite-$n$ factors converging to it.

To prove (4), pad the $a_i$ with zeros and take $x_i=a_i-A/n$. Set $y_i=(z+A)/n-a_i$. The monic polynomial for the roots scaled by $n$ is $n^r F(z/n)/\binom nr$. For any fixed $j$-set $J$ and fixed $d$,
$$
e_d(y_{[n]\setminus J})\longrightarrow K_d^{(J\cap[M])}(z)/d!.
$$
Indeed, the generating product $\prod_{i\notin J}(1+h y_i)$ converges coefficientwise in $h$ to $\exp(h(z+A))\prod_{i\in[M]\setminus J}(1-ha_i)$. Thus the scaled monic polynomial tends to $K_r$ and its power sums tend to $b_q$.

For scaled moments the row indexed by $J$ of $\sqrt{c(c+1)} U_j v_q$ becomes
$$
R_{J,q}^{(n)}=\frac{\sqrt{c(c+1)}}n [z^{-q-1}]
\frac{\big(\prod_{i\in J}y_i\big)e_{r-1-j}(y_{[n]\setminus J})}{e_r(y)}.
$$
Indeed substitution $t=z/n$ in the Laurent coefficient contributes $n^{q+1}$ and the moment scaling requires $n^q$. For $J\subseteq[M]$ this row converges to $(-1)^j a_J (r)_{j+1}\ell_{J,q}$. For $J$ containing $h\ge1$ padded indices it is $O(n^{-h})$, uniformly for fixed $p,q,r,M,a$. The denominator has leading coefficient tending to $1/r!$, so Laurent coefficient extraction preserves these estimates. There are $O(n^h)$ such sets, hence their total contribution to the products of rows vanishes. The row sums are bounded, and $U_j\Pi$ centers the rows of $U_j$ by their common average over $J$ (each column sum is $\binom{r-1}j$). Centering changes the inner product by $O(1/\binom nj)$ for $j\ge1$. Passing to the limit in (2)–(3) proves (4).

## 4. Square graphs still fail in all terminal degrees at least four for large derivative order

Write $\Delta_{n,r}=\det H$. A square-graph certificate is a nonnegative combination of symmetrizations of products of squared pairwise differences. RS, Theorem 4.2, rules this out for $r=4$ and $n\ge23$. The same obstruction applies **whenever $r\ge4$ and $n-r\ge19$**.

In fact for $r\ge3$ one has
$$
[x_n^{2r-2}]\Delta_{n,r}=(r/n)^{2r-2}\Delta_{n-1,r-1},
\qquad \deg_{x_n}\Delta_{n,r}=2r-2.
$$
To see this, the monic $F/\binom nr$ is affine in $x_n$ with coefficient $-(r/n)e_{r-1}(t\mathbf1-x_{[n-1]})/\binom{n-1}{r-1}$. For distinct real remaining roots this last polynomial has $r-1$ simple roots by Rolle's theorem. As $x_n\to+\infty$, one root of the monic polynomial tends to each of those roots by continuity at simple zeros after division by $x_n$. The remaining root is $(r/n)x_n+O(1)$ by the sum of roots. This proves the coefficient and degree statements on an open set and hence identically.

In a nonnegative square-graph decomposition the highest powers of $x_n$ cannot cancel, since the leading coefficient of each labeled product is the nonnegative product obtained by deleting vertex $n$ and its incident edges. Taking the top coefficient and averaging over permutations of the remaining vertices therefore passes membership from $(n,r)$ to $(n-1,r-1)$. Iterating gives the assertion from the quartic case. This leaves the smaller derivative orders in the higher-degree square-graph question open here.

## Scope and credit

[Sottile and Mukhin's first-derivative question as recorded by Alexandersson and Shapiro](https://arxiv.org/abs/1104.0589) was answered by Sanyal, Sturmfels and Vinzant, *The entropic discriminant*, Corollary 14. Alexandersson and Shapiro's Conjecture 2 asks for square graphs, a stronger property that RS already disproved. RS established the ordinary Hermite factorization through $r=4$ and tabulated the outlier formulas through $r=6$. The pencil and its key action on the square-free monomials are Kummer's Theorem 5.5, equation (2) and Remark 5.7, compressing [Brändén's construction](https://arxiv.org/abs/1204.2997). Kummer's Section 6 proves Wronskian identities. We retain the detailed formulas, the outlier limit and the propagation argument here for comparison. The scalar and ordinary matrix arguments are short consequences of Kummer's pencil.

## Finite checks

Run [`python check.py`](check.py) in this directory with Python 3.10 or later. It checks (2)–(3) and the companion's diagonal directional formula on 56 inputs covering all $2\le r\le n\le8$, with distinct and repeated roots. It separately checks (4) on 22 inputs through $r=12$. All arithmetic is exact. The general proofs are independent of these examples.
