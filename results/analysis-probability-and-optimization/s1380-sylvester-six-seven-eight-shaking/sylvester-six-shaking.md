# The triangle minimizes planar six-point convex position

Let $p_n(K)$ be the probability that $n$ independent uniform points in a planar convex body $K$ are all vertices of their convex hull.

**Theorem.** For every planar convex body,
\[
                     p_6(K)\ \ge\ \frac{91}{900},
\]
with equality exactly for triangles.

This is the triangle side only. For the general sampling question see [Bárány, Ann. Probab. 1999](https://doi.org/10.1214/aop/1022874826). [Marckert–Rahmani, Mathematika 2021](https://doi.org/10.1112/mtk.12110) proved the two extrema at five points. We use their strategy of conditioning on ordered abscissae, splitting into upper and lower chains and comparing with shaking. Our additional step is to differentiate in the nonnegative curvature coordinates of the two chains and compare all mixed coefficients after integrating the heights at the two extreme abscissae. An exact polynomial certificate covers all the resulting comparisons. The value for a triangle itself is due to Valtr, *The probability that n random points in a triangle are in convex position*, Combinatorica 16 (1996), 567–573; see also [Marckert–Rahmani, formula (6)](https://arxiv.org/pdf/1511.03658#page=3).

## 1. Conditional coordinates

Write $m=4$, $f=m+1$. We give the formulas for general $m$ but certify the comparisons at $m=4$. Fix six ordered abscissae $x_0<\cdots<x_f$ in the interior of the projection of $K$. Write $\Delta_{ij}=x_j-x_i$. At these positions let the vertical intervals have upper endpoints $H_i$, lower endpoints $-J_i$ and lengths $w_i=H_i+J_i$. Both $H,J$ are concave. For $1\le k\le m$ set
\[
  p_k=\frac{H_k-H_{k-1}}{\Delta_{k-1,k}}
        -\frac{H_{k+1}-H_k}{\Delta_{k,k+1}}\ge0
\]
and similarly $q_k$ from $J$. Shaking means replacing every vertical chord by $[0,w(x)]$; the resulting body is convex, the distribution of abscissae is unchanged, and $(p,q)$ becomes $(p+q,0)$.

Given these abscissae, all heights are independent uniform on their chords. Subtract the affine line through the two sampled extreme heights. The upper and negative lower bounds at the interior indices become
\[
\begin{split}
 U_i &=\theta w_0 g_0(i)+\phi w_f g_f(i)+\sum_{k=1}^m p_k g_k(i),\\
 V_i &=(1-\theta)w_0g_0(i)+(1-\phi)w_f g_f(i)+\sum_{k=1}^m q_k g_k(i),
\end{split}
\]
where $\theta,\phi$ are independent uniform on $[0,1]$ (fractions of chord above the sampled extreme heights),
\[
 g_0(i)=\frac{\Delta_{if}}{\Delta_{0f}},\qquad
 g_f(i)=\frac{\Delta_{0i}}{\Delta_{0f}},\qquad
 g_k(i)=\frac{\Delta_{0,\min(i,k)}\Delta_{\max(i,k),f}}{\Delta_{0f}}.
\]
Indeed the interior $g_k$ is the piecewise-linear tent of unit slope drop at $x_k$ and zero boundary values. All generators are assigned value zero at the two extreme indices for the chain calculation: $g_0,g_f$ above describe only the interior values. Then $U,V$ are concave nonnegative ceilings with zero boundary values.

For $S\subseteq I=\{1,\ldots,m\}$ let $C_{0,f}(S;U)$ denote the Lebesgue volume of heights in $[0,U_i]$, $i\in S$, forming a concave chain with the two fixed endpoints of height zero; use volume one for the empty chain. Define $C_{l,r}$ similarly on any subinterval. Up to null sets of collinearities, all points are in convex position exactly when the points above the extreme line form such an upper chain and the points below it form such a chain after reflection. Thus the conditional probability times $\prod_{i=1}^m w_i$ equals
\[
        \mathcal P(p,q,w_0,w_f)
       =\mathbb E_{\theta,\phi}
          \sum_{S\subseteq I} C_{0,f}(S;U) C_{0,f}(I\setminus S;V).   \tag{1}
\]
In particular no extra density of extreme heights is required after averaging the two uniform fractions.

## 2. A mixed derivative recursion

On a strictly concave ceiling $Y$ with zero endpoints at $l,r$, the derivative of $C_{l,r}(S;Y)$ with respect to the ceiling at $i\in S$ is the volume with that height pinned to $Y_i$. This follows by slicing a box integral; the nontrivial equality constraints have measure zero in the remaining variables, and for a singleton the derivative is one. The pinned slice factors into two chains: the slope condition at $i$ is automatic because all other heights are under the concave ceiling. Subtract on each side the line interpolating the pinned endpoints; the chain condition ensures heights are above that line. This gives
\[
   \partial_i C_{l,r}(S;Y)=C_{l,i}(S_{<i};Y^L) C_{i,r}(S_{>i};Y^R),       \tag{2}
\]
where $Y^L,Y^R$ are the respective residual ceilings. In particular these volumes are homogeneous polynomials of degree $|S|$ on the concave cone: induct from (2) and Euler's homogeneous identity, extending from strict ceilings by continuity of the integrals. We differentiate the resulting polynomial, so even repeated directions and generators on the cone boundary are permissible.

Each generator in a chain with endpoints $l,r$ means its residual after subtraction of the line through its values at $l,r$. Residualization on nested intervals is the same as direct residualization, by cancellation of affine functions. Its value at $l<i<r$ is therefore
\[
 R_{l,r}(i;k)=\frac1{\Delta_{lr}}
 \begin{cases}
 \Delta_{ir},& k=0,\ l=0,\\
 \Delta_{li},& k=f,\ r=f,\\
 \Delta_{l,\min(i,k)}\Delta_{\max(i,k),r},&l<k<r,\\
 0,&\text{otherwise}.
 \end{cases}                                                       \tag{3}
\]

Write $C(l,r,S,K)$ for the full mixed derivative in a list $K$ of generator labels, $|K|=|S|$. It is a scalar. For both empty it equals one. Otherwise remove the first generator $k$; sum over $i\in S$ the terms
\[
 R_{l,r}(i;k)\ C(l,i,S_{<i},K'_{<i})\ C(i,r,S_{>i},K'_{>i}),           \tag{4}
\]
where $K'$ is the remaining list. Omit a term if $i$ occurs in $K'$ or the two child list lengths do not match the corresponding site counts. Indeed (2) and (3) force all remaining labels strictly left of $i$ to act on the left chain and all strictly right on the right chain; a repeated label at $i$ acts on neither. Thus there are no missing binomial factors, including for repeated labels.

For two lists of total length $m$ set
\[
 B(P,Q)=\sum_{S\subseteq I,\ |S|=|P|}
     C(0,f,S,P)\ C(0,f,I\setminus S,Q).
\]
For lists $P,Q$ of **interior** labels only, and $a,b\ge0$ with $|P|+|Q|+a+b=m$, set
\[
 D(P,Q,a,b)=\sum_{i=0}^a\sum_{j=0}^b
 B(0^i P f^j,\ 0^{a-i}Q f^{b-j}).
\]
Here powers mean repeated labels and juxtaposition concatenates lists. Then the derivative of (1) with respect to the $p$ letters in $P$, the $q$ letters in $Q$ and $a,b$ derivatives in $w_0,w_f$ respectively equals
\[
                     \frac{D(P,Q,a,b)}{(a+1)(b+1)}.                  \tag{5}
\]
For instance, assigning $i$ of the $a$ labeled derivatives in $w_0$ to the upper chain gives $\binom ai\int_0^1\theta^i(1-\theta)^{a-i}\,d\theta=1/(a+1)$. The right endpoint is independent. For the shaken polynomial $\mathcal P(p+q,0,w_0,w_f)$ the same derivative uses $D(PQ,\varnothing,a,b)$, because both types of interior variables act on the upper chain.

## 3. Exact certificate and strictness

The [companion Python 3 certificate](sylvester-six-shaking-certificate.py) verifies the following $245$ comparisons for $m=4$:
\[
      D(P,Q,a,b)-D(PQ,\varnothing,a,b)>0
                  \qquad(P,Q\ne\varnothing).                       \tag{6}
\]
Empty-list cases give equality by symmetry. For a finite polynomial verification clear denominators by
\[
    \Delta_{0f}\prod_{\substack{0\le i<j\le f\\j-i\ge2}}\Delta_{ij}.
\]
Each chain term has distinct denominator intervals, and the two chains have disjoint interior split sites; a proper denominator interval needs at least one of its chain's split sites as endpoint. Thus the only possible common interval is the full span, included twice. Each numerator and remaining denominator-clearing factor is a positive sum of consecutive gaps $x_{s+1}-x_s$. The program implements (3)–(4) as lists of numerator and denominator intervals and clears the latter by multiset subtraction. After taking the signed difference it expands all remaining products into integer-coefficient polynomials in the five gaps. It uses base $32$ to pack exponents; total degree is at most $11+4=15$, so no carries occur. Each difference has nonnegative coefficients and at least one positive coefficient. Sorted multisets with repetitions suffice since derivatives commute; exchanging $P,Q$ does nothing. The endpoint powers run over all $a+b\le2$. The certificate includes all helpers and prints the exact tally. Run `python3 sylvester-six-shaking-certificate.py`; this is an integer-arithmetic check, not a numerical experiment.

Since (1) is homogeneous of degree four, its coefficients are the corresponding derivatives (5) divided by the positive multi-index factorials. Thus (6) proves that shaking does not increase the conditional probability. The decrease is strict whenever some $p_i$ and some $q_j$ are positive: for example use those two letters and $a=2,b=0$, since $w_0>0$. Integrating over the common law of the ordered abscissae proves the comparison for $p_6$.

## 4. Global minimum

The probability attains a minimum: normalize a maximal-area inscribed triangle to a fixed triangle by affine invariance. All barycentric coordinates of every body point are bounded by one in absolute value by maximality, so the bodies are uniformly bounded and contain the fixed triangle. Hausdorff compactness and continuity of the uniform law in total variation imply the assertion.

If a body is not a triangle, choose four of its extreme points $A,B,C,D$ in cyclic order. Take the vertical direction parallel to $BD$. The abscissa $s$ of $B,D$ is strictly between those of $A,C$. The two points are the endpoints of their chord by extremality. For every choice of outer abscissae strictly straddling $s$, the upper and negative lower endpoint functions are both strictly above their respective linear interpolants at $s$; equality would express an extreme point as a nontrivial convex combination. By continuity this remains true for a neighborhood of sampled abscissae with an interior sample close to $s$. These tuples have positive probability, and concavity forces at least one strictly positive interior slope drop on each side. Hence the comparison with the shaken body is strict. No nontriangle is a minimizer.

Finally Valtr's formula $p_n(\triangle)=2^n(3n-3)!/((n-1)!^3(2n)!)$ gives $p_6(\triangle)=91/900$.

