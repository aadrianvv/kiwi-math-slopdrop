# The centroid is the unique simplicial median of the uniform triangle

**Source and scope.** [Erik Mendroš, *Simplicial Depth* (Charles University, 2023), §3, equation (3.1), printed pp.42–43](https://dspace.cuni.cz/bitstream/handle/20.500.11956/182931/130359477.pdf?sequence=1) conjectures the uniform triangle has its maximum simplicial depth at the centroid, with value \(2/27+(20/81)\log 2\); the thesis derives the depth at that point and explicitly leaves global maximization unproved. [Mendroš–Nagy, *Explicit bivariate simplicial depth* (2025)](https://doi.org/10.1016/j.jmva.2024.105375) already give planar integral and explicit polygon pointwise formulas. We credit that prior pointwise scope; no new general pointwise-polygon formula is claimed. A targeted search did not locate the following global maximization in the later literature (the complete final 2025 text was not accessible in that check).

**Theorem.** For every nondegenerate planar triangle \(T\), the map \(x\mapsto\Pr\{x\in\operatorname{conv}(X_1,X_2,X_3)\}\), for iid uniform \(X_i\in T\), has its unique maximum at the centroid. Its value equals \(2/27+(20/81)\log 2<1/4\). More precisely, among points with one fixed *largest* barycentric coordinate \(c\), the depth strictly increases upon averaging the other two coordinates when they differ. No Schur concavity claim for all coordinate pairs, or higher-dimensional simplex maximization, is made.

## 1. An angular formula convenient for the maximization

Write the barycentric coordinates of the query point as \(a,b,c>0\), \(a+b+c=1\). Its boundary and exterior depth is zero, and the depth is continuous to the boundary by dominated convergence (the edge of a random triangle almost surely does not contain a fixed query point). For an oriented ray from \(x\), let \(\tau\) be the mass in its following semicircle of directions. With probability one on failure to contain \(x\), exactly one of the three sample directions starts a semicircle containing the other two, by the unique angular gap greater than \(\pi\). Thus the depth is \(1-3\mathbb E\tau^2\), where the expectation in \(\tau\) is over one sampled direction. Also \(\mathbb E\tau=1/2\) by swapping two independent sampled directions. Consequently the depth is
\[
  \frac14-3\,\mathbb E(\tau-\tfrac12)^2 .
\tag{1}
\]
The integrand is invariant upon reversal of the oriented line, so the two rays on a line can be combined.

On the set of lines isolating the vertex of barycentric weight \(a\), let \(s,t\) be the relative distances of the two chord endpoints from that vertex along its incident edges. Membership of the query point in the chord gives \(b/s+c/t=1\). With \(u=b/s\), the range is \(b\le u\le1-c\), and the area fraction on the vertex side is \(st=bc/[u(1-u)]\). The direction law on the two rays carries the weight \(c|ds|+b|dt|\): for any moving endpoint interval the swept wedge triangle has area equal to its relative edge length times the opposite barycentric weight of \(x\). Thus this range contributes to the expectation in (1)
\[
 bc\int_b^{1-c}\left(\frac{bc}{u(1-u)}-\frac12\right)^2
                  \left(\frac1{u^2}+\frac1{(1-u)^2}\right)du .
\tag{2}
\]
The three isolated vertices exhaust unoriented lines up to null sets. Put \(P=abc,\ Q=ab+bc+ca\), \(S_x=x(1-x)\) and \(L_x=\log(x/(1-x))\). Evaluating (2) and adding gives the depth
\[
 D(a,b,c)=6P(4Q-1)
 +\sum_{x\in\{a,b,c\}}\left[-6 S_x^2(2x-1)^2+12P x(1-6S_x)\right]L_x .
\tag{3}
\]
For a reproducible simplification, put \(q=bc,\ U=u(1-u)\). The integrand in (2) expands as \(q^3(U^{-4}-2U^{-3})+q^2(-U^{-3}+2U^{-2})+q(U^{-2}/4-U^{-1}/2)\). The respective primitives odd about \(1/2\) are
\[
 A_3=8L+4D_2+2D_3+D_4,\quad A_2=-2L-D_2-D_3,\quad A_1=D_2/4,
\]
where \(L=\log(u/(1-u))\) and \(D_j=((1-u)^{1-j}-u^{1-j})/(j-1)\). Each endpoint integration gives \(-A_j(b)-A_j(c)\). At fixed coordinate \(x\), the sums of pair weights to powers 1, 2, 3 are \(S_x,\ S_x^2-2xP,\ S_x^3-3xS_xP\). Substitution into (1) gives (3).

## 2. Balancing the other two coordinates when the largest is fixed

Fix \(1/3\le c<1\). Write \(h=1-c,\ H=1+c,\ a=(h+t)/2,\ b=(h-t)/2\); it is enough to take \(0\le t<h\). Formula (3) is even analytic in \(t\) for \(|t|<h\). We show its coefficients \(\gamma_{2m}=[t^{2m}]D\) are positive for every \(m\ge2\). Thus as a function of \(t^2\) the depth is convex, and its values at the endpoints \(t=0,h\) are a positive depth and zero respectively. Every \(0<t<h\) has strictly smaller depth than at zero.

For precision define the polynomial
\[
 C(t)=-6S_a^2(2a-1)^2+12P a(1-6S_a),\qquad P=c(h^2-t^2)/4 .
\]
The two terms depending on \(L_a,L_b\) in (3) are \(C(t)L_a(t)+C(-t)L_a(-t)\), and \(L_a(t)=\log(h/H)+\log(1+t/h)-\log(1-t/H)\). The other terms of (3) have degree at most four. For every even \(n\ge8\), the log series give
\[
 \tfrac12\gamma_n
   =-\int_h^\infty C(-v)v^{-n-1}\,dv
       +\int_H^\infty C(v)v^{-n-1}\,dv .
\tag{4}
\]
In fact termwise integrating the finitely many monomials of \(C\) gives the coefficients \(\pm h^{-(n-j)}/(n-j),H^{-(n-j)}/(n-j)\) of the two logarithms. For \(v\ge h\), set \(z=(v-h)/2\ge0\), so \(a=-z\) in \(C(-v)\). Then
\[
 -C(-v)=6z^2\big[(1+z)^2(1+2z)^2-2c(h+z)(1+6z+6z^2)\big]\ge0 .
\]
Indeed the bracket has coefficients \(1-2ch,\ 6-2c-12ch,\ 13-12c(h+1),\ 12h,\ 4\), all positive for \(c<1\) (use \(ch\le1/4\) and \(c(h+1)\le1\)). Also direct subtraction gives
\[
 C(v)-C(-v)=6c^2 v\big[c v^2-h(3c^2-3c+1)\big]\ge0
 \qquad(v\ge H).
\]
At \(v=H\) the bracket is \(4c^3-4c^2+5c-1\), increasing for \(c\ge1/3\) and positive already there. Thus split (4) at \(H\) to obtain strict positivity.

Here are small rational certificates for the two remaining coefficients; no numerical test of depth or of a logarithm is involved. Write \(C_j=[t^j]C(t)\), put \(\mathcal R_n=2\sum_{j=0}^{n-1}C_j\big[(-1)^{n-j+1}h^{-(n-j)}+H^{-(n-j)}\big]/(n-j)\), and \(L_0=\log(h/H)\). Then
\[
 \gamma_4=\tfrac32c+\mathcal R_4+2C_4 L_0,\qquad
 \gamma_6=\mathcal R_6-\tfrac34L_0.
\]
Use \(2c\le -L_0\le 2c/(hH)\), from the series for \(2\operatorname{arctanh}c\). Also \(C_4\le0\) for \(c\ge1/2\). The following table certifies the bounds: for each row form \(N=480h^nH^n\) times the indicated expression, make the indicated substitution, and multiply by the listed denominator power. Up to the positive common factor in the last column, the resulting polynomial in \(z\ge0\) has the displayed coefficient list in increasing order. These expansions can be verified just by the formula for \(C(t)\), the binomial theorem and the finite sum defining \(\mathcal R_n\).

| expression (\(n\)) | substitution for \(c\) | multiply after substituting | coefficient list | positive factor |
|---|---|---|---|---:|
| \(\mathcal R_6+\tfrac32c\) (6) | \((1+z)/(3+z)\) | \((3+z)^{13}\) | \(15384,81768,184731,234489,187400,100944,38594,10862,2248,320,27,1\) | 6144 |
| \(\mathcal R_4+\tfrac32c\) (4) | \((1+z)/(3+z)\) | \((3+z)^9\) | \(558,1908,2763,2163,950,224,25,1\) | 7680 |
| \(\mathcal R_4+\tfrac32c-4cC_4/(hH)\) (4) | \((1+z)/(3+2z)\) | \((3+2z)^9\) | \(6624,44496,131196,222876,240449,170883,80024,23820,4091,309\) | 480 |

The first row proves positivity for \(\gamma_6\); for \(\gamma_4\) use the second if \(C_4\le0\), and the third if \(C_4>0\), when \(c<1/2\). To make the expansions independently reproducible, the coefficient polynomials \(8C_j\), \(j=0,\ldots,6\), have increasing-power lists \((0,-6,15,0,-42,54,-21)\), \((0,0,-24,96,-144,72)\), \((-3,24,-60,108,-81)\), \((0,0,0,24)\), \((6,-18,9)\), \((0)\), and \((-3)\). The cancellations giving \(\gamma_4\)'s constant \(\tfrac32c\) use the fourth-degree term of \(6P(4Q-1)\); the \(L_c\) coefficient in (3) has degree only two in \(t\).

## 3. Along the resulting median ray

Write \(M(c)=D(h/2,h/2,c)\) for \(1/3\le c<1\). Equation (3) reduces to
\[
 M(c)=\tfrac34c h^2\left[2c(2-3c)+
       (-2+c+4c^2-7c^3)L_0+4c(2ch-1)\log(c/h)\right].
\]
Differentiate, and denote the coefficients of \(L_0\) and \(\log(c/h)\) in \(4M'(c)/(3h)\) by \(B_1,D_1\) respectively. Direct collecting gives
\[
 \frac{4M'}{3h}
   =\frac{4c(1-3c)(2-3c^2)}{H}+B_1 L_0+D_1\log(c/h),
\quad
 \begin{cases}
 B_1+D_1=2(3c-1)(1+3c-15c^2h),\\
 D_1=8c(2c-1)(1-3ch),\\
 B_1-D_1=h^2(-2+12c-6c^2).
 \end{cases}
\tag{5}
\]
For \(1/3<c\le1/2\), regroup the logs as \((B_1+D_1)L_0+D_1\log(cH/h^2)\). The three terms including the rational term are all nonpositive, with the rational term strictly negative: \(cH/h^2\ge1\), \(D_1\le0\), and \(1+3c-15c^2h>0\) from \(ch\le1/4\). For \(1/2\le c<1\), one has \(B_1-D_1>0,\ D_1\ge0\), and regroup as \(-(B_1-D_1)\log(H/h)-D_1\log(H/c)\). Drop the first (negative) term and use \(\log(H/c)=\log(1+1/c)\ge 1/H\). The resulting upper bound for \(4M'/(3h)\) is
\[
 \frac{4c[(1-3c)(2-3c^2)-2(2c-1)(1-3ch)]}{H}
  =\frac{4c h(4-12c+3c^2)}{H}<0.
\]
So \(M\) is strictly decreasing above \(1/3\). Take a largest barycentric coordinate of any query point, balance the others using §2, then apply (5). This proves the unique maximum at \(a=b=c=1/3\). Substitution into (3) gives \(2/27+(20/81)\log2\), below \(1/4\) also directly from the strictly positive angular deficit in (1)–(2) at the centroid.
