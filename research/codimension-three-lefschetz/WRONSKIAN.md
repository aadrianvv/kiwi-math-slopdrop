# A Wronskian bound and the next possible weak Lefschetz obstructions

Research companion, pending external review. **Necessary conditions only.** The [through-eight proof](PROOF.md) does not depend on this note. In particular we do not claim weak Lefschetz in socle degree nine.

Use the notation and setup of §§1–2 of that proof in arbitrary odd socle degree $2d-1$: characteristic zero, $S=\operatorname{Sym}V$ on three variables, perfect functional $F$, compressed so $W=S_{d-1}$ injects by $C$ into $S_d^*$, $N=\binom{d+1}2$, and $H_\ell(a,b)=F(\ell ab)$. Work over the algebraic closure.

## 1. Corank

Suppose the generic corank $c$ is positive. Write $t$ for the degree of the primitive Plücker kernel vector in $\ell$. Then
$$
 cd-\binom c2\ \le\ t\ \le\ \left\lfloor\frac{N-c}2\right\rfloor,\qquad c\le d+1.
$$
Indeed the upper bound is the compound-minor argument in §2. After applying the exterior power of $C$, the vector is generically decomposable and supported on the binary forms killed by $\ell\cdot\partial_Y$, of dimension $d+1$. In tensor slot $j=0,\ldots,c-1$ evaluate a form $P$ as $[u^j]P(Y+uZ)$. This gives a polynomial in $\ell,Y,Z$ of $\ell$-degree $t$ and $Y$-degree $cd-\binom c2$, killed by $\ell\cdot\partial_Y$. It is not zero: at a general fixed $\ell$ this is the Wronskian of independent binary forms on an affine chart, up to nonzero scalars. More explicitly choose $Y=Y_0+sZ$ with $Y_0,Z$ independent modulo $\ell$, and take a basis of the corresponding polynomials of distinct degrees. The top Wronskian coefficient is the product of leading coefficients times a Vandermonde, divided by $\prod_{j=0}^{c-1}j!$. The two-variable commutator argument of §2 gives the lower bound.

The combined inequality is $c(2d+2-c)\le N$. In particular:
$$
\begin{array}{c|c|l}
d&2d-1&\text{possibilities from this bound alone}\\ \hline
2,3&3,5&\text{none}\\
4&7& c=1,\ t=4\\
5&9& c=1,\ 5\le t\le 7\\
6&11& c=1,\ 6\le t\le 10
\end{array}
$$
The $d=4$ row is excluded in the main proof.

## 2. The size of a corank-one family

Assume $c=1$, $d\ge4$, and write $A_\ell$ for the primitive kernel vector, $G(\ell,Y)=C(A_\ell)(Y)$, $D=\operatorname{span}\{A_\ell\}$, $U=C(D)$ and $E\subset W^*$ for the span of all first derivatives of forms in $U$. Then
$$
 \dim U\ge 2d,\qquad \dim E\ge2d-1. \tag{1}
$$

First, $G(\ell,Y)$ is not a pure power for general $\ell$. Otherwise its linear factor defines a rational map from $\mathbf P(V)$ to $\mathbf P(V^*)$ sending $\ell$ to a point $p$ with $p(\ell)=0$. Its image cannot be constant; it cannot be dense either, as all pure powers would span $S_d^*$, larger than $N$. If the image has closure a curve $B$, the graph is dense in the incidence surface over $B$: the latter is an irreducible projective-line bundle and the graph has dimension two. Its projection to $\mathbf P(V)$ is then birational and has generic degree $\deg B$, so $B$ is a line.

In coordinates this says that $U$ consists of all degree-$d$ binary forms in $Y_1,Y_2$, and $E$ is all binary forms of degree $d-1$. Since $H_\ell D\subseteq E$ for every $\ell$ and $\dim D>\dim E$, the unique generic kernel belongs to $\operatorname{ann} E$, by the same symmetry argument as in §3 of the main proof. Thus $D\subseteq z S_{d-2}$. Also $zD\subseteq I_d$ since $\partial_{Y_3}$ kills $U$. The polar $F(z^2\,\cdot)$ of socle degree $2d-3$ has Hilbert function in degree $d-3$ equal to $\binom{d-1}2$, by injectivity of $C$. But the dimension in degree $d-2$ is at most $\binom d2-(d+1)=\binom{d-1}2-2$ since $D/z$ annihilates the polar. This contradicts [Stanley's unimodality theorem for codimension three](https://arxiv.org/abs/math/0411231) (the polar has embedding dimension three since $d\ge4$).

Now choose a generic frame and write $\ell=(1,s,u)$ and $Y=(X,Y_2,Z)$. With $a=Y_2-sX$, $b=Z-uX$, use the binary expression, scaling by a nonzero rational function of $s,u$:
$$
 G=a^d+ g(s,u)a^{d-1}b+h(s,u)a^{d-2}b^2+\cdots .
$$
The coefficients are regular along a general point of $u=0$ and
$$
 B(s)=\left.( (d-1)g^2/d-2h )\right|_{u=0}
$$
is not identically zero. Indeed for a nonpure binary form the Hessian determinant is nonzero at a general point. In the chart $a=1$, identically zero Hessian would say $d f f''=(d-1)(f')^2$ for its dehomogenization $f$, so any finite root has multiplicity $d$; the constant case too gives a pure power. For fixed general $\ell$, varying the pencil containing it varies the evaluation direction $(a:b)=(1:0)$ generically in $\mathbf P(V/K\ell)$. This justifies the generic frame choice.

At $u=0$ restriction to $Z=0$ already gives $d+1$ independent forms in the span as $s$ varies. Also
$$
 R=\left.(\partial_u-(g/d)\partial_s)G\right|_{u=0}
$$
belongs to $U$ and vanishes at $Z=0$; the coefficient of $Z$ is
$$
 A(s)a^{d-1}+B(s)X a^{d-2},\qquad A=(g_u-gg_s/d)|_{u=0}.
$$
These coefficients span at least $d-1$ dimensions. Indeed a linear functional $L$ on binary forms of degree $d-1$ killing them gives a polynomial $P(s)=L(a^{d-1})$ solving $A P-B P'/(d-1)=0$. The solution space has dimension at most one, by taking ratios, and $L\mapsto P$ is injective. This proves the first bound. Similarly $\partial_{Y_2}G$ gives $d$ dimensions upon restriction, and $(\partial_Z-(g/d)\partial_{Y_2})G$ at $u=0$ has zero restriction and coefficient $-B(s)a^{d-2}$ at $Z$, giving $d-1$ more. This proves (1).

## 3. A linear-syzygy constraint

For $d=5,6$, failure therefore requires that the number $b_1$ of independent linear syzygies among the $d+1$ degree-$d$ generators is
$$
 b_1=1\quad(d=5),\qquad b_1\in\{0,2\}\quad(d=6).
$$
Here $b_1$ means the dimension of the kernel of $V\otimes I_d\to S_{d+1}$. The following argument uses only linear algebra.

For these two values of $d$ we have $4d-1>N$, so by (1) $F(VDD)\ne0$: otherwise $D\subseteq\operatorname{ann} E$. Choose independent general $x,y,z\in V$, let $p=(0:0:1)$ in the corresponding dual coordinates and set
$$
 P=\{q\in I_d:q(p)=0\}.
$$
Then $\dim P=d$ since $p$ is not a base point. Write $q=xA+yB$, $q'=xA'+yB'$ for $q,q'\in P$, with $A,B,A',B'\in W$. Define an alternating form
$$
 \alpha(q,q')=F(z(AB'-BA')).
$$
Changing $(A,B)$ by $(yT,-xT)$ changes the pairing by $F(zTq')=0$, so this is well defined.

The radical has dimension $b_1$. Indeed the map $(A,B)\mapsto xA+yB\bmod I_d$ from $W^2$ onto $S_d/I_d$ is surjective by the choice of $p$. By perfect pairing, $q$ is radical precisely when $-zB=xC_0$ and $zA=yC_0$ modulo $I_d$ for some $C_0\in W$. Equivalently $q$ is the third entry of a syzygy
$$
 x(yC_0-zA)+y(-xC_0-zB)+zq=0
$$
among elements of $I_d$. The converse representation follows by factoring $xR+yS=0$ as $(R,S)=(yC_0,-xC_0)$. Projection to the third entry is injective on these syzygies: if $xC_0,yC_0\in I_d$, then $C(C_0)$ is a multiple of $Z^d$ and annihilates $I_d$, so is zero by the choice of $p$, forcing $C_0=0$.

Set $m_s=x+s y$, $q_s=m_s A_{m_s}\in P$. Then
$$
 \alpha(q_s,q_t)=(t-s)K(s,t),\qquad K(s,t)=F(z A_{m_s} A_{m_t}).
$$
The symmetric polynomial $K$ is nonzero for a general pencil since $F(VDD)\ne0$: take first general independent $m_s,m_t$, then general $z$. Moreover $K(s,s)=0$: differentiate $H_\ell(A_\ell,A_\ell)=0$ in direction $z$ and use that $A_\ell$ is a kernel vector. Thus $\alpha(q_s,q_t)$ is divisible by $(t-s)^3$. A nonzero polynomial with such a factor has coefficient matrix of rank at least four, by the Wronskian: if its rank were $k\le3$, express it as $\sum_{i=1}^k f_i(s)g_i(t)$ with $g_i$ independent, then the first $k$ vanishing $t$-jets at $t=s$ would force all $f_i$ zero. As this rank is bounded by $\operatorname{rank}\alpha=d-b_1$, even, the stated restrictions follow.
