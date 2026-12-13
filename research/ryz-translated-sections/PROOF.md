# Translation of central sections forces equality up to central reflection

Research draft.

## Statement and scope

[Ryabogin, Yaskin and Zvavitch, §3, Question 3](https://www.math.kent.edu/~ryabogin/RYZ.pdf#page=6) ask whether star-shaped bodies with pairwise translated corresponding central hyperplane sections must be congruent. We take star bodies in the sense defined in [their §1](https://www.math.kent.edu/~ryabogin/RYZ.pdf#page=4): they are compact, star-shaped with respect to the origin and have strictly positive continuous radial functions. The result below gives congruence in this setting for $n\ge3$. The dimension restriction matters: for $n=2$ the sections in question are just chords, and the functions $1$ and $1+\epsilon\cos(3\theta)$, $0<\epsilon<1$, give a disk and a non-disk with all corresponding central chords translates.

**Theorem.** Fix $2\le k<n$. Suppose $K,L$ are star bodies as above in $\mathbb R^n$. If $K\cap E$ and $L\cap E$ are translates for every $k$-dimensional linear subspace $E$, then

$$
K=L\qquad\text{or}\qquad K=-L .
$$

No origin symmetry or convexity is assumed. The conclusion is congruence by one of two specified orthogonal maps. We do **not** claim a single translation taking $K$ to $L$, nor handle homothetic sections: these are stronger or different questions in [Gardner's AIM Problem 19](https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=3). Rotation of sections about the origin is a different hypothesis; compare [Ryabogin, Theorem 3](https://www.math.kent.edu/~ryabogin/YAIMA4222.pdf#page=2).

## 1. Finding a translation along any prescribed line

Write $K\cap E=(L\cap E)+t(E)$. The vector belongs to $E$ and is unique by compactness, or by taking centroids. In fact it is the difference of the two section centroids, so depends continuously on $E$. In local orthonormal frames this follows by integrating the continuous radial functions: the volume and first moment of $K\cap E$ are

$$
\frac1k\int_{S(E)}\rho_K(v)^k\,dS(v),
\qquad
\frac1{k+1}\int_{S(E)}v\,\rho_K(v)^{k+1}\,dS(v),
$$

where $S(E)$ is the unit sphere of $E$. Volumes are positive, and the same formulas apply to $L$.

Fix any unit vector $u$, choose a $(k+1)$-space $W$ containing it, and let $V=W\cap u^\perp$. For $\nu\in S(V)\cong S^{k-1}$ put $E_\nu=W\cap\nu^\perp$. Then

$$
a(\nu)=t(E_\nu)-(u\cdot t(E_\nu))u
$$

is an even continuous tangent field: $E_{-\nu}=E_\nu$ and $a(\nu)\in V\cap\nu^\perp$. In bundle language this is the pullback of a section of the orthogonal complement of the tautological line over $\mathbb{RP}^{k-1}$; antipodal points have the same vector in the ambient space $V$.

If it never vanished, $b=a/|a|$ would define an even self-map of $S^{k-1}$ homotopic to the identity via $\nu\cos\theta+b(\nu)\sin\theta$, $0\le\theta\le\pi/2$. This contradicts mod-two degree: the identity has degree one, whereas $b$ factors through the two-sheeted covering $S^{k-1}\to\mathbb{RP}^{k-1}$ of mod-two degree zero. This argument works also when $k-1$ is odd.

Hence for some $E_\nu$ containing $u$, the translation lies in $\mathbb Ru$. Intersecting with that line preserves the translation, so the two chord lengths agree. This gives for all $u$

$$
\rho_K(u)+\rho_K(-u)=\rho_L(u)+\rho_L(-u).
\tag{1}
$$

## 2. Recovering unordered radial pairs

The equality of section volumes shows that the even continuous function

$$
F(u)=\rho_K(u)^k+\rho_K(-u)^k-\rho_L(u)^k-\rho_L(-u)^k
$$

has zero integral on every $S(E)$. It follows that $F=0$ by the even Funk transform on each $(k+1)$-space $W$. Here is a short verification. Average over $\nu\in S(W)$ the zero mean of $F$ on $S(W\cap\nu^\perp)$ multiplied by $(\nu\cdot v)^{2j}$ for fixed $v\in S(W)$, $j=0,1,\ldots$. By the exchange symmetry of a uniform orthonormal pair $(\nu,u)$ in $W$ (the first two columns of a Haar orthogonal matrix), the result is a strictly positive constant times

$$
\int_{S(W)} F(u)\bigl(1-(u\cdot v)^2\bigr)^j\,dS(u).
$$

Indeed conditionally on $u$ the vector $\nu$ is uniform in the unit sphere of $W\cap u^\perp$. Expanding in $j$, the integrals of $F(u)(u\cdot v)^{2j}$ all vanish. Varying $v$ and comparing polynomial coefficients gives orthogonality to all even polynomials. Odd ones are automatic, so polynomial density gives $F|_{S(W)}=0$.

For a fixed sum $s$ of two positive numbers, $x^k+(s-x)^k$ is strictly increasing for $s/2\le x<s$. Using (1) with $F=0$ therefore yields the multiset equality

$$
\{\rho_K(u),\rho_K(-u)\}=\{\rho_L(u),\rho_L(-u)\}
\qquad \text{for every }u.
\tag{2}
$$

## 3. No mixing of the two signs

Fix $E$, let $B=L\cap E$, $t=t(E)$ and write $f=\mathbf1_B$. The radial description and (2) give the pointwise identity on $E$

$$
f(x-t)+f(-x-t)=f(x)+f(-x).
$$

When $t\ne0$, this says $g(x)=f(x)-f(-x-t)$ satisfies $g(x)=g(x-t)$. A compactly supported function with a nonzero period vanishes identically, hence $B=-B-t$ and $K\cap E=-B$. If $t=0$ we have $K\cap E=B$ instead.

Finally, if neither $K=L$ nor $K=-L$, there are unit vectors $u,v$ with $\rho_K(u)\ne\rho_L(u)$ and $\rho_K(v)\ne\rho_L(-v)$. Any $k$-space containing both vectors contradicts the preceding alternative; such a space exists since $k\ge2$.

Thus even the ambient sign is global. In the case $K=-L$, the hypothesis is precisely that each central $k$-section of $K$ has some center of symmetry. Improving the conclusion to a global translation would require showing that $K$ itself has a center of symmetry, not assumed in the argument.
