# Odd-dimensional unitary point actions are non-spreading in odd characteristic

**Theorem.** For every odd prime power $q$ and $r\ge2$, the action of $\operatorname{P\Gamma U}(2r+1,q)$ on its totally isotropic projective points is non-spreading. In fact there is a nonzero signed function on the points, valued in $\{-1,0,1\}$, which sums to zero on every maximal totally isotropic subspace. Thus a maximal subspace and a multiset of total size exactly the degree, with all multiplicities in $\{0,1,2\}$, are explicit witnesses.

**Prior scope.** In [Araújo–Cameron–Steinberg, *Between primitive and 2-transitive*, §§6.2.9, 7.9 and Problems 12.1–12.4](https://ems.press/content/serial-article-files/36997?nt=1#page=44), odd-dimensional unitary point actions are among the proposed cases to check for spreading outside the rationally irreducible groups. [Bamberg–Giudici–Lansdown–Royle, *Tactical decompositions in finite polar spaces and non-spreading classical group actions*, Theorem 3.17 and §4](https://link.springer.com/article/10.1007/s10623-024-01490-y#Sec8) (online October 2024, journal 2025) settled the other natural classical polar point families and gave Theorem 4.2 for dimension five and odd $q$ conditional on their finite-field Conjecture 4.1. Their Theorem 4.3 concerns higher-dimensional subspaces *as the permuted domain*, not these point actions. Our proof gives the required line balance directly, proves Conjecture 4.1 for all nonzero direction triples (the literal zero triple is excluded by a counterexample below), and lifts to all odd dimensions for odd $q$. [Bamberg–Lansdown](https://arxiv.org/abs/2407.07352) already cover the small degrees up to 8191 for primitive non-$\mathbb Q$I groups, including the $r=2,\ q=3$ member. No even-characteristic conclusion is made here; the action in dimension three is already known to be 2-transitive and spreading. This does not resolve the general existence problem for a spreading non-$\mathbb Q$I group.

## 1. Point invariant in the five-dimensional space

Write $F=\mathbb F_{q^2}$, $K=\mathbb F_q$, $\bar z=z^q$ and fix $i\in F^*$ with $\bar i=-i$. On $F^5$ take coordinates $(a,b,c,d,e)$, let $x=(a,b)^T$ and $y=(e,d)^T$, and use
\[
 h(v,v')=x^T\bar y'+y^T\bar x'+2c\bar c'.
\]
This nondegenerate Hermitian form is two hyperbolic planes and one anisotropic line. Set
\[
 Q(v)=x^T y+c^2,\qquad W(v)=\det(y,\bar y)=e\bar d-\bar e d,\qquad m=(q+1)/2.
\]
At points for which $Q$ is a nonsquare in $F^*$ and $W\ne0$, define $\delta=W/Q^m$. Both numerator and denominator scale by $s^{q+1}$ upon scaling a vector by $s\in F^*$, and both are negated by conjugation of their values: $W^q=-W$ and $(Q^m)^q=-Q^m$ since $Q^{m(q-1)}=-1$. Thus $\delta\in K^*$ is well-defined on projective points. At other points no $\delta$ is assigned.

## 2. Every isotropic line is balanced separately at every nonzero value

Let $L$ be a totally isotropic 2-dimensional vector space and let $D:L\to F^2$ be the restriction of $v\mapsto y$. We show that its projective points of each assigned value $\kappa\in K^*$ and of value $-\kappa$ are equinumerous.

If $\operatorname{rank}D=0$, there are none. Suppose $\operatorname{rank}D=1$. Take a basis $v_0,v_1$ with $y(v_0)=y_0\ne0$ and $y(v_1)=0$. Then $c(v_1)=0$ by isotropy and $x_1=x(v_1)\ne0$. At the point $[v_1]$ there is no value, and on $v_0+\lambda v_1$ the numerator is a constant $W_0$. If it is zero there is nothing to prove. Otherwise $y_0,\bar y_0$ are linearly independent. Because $x_1^T\bar y_0=h(v_1,v_0)=0$, one has $x_1^Ty_0\ne0$. Consequently $Q(v_0+\lambda v_1)=A+B\lambda$ with $B\ne0$ and, by replacing its value by its conjugate, one obtains a bijection of affine parameters preserving $W$ and reversing the sign of the assigned $\delta$.

If $\operatorname{rank}D=2$, use $y$ as the vector coordinate on $L$, writing $x=Ry,\ c=Cy$ for a matrix $R$ and row $C$. Isotropy is the coefficient identity
\[
 R^T+\bar R+2 C^T\bar C=0.
\]
The real part below means coefficientwise; using $y^T\bar R^T y=y^T\bar R y$ we obtain
\[
 \operatorname{Re} Q(y)=-(Cy)(\bar C y)+\frac{(Cy)^2+(\bar C y)^2}{2}
 =\frac{((C-\bar C)y)^2}{2}.
\]
It is therefore zero or a scalar times the square of a $K$-linear form. Choose a real invertible change $y=M(u,v)^T$ so this real part is $c_0 u^2$. The remaining coefficients are in $iK$. The direction $u=0$ has $W=0$. On $u=1$, with $v=\lambda$, the two expressions have the form
\[
 Q=c_0+i(A+B\lambda+C_2\lambda^2),\qquad
 W=(\det M)(\bar\lambda-\lambda),\qquad c_0,A,B,C_2\in K.
\]
If $C_2\ne0$, use the reflection $\lambda\mapsto-\lambda-B/C_2$, which preserves $Q$ and negates $W$. If $C_2=B=0$, use $\lambda\mapsto-\lambda$. If $C_2=0$ and $B\ne0$, use $\lambda\mapsto-\bar\lambda-2A/B$, which preserves $W$ and sends $Q$ to $\bar Q$. Conjugation preserves square status and negates $Q^m$ at nonsquares, so this last involution also reverses every assigned value. Each map fixes the excluded projective point $u=0$. This proves the claimed balance without orbit transitivity or a restriction on line positions.

## 3. The exact finite-field statement of Conjecture 4.1

In the authors' equation, write $\beta$ for their $b$. For $\beta^{q+1}=-1$ and nonzero $(s,u,w)$ with $s^{q+1}=u^{q+1}+w^{q+1}$, the vectors
\[
 v_0=(1,\beta,0,\beta,1),\qquad v_1=(-w,-u,s,u,w)
\]
are linearly independent and span a totally isotropic line for the form above. Independence follows from the equal versus opposite outside coordinates and odd characteristic. Both individual isotropy equations and $h(v_0,v_1)=0$ follow by substitution. On $v_0+\lambda v_1$ one has exactly
\[
 W=(1+w\lambda)(\beta+u\lambda)^q-(1+w\lambda)^q(\beta+u\lambda),
 \qquad Q=1+\beta^2+\lambda^2(s^2-u^2-w^2).
\]
Using coefficient $2$ in $h$ makes this the published normalization, with no choice or norm assumption on a square root of $2$. At infinity take $v_1$, equivalently homogenize the equation in the two line coordinates. A solution to $W=\kappa Q^m$ for $\kappa\ne0$ either has $W=Q=0$ (and contributes to every count), or has $Q$ nonsquare and $W\ne0$ (and is counted by $\delta=\kappa$). Indeed at a nonzero square $Q$, $Q^m$ is fixed by conjugation whereas $W$ is anti-fixed. Section 2 proves the stated equality of counts for every nonzero triple.

The printed conjecture also permits $(s,u,w)=(0,0,0)$, which does not define a line. To see the counterexample, choose $\beta$ with norm $-1$ and $A_0=1+\beta^2\ne0$. There are $q+1$ choices of norm $-1$ and at most two excluded roots. Such a $\beta$ is not in $K$, since otherwise its norm would be $\beta^2$. Since $\bar\beta=-\beta^{-1}$, one has
\[
 \bar A_0/A_0=\beta^{-2},\qquad
 A_0^{(q^2-1)/2}=\beta^{-(q+1)}=-1.
\]
Thus $\kappa_0=(\bar\beta-\beta)/A_0^m$ lies in $K^*$. Every finite $\lambda$ satisfies the equation for $\kappa_0$ and none for $-\kappa_0$; any convention at infinity can change each count by at most one. This is the only type of parameter exclusion needed, and the geometric application always uses a line.

## 4. The signed trade and all-rank lift

Take $\kappa_0$ as above. The isotropic point $[(1,\beta,0,\beta,1)]$ has assigned value $\kappa_0$. The isometry $(a,b,c,d,e)\mapsto(a,-b,c,-d,e)$ preserves $Q$ and reverses $W$, so there is also a point with the opposite value. Define $f_2$ as the indicator of the $\kappa_0$ class minus the indicator of the $-\kappa_0$ class. The isometry gives total sum zero, and §2 gives sum zero on every maximal isotropic line. In particular $f_2$ is a genuine $\{-1,0,1\}$-valued point trade; the proof does not need the level classes to be group orbits.

For an arbitrary nondegenerate Hermitian space of dimension $2r+1$ and Witt index $r\ge2$, take a totally isotropic subspace $T$ of vector dimension $r-2$. Inside $T^\perp\setminus T$ pull $f_2$ back along projective projection to $T^\perp/T$; use value zero on all other isotropic points. Call the result $f_r$. Every isotropic projective point of the quotient has exactly $q^{2\dim T}$ isotropic projective lifts (fix a representative of its quotient vector, then add all of $T$, with no further projective identifications), so the total sum is zero and both signs occur.

For a maximal totally isotropic vector space $M$ put $s=\dim(M\cap T)$. Since $M^\perp/M$ is anisotropic, $T\cap M^\perp=T\cap M$. Nondegeneracy and the rank of the pairing between $T$ and $M$ give $\dim(M\cap T^\perp)=r-(\dim T-s)=2+s$. Its image in $T^\perp/T$ is thus a totally isotropic 2-space, and each projective point in that image has exactly $q^{2s}$ lifts in $M$. Therefore the sum of $f_r$ over the points of $M$ is $q^{2s}$ times the sum of $f_2$ over a quotient line, namely zero.

Finally let $\Omega$ be the point set, $X$ the points of a maximal totally isotropic space, and $J$ the multiset with multiplicity $1+f_r$ at each point. Both have support size at least two and less than $|\Omega|$. The total multiplicity of $J$ is $|\Omega|$ and hence divides the degree. For every $g$ in the full semilinear unitary group, $X^g$ is the point set of a maximal totally isotropic space, so
\[
 \sum_{p\in X^g} (1+f_r(p))=|X|.
\]
This is exactly a non-spreading witness, with the subset and multiset on the required sides of the definition.