# Associative projection-covariant operations with a singleton direction

Research manuscript, 19 December 2026. A scoped answer to the reflected vector-associativity issue in [Gardner–Hug–Weil (2013), printed p. 2342](https://ems.press/content/serial-article-files/31932#page=46), not a classification of all projection-covariant associative operations. Their Example 9.5 already gives the family \(S(K)+_p S(L)\) for normalized origin symmetrizers, and their Corollary 9.2 classifies the restriction to origin-symmetric sets. [Gardner–Kiderlen, *Operations Between Functions*, Thm. 7.20 and its following paragraph](https://data.math.au.dk/publications/csgb/2015/math-csgb-2015-11.pdf#page=35) classify associative operations on *unreflected* pointwise support data and explicitly distinguish the remaining reflected problem. The [Besau–Schuster spherical theorem](https://arxiv.org/abs/1407.1153) has a different projection and domain. We use the [positive paired-coefficient characterization](gardner-hug-weil-projection-covariant-positive-coefficients.md); the new step is a rigidity argument on ratios of singleton inputs and the two zero-input maps.

Fix \(n\ge2\); the domain and codomain are all **nonempty compact convex** subsets of \(\mathbb R^n\), including points. Write \(D(K)=(K-K)/2\), the half difference body. We characterize all binary associative operations \(*\) commuting with linear line projections for which there is a unit vector \(u\) and a real pair \((x,y)\ne(0,0)\) such that \(\{xu\}*\{yu\}\) is a singleton. This condition does not require the operation to preserve other pairs of singletons or to be commutative.

The exact list is the union of:
* **Common-translation operations:** those satisfying \((K+v)*(L+v)=(K*L)+c v\) for some real \(c\). Only the following weights and operations occur:
  * \(c=0\): the zero operation, \(D(K)\), \(D(L)\), or \(D(K)+_p D(L)\) for \(1\le p\le\infty\).
  * \(c=1\): \(K\), \(L\), \(\operatorname{conv}(K\cup L)\), \(K+D(L)\), or \(D(K)+L\). Thus among the commutative associative operations with ordinary common translation covariance, the convex hull of the union is the only one.
  * \(c=2\): \(K+L\).
* **One-input operations:** \(K*L=R(K)\), or \(R(L)\), with \(R\) a line-projection-covariant idempotent unary map. These are exactly the zero map, the identity, \(R(K)=\operatorname{conv}(K\cup(-qK))\) for \(0\le q\le1\), and the normalized line-projection-covariant origin symmetrizers described in §4.
* **One untouched summand:** \(K*L=R_v(K)+L\), or \(K+R_v(L)\), \(0\le v\le1\), where \(R_v(K)=(1-v)D(K)+v\operatorname{conv}(K\cup(-K))\).

The cases overlap at limiting parameters. The theorem makes no claim to list operations for which every nonzero collinear singleton pair has nonsingleton output.

## 1. Positive coordinates and allowable singleton lines

For scalar intervals \(I=[c-r,c+r]\) put \(r_I=r\), \(c_I=c\), and identify points with their scalar coordinates on a fixed line. By the positive coefficient theorem, there is a nonempty compact convex set of coefficient quadruples with \(s_i\ge |t_i|\), \(i=1,2\), such that
\[
 h_{K*L}(u)=\max\{s_1 r_K+t_1 c_K+s_2 r_L+t_2 c_L\}.
 \tag{1}
\]
Here \(r_K=(h_K(u)+h_K(-u))/2\), \(c_K=(h_K(u)-h_K(-u))/2\); the maximum runs over the fixed coefficient set. At \(-u\) the \(t\)-terms change sign. The compact convex projection \(T=\{(t_1,t_2)\}\) is intrinsic: the upper endpoint of \(x*y\) on collinear points is \(h_T(x,y)\). Such an output is singleton exactly when \(T\) has zero width in direction \((x,y)\). Thus the hypothesis is precisely \(\dim T\le1\).

Write \(R(K)=K*0\), \(L_0(K)=0*K\). Since \(0*0=0\), associativity makes these idempotent and commuting. On centered intervals, their scale factors are \(\max s_1,\max s_2\), respectively. Each is either 0 or 1, so throughout
\[
         |t_i|\le s_i\le1 .
 \tag{2}
\]
If one maximum is zero, the corresponding input is ignored. Every proposed identity may be checked on intervals because projection of the two three-input results agrees on every line if and only if the two bodies agree.

If \(T\) is a point, \(t_1+t_2\) is constant. Suppose \(T\) is a segment and neither coordinate is constant. Write its midpoint as \((m_1,m_2)\) and its half-displacement as \((v,w)\) with \(vw\ne0\). The interval \(x*y\) then has center \(m_1x+m_2y\) and radius \(|vx+wy|\). Put \(\lambda=-v/w\ne0\) and \(k=m_1+\lambda m_2\); thus \(x*(\lambda x)\) is the point \(kx\). Associativity on \(1,\lambda,\lambda^2\) compares \(k*\lambda^2\) and \(1*(k\lambda)\). Equality of their radii gives \(|k-\lambda|=|k-1|\). If \(\lambda\ne1\), then \(k=(1+\lambda)/2\); center equality gives \(0=m_1(k-1)+m_2\lambda(\lambda-k)=(\lambda-1)k/2\). Hence \(k=0\), \(\lambda=-1\), and \(T\) is a nonconstant segment on \(t_1=t_2\). This is impossible. Indeed \(1*(-1)=0\), but \((-1)*0\) is a positive-width interval. The output \(1*((-1)*0)\) then has positive width: its two supports, using the same coefficient quadruple in both, sum to at least \(2s_2 r_{(-1)*0}>0\) for a quadruple with \(t_2\ne0\). This contradicts associativity with \((1*(-1))*0=0\). Thus \(\lambda=1\), which is precisely constancy of \(t_1+t_2\).

Consequently every operation in our scope has either constant \(t_1+t_2\), or one of \(t_1,t_2\) constant. Constancy of \(t_1+t_2=c\) is exactly the common-translation law with weight \(c\), by (1); equivalently it can be tested just by the diagonal singleton outputs \(x*x\) being singletons.

## 2. The exact common-translation list

Let \([a,b]\) be the range of \(t_1\) when \(t_1+t_2=c\). Then \(R(1)=[a,b]\) and \(L_0(1)=[c-b,c-a]\). If \(c\ne1\), associativity on three copies of the point 1 compares \(c*1\) and \(1*c\), whose centers are \(c+(c-1)(a+b)/2\) and \(c^2+(1-c)(a+b)/2\), respectively. Thus \(a+b=c\). 

For \(c=0\), \(R(1)=[-b,b]\) with \(b\ge0\). If \(b>0\), \(1*(1*0)\) has positive upper support, since a coefficient quadruple with \(t_1=b\) gives \(b+s_2 b>0\); but \((1*1)*0=0\). Hence \(b=0\), both \(t_i=0\), and the operation depends only on the two half difference bodies. The old symmetric classification [GHW Cor. 9.2](https://ems.press/content/serial-article-files/31932#page=39) now gives exactly the \(c=0\) list.

For \(c\ne0,1\), set \(I=[a,b]\), center \(c/2\), radius \((b-a)/2\). The identity \(R(I)=I\) implies \(b=1\): when \(c>0\), the upper support of \(R(I)\) is at most \(r_I+b c/2\), while it must equal \(r_I+c/2\); when \(c<0\), its lower support is at most \(r_I-b c/2\), while it must equal \(r_I-c/2\). In either case apply (2). Therefore \(a=c-1\); \(a\ge-1\) excludes negative \(c\), and \(c\le2\). For \(0<c<2\), \(c\ne1\), both \(0*1\) and \(1*0\) equal \(I=[c-1,1]\). The upper endpoint in \((0*1)*1=0*(1*1)=0*c\) gives
\[
 c+(1-c/2)\max(s_1-t_1)=c .
\]
Thus \(s_1=t_1\) for every coefficient quadruple, and the mirrored identity \(1*(1*0)=(1*1)*0\) gives \(s_2=t_2\). In particular \(a\ge0\). On negative singleton \(-1\), the upper endpoint of \(R(-1)\) is \(-a\), and that of \(R(R(-1))\) is \(-a^2\) because \(R\) now has only unreflected nonnegative coefficients. Idempotence forces \(a\in\{0,1\}\), excluding \(0<c<2,\ c\ne1\). If \(c=2\), (2) forces \(s_i=t_i=1\) for both inputs, giving Minkowski addition.

For \(c=1\), (2) gives \(0\le t_i\le1\). The upper support of \(R([a,b])\) is at most
\[
 (b-a)/2+b(a+b)/2=b+(b-1)(a+b)/2.
\]
It equals \(b\), so either \(b=1\) or \(a=b=0\). Applying the same argument to the left zero map gives either \(a=0\) or \(a=b=1\). If \([a,b]=[1,1]\), then \(s_1=t_1=1,\ t_2=0\), and \(\max s_2\in\{0,1\}\) yields \(K\) or \(K+D(L)\). The case \([0,0]\) is the mirror. If \([a,b]=[0,1]\), the product of any two singleton points is their closed interval hull. The point generators are idempotent and pairwise commute; by associativity these identities hold in their generated semigroup. This semigroup contains every interval. Thus \(I*I=I\) for all intervals, and (1) on diagonal intervals gives \(\max(s_1+s_2)=1\). Since \(s_1+s_2\ge t_1+t_2=1\), all coefficients have \(s_i=t_i\). Their \(t_1\) range \([0,1]\) gives \(\max(h_K,h_L)\), the support of the convex hull of the union. Conversely, all displayed operations are associative: this is immediate except perhaps the half difference formulas, for which \(D\) is Minkowski additive and \(D^2=D\); the \(+_p\) summands are already origin-symmetric.

## 3. The axis-segment cases

It suffices to treat the case where \(T\) is a nonconstant segment with \(t_2=b_0\) constant. The left zero map sends any point \(x\) to \(b_0 x\), so \(b_0\in\{0,1\}\) by idempotence. If \(b_0=0\) and \(\max s_2=1\), then \(L_0=D\). The commuting identity \(L_0R=RL_0\) is impossible on point 1, since \(R(1)\) has positive width but \(L_0(1)=0\). Thus \(\max s_2=0\) and the operation is \(R(K)\) with \(R^2=R\).

If \(b_0=1\), then \(s_2=1\) for every coefficient quadruple. The operation has form \(R(K)+L\), and associativity is exactly
\[
        R(R(K)+L)=R(K)+R(L).
 \tag{3}
\]
The two intervals \(R(1)\), \(R(-1)\) are reflections, of common positive radius \(v\). Their Minkowski sum is \([-2v,2v]\). Applying (3) twice, then using positive homogeneity, gives \(R(J+[-r,r])=R(J)+[-r,r]\) for every interval \(J\) and \(r\ge0\). Thus on an interval centered at \(c_J\) with radius \(r_J\) the output center is \(m c_J\) and radius \(r_J+v|c_J|\), where \(m\) is the center of \(R(1)\). Idempotence forces \(m=0\), from the radius of a twice-mapped nonzero point. Inequality (2) gives \(v\le1\). Hence \(h_{R(K)}=r_K+v|c_K|\), the stated \(R_v\). Conversely \(R_v(K)\) is origin-symmetric and \(R_v(A+L)=A+R_v(L)\) whenever \(A\) is origin-symmetric, directly from that support formula. This proves (3). The other axis is obtained by reversing the inputs.

## 4. Unary idempotents and converse scope

A unary line-projection-covariant idempotent has either zero coefficient body or, in \((s,t)\) coordinates, \(\max s=1\) and \(s\ge |t|\). In the latter case it fixes every origin-symmetric set. If there is a nonsymmetric-in-the-origin fixed interval, reverse its orientation to get positive center \(c>0\) and radius \(r\ge0\). Attaining the fixed upper endpoint \(r+c\) forces \((s,t)=(1,1)\) if \(r>0\); if \(r=0\) it forces \(t=1\) and hence \(s=1\) as well. If there is no such fixed interval, idempotence forces all interval outputs, and hence all outputs, to be origin-symmetric. These normalized origin symmetrizers are exactly
\[
        h_{R(K)}(u)=\max_{(s,t)\in A}\{s\,r_K+t\,|c_K|\},
        \qquad A\subset\{0\le t\le s\le1\}
\]
with \(A\) nonempty compact and \(\max_A s=1\). Necessity follows by symmetrizing the coefficient set in the \(t\) coordinate, and sufficiency follows from positive coefficients and identity on symmetric inputs. Such symmetrizers were already studied by GHW; no novelty is claimed for their existence.

In the remaining case \((1,1)\) is present. For an interval of nonnegative center its upper endpoint \(U\) is unchanged because \(s,t\le1\); the zero interval is trivial. Normalize \(U=1\) and denote the lower support by \(z\in[-1,1]\). The map on this coordinate is a continuous nondecreasing function \(f(z)=\max(\alpha+\beta z)\) with \(\alpha,\beta\ge0\), \(f(1)=1\), and \(f(z)\ge z\). The output center remains nonnegative since \(f(z)\le1\). By idempotence, the image of \(f\) is its fixed-point set, an interval \([q,1]\), and monotonicity gives \(f(z)=\max(z,q)\). If \(q=-1\) this is the identity. Otherwise take two distinct \(z\)'s strictly below \(q\): a maximizing affine function at the smaller must have slope zero, since equality is constant at both, hence \(q=\alpha\ge0\). Restoring \(U\) and reversing negative centers gives exactly \(K\mapsto\operatorname{conv}(K\cup(-qK))\), \(0\le q\le1\). This operation is directly idempotent, as \(q^2K\subset\operatorname{conv}(K\cup(-qK))\); for \(q=0\) this is immediate and for \(q>0\) each \(q^2 x\) lies on \([-qx,x]\). All one-input maps qualify for the singleton-direction hypothesis by putting 0 in the used slot; all untouched-summand maps qualify by putting 0 in the symmetrized slot. The common-translation cases qualify on diagonal points. This verifies completeness in the stated scope without requiring any unrestricted vector-associativity claim.
