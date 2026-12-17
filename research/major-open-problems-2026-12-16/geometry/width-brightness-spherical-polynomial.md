# Width and brightness determine spherical-polynomial convex bodies

Research proof, 17 December 2026. The leading-term argument and projection reduction have been independently checked. A spherical-polynomial support function means a support function on \(S^{d-1}\) given by a polynomial in the ambient coordinates, or equivalently by a finite sum of spherical harmonics. No bound on the degree, proximity to a ball, or positive-curvature assumption is imposed.

**Theorem.** In every dimension \(d\ge3\), two convex bodies with spherical-polynomial support functions and the same width and the same k-dimensional projection-volume function, for any fixed \(2\le k\le d-1\), are translates or central reflections of one another. If only proportionality of the width and brightness functions is assumed, the same homothety conclusion (allowing reflection) holds when one body is centrally symmetric, or when the widths are constant on the sphere. In particular a spherical-polynomial body of constant width and constant k-dimensional projection volume is a ball, in every dimension.

An additional nonpolynomial Nakajima case is proved in §4: the conclusion for a constant-width, constant-brightness body holds if almost every sphere point has an open neighborhood on which the support function agrees with a rational function whose denominator is a product of complex affine-linear functions nonvanishing on the real unit sphere. Polynomial pieces are allowed. The single-body rational method overlaps Kiwi’s earlier companion, noted in §4. In all statements involving two polynomial support functions, full brightness can also be replaced by any one fixed projection dimension (2\le k\le d-1); see §5. There is no unrestricted solution of higher-dimensional Nakajima.

## 1. Geometric input and a leading-term lemma

Let \(m=d-1\), \(q(x)=x\cdot x\), and set \(B[u]=\nabla^2_Su+uI\) for the spherical radius matrix of a function \(u\). Width is \(h(x)+h(-x)\). For \(C^{1,1}\) support functions, the area formula expresses brightness as half the spherical cosine transform of \(\det B[h]\); that transform is injective on even measures. Accordingly equality of brightness means equality of the even parts of these determinants. The exact weak formulas and the \(C^{1,1}\) regularity of constant-width support functions are [Howard, Corollary 2.6, Lemma 3.8, and Proposition 3.9](https://ralph-howard.com/Papers/Reprints/brightness.pdf). These formulas permit singular curvature matrices. On antipodal tangent spaces identified in the ambient coordinates, \(B[a]\) is even for even \(a\) and odd for odd \(a\). Thus if \(h=a+f\) with \(a\) even and \(f\) odd, the even determinant is
\[
 P(a,f)=\frac{\det(B[a]+B[f])+\det(B[a]-B[f])}{2}.
\]
Linear terms of support functions represent translations and are in the kernel of \(B\).

For polynomial functions \(u_0,\dots,u_k\) on the sphere, write their unique harmonic polynomial expansions as \(\sum_j F_{i,j}|_S\), each \(F_{i,j}\) an ambient homogeneous harmonic polynomial of degree \(j\). Remove all linear terms. Let their respective largest degrees be \(l_i\), with nonzero top harmonics \(F_i\), and \(s_i=(1-l_i)F_i\), so \(s_i\ne0\). For nonnegative \(a_i\) with \(\sum a_i=m\), let \(T_a\) be the coefficient of \(\prod_i z_i^{a_i}\) in \(\det(\sum_i z_i B[u_i])\). Then \(T_a\) has a polynomial representative of degree at most \(D=\sum_i a_i l_i\), whose degree-\(D\) part equals
\[
 \frac{m!}{\prod_i a_i!}
 \left(1+\frac{\sum_i a_i l_i}{m}\right)\prod_i s_i^{a_i}.
 \tag{1}
\]
Its top part is nonzero and is not divisible by \(q\).

To verify this, let \(H=\sum_{i,j}z_i D^2F_{i,j}\), \(s=\sum_{i,j}z_i(1-j)F_{i,j}\). On \(q=1\) the matrix \(\sum_i z_i B[u_i]\) is \(sI+H|_{x^\perp}\), using the Hessian compression, not the restriction of the image. Put \(T=H|_{x^\perp}\). The compression characteristic polynomial is \(x^{\mathsf T}\operatorname{adj}(tI_d-H)x\). Its coefficient \(\sigma_b(T)\) is a polynomial represented by terms with \(b\) factors of \(H\) and at most two additional factors from \(x\). For \(b=0\) use the representative 1; for \(b=1\) use \(\operatorname{tr}H-x^{\mathsf T}Hx\). In
\[
 \det(sI+T)=s^m+s^{m-1}\sigma_1(T)+\sum_{b=2}^m s^{m-b}\sigma_b(T)
\]
the coefficient of the specified \(z\)-monomial in the last sum has degree at most \(D-2b+2<D\) termwise. The first term contributes the multinomial factor in (1). In the second term the top contribution from the \(i\)-th choice for \(\sigma_1\) is \(-x^{\mathsf T}D^2F_i x=-l_i(l_i-1)F_i=l_i s_i\), by Euler homogeneity (zero when \(l_i=0\)). The count of placements for that choice is \(a_i/m\) times the multinomial factor. This proves (1).

Over \(\mathbb C\), \(q\) is irreducible for \(d\ge3\) (a product of two linear forms would have rank at most two). No nonzero homogeneous harmonic polynomial is divisible by \(q\), by the harmonic or Fischer decomposition of homogeneous polynomials and its directness after complexification. Thus the product in (1) is not divisible by \(q\). Also a polynomial vanishing on the whole real sphere is divisible by \(q-1\): divide by the monic quadratic in \(x_d\), and evaluate the remainder on the two branches \(x_d=\pm\sqrt{1-|x'|^2}\) with \(|x'|<1\). This forces both remainder coefficients to vanish. Consequently a polynomial identity on \(S^{d-1}\) must have highest homogeneous difference divisible by \(q\); in particular a single surviving term in (1) of strictly greater degree cannot cancel. The same test applies to an identity on any open sphere patch, by real analyticity and connectedness.

## 2. Exact width and brightness

The common even support part is \(a=(h(x)+h(-x))/2\), a nonzero support function of an origin-symmetric body. Its top degree \(s\) is even. Let \(f,g\) be the odd parts of the two support functions with their linear terms removed. Every nonzero one has odd top degree at least three. In \(P(a,f)\) the term with \(j\) copies of \(\,B[f]\) and \(m-j\) copies of \(B[a]\) is present just for even \(j\). By (1) it has intrinsic top degree
\[
 D_j=(m-j)s+j\ell
\]
when \(\ell=\deg f\). The term \(j=0\), common to both bodies, may be removed from the comparison. If \(f\ne0\), the largest remaining degree is at \(j_\ast=2\lfloor m/2\rfloor\) when \(\ell>s\), and at \(j=2\) when \(\ell<s\). The maximal degree over the nonzero even \(j\)'s is strictly increasing as a function of \(\ell\), since each \(D_j\) is strictly increasing. If just one odd part is zero, or their top degrees differ, the highest-degree difference cannot vanish on the sphere.

Now suppose both degrees equal \(\ell\), with top harmonics \(F,G\). For the single maximizing even \(j\) the top difference is a nonzero common scalar times \(F_s^{m-j}(F^j-G^j)\), where \(F_s\) is the top harmonic of \(a\). Hence \(q\mid F^j-G^j\) over \(\mathbb C\). By irreducibility and factoring the difference of powers, \(q\mid F-\zeta G\) for some \(j\)-th root of unity \(\zeta\). This difference is harmonic, so \(F=\zeta G\), and reality gives \(\zeta=1\) or \(-1\). Replace the second body by its central reflection if necessary, so the top parts now agree.

If \(w=f-g\ne0\), its top degree \(k\) is odd with \(3\le k<\ell\). Expand the difference \(P(a,g+w)-P(a,g)\) using three variables in (1). For each even \(j\ge2\) counting total odd factors, the largest possible degree in that difference is
\[
 (m-j)s+(j-1)\ell+k.
\]
It comes uniquely from taking one \(w\) and \(j-1\) copies of \(g\); taking more \(w\)'s gives strictly lower degree. This largest degree over \(j\) again occurs uniquely at the largest even \(j\) if \(\ell>s\), and at \(j=2\) otherwise. Its top term is a nonzero product of harmonics by (1), contradiction. Thus \(w=0\), proving uniqueness up to the removed translation and possible reflection.

## 3. Proportional data in two classes

First rescale to exact equality of widths and write the brightness condition \(P(a,f)=\beta P(a,g)\) with \(\beta>0\). If the second body is centrally symmetric then \(g=0\) after removing a linear term. If \(\ell>s\), the largest even \(j\) has degree strictly higher than the \(j=0\) term and survives; this is impossible. If \(\ell<s\) and \(\beta\ne1\), the \(j=0\) term of degree \(ms\) survives, also impossible. If \(\beta=1\), \(j=2\) survives. Thus \(f=0\), and the equal-width bodies agree up to translation.

For constant width \(a=R>0\), so \(s=0\). If exactly one odd part is nonzero or their top degrees differ, the largest degree in \(P(a,f)-\beta P(a,g)\) again survives, for \(j=j_\ast\). If both top degrees equal \(\ell\), divisibility of \(F^{j_\ast}-\beta G^{j_\ast}\) forces \(F=\pm rG\) for \(r=\beta^{1/j_\ast}\) by the same complex factorization and harmonicity. Reflect \(g\) to take the plus sign. Now compare \(f\) with \(rg\); it need not be a support function for the algebraic comparison. Let \(w=f-rg\), degree \(k\in[3,\ell-1]\) if it is nonzero. The difference
\[
 [P(a,rg+w)-P(a,rg)]+[P(a,rg)-\beta P(a,g)]
\]
has a unique highest term from \(j=j_\ast\), one \(w\), and \(j_\ast-1\) copies of \(rg\) in the first bracket: its degree \((j_\ast-1)\ell+k\) exceeds every degree in the second bracket, at most \((j_\ast-2)\ell\) since \(r^{j_\ast}=\beta\). This contradicts (1). Hence \(w=0\). If \(r^{j_\ast}=\beta\) but \(\beta\ne1\), the \(j=0\) term in the second bracket is nonzero. Choose the largest even index \(j\) with \(r^j\ne\beta\); its degree \(j\ell\) is uniquely maximal and forbidden by (1). Thus \(r=\beta=1\), as claimed. If both odd parts are zero this also follows directly.

## 4. A piecewise rational Nakajima extension

The prior Kiwi companion `geometry/nakajima-rational-support-rigidity.md` treats globally rational support functions regular near the real sphere and projection-order reductions. The calculation below is stated only for local pieces, and the proof is not a novelty claim for the globally rational sphere case.

Assume constant width \(2R\) and constant brightness. Put \(f=h-R\); globally \(f\) is odd and \(C^{1,1}\), and \(P(R,f)\) is constant a.e. On any open patch where \(f\) is represented by a rational function \(f_0\) with denominator a product of affine-linear factors nonvanishing on the real sphere, the same equation is a rational identity on the smooth irreducible complex affine quadric \(Q=\{q=1\}\): its numerator is a polynomial vanishing on a real open patch and hence divisible by \(q-1\). No oddness outside the patch is assumed for \(f_0\).

A nonconstant affine-linear factor defining a potential pole is \(t=v\cdot x-b\). Nonvanishing on the real sphere implies \(b\ne0\) (a complex linear homogeneous equation imposes at most two real conditions) and \(v\cdot v\ne b^2\). For the latter, if equality and \(b\ne0\), divide by \(b\) and write \(v/b=u+iw\) with real \(u,w\), so \(|u|^2=1+|w|^2,\ u\cdot w=0\). There is a real unit \(x\) with \(u\cdot x=1,\ w\cdot x=0\), by completing \(u/|u|^2\) in the orthogonal complement of \(u,w\) (of dimension at least one). This contradicts nonvanishing. The section \(D=Q\cap\{t=0\}\) is nonempty, smooth, and irreducible: if \(v\cdot v\ne0\), put \(v\) on a coordinate axis over \(\mathbb C\), so that the section is a nonzero-level quadric in \(d-1\ge2\) variables; if \(v\cdot v=0,\ b\ne0\), use a dual null pair so the section is a polynomial graph over \(d-2\) coordinates.

At a generic point of a genuine pole, write \(f_0=t^{-p}U\) with \(p\ge1\) and \(U\) holomorphic nonzero there. On \(Q\), with the complexified spherical metric,
\[
 \nabla_Qt=v-(b+t)x,\quad
 \nabla_Qt\cdot\nabla_Qt=v\cdot v-(b+t)^2,\quad
 \nabla_Q^2t=-(b+t)I.
\]
The tangent metric is nondegenerate, and the normal to \(D\) inside \(Q\) is non-isotropic. In an orthonormal local frame with first vector in the gradient direction and the others tangent to the levels of \(t\), the leading normal entry of \(B[f_0]\) is \(p(p+1)U(\nabla_Qt\cdot\nabla_Qt)t^{-p-2}\), off-diagonal entries connecting it to the tangent block are \(O(t^{-p-1})\), and the leading tangent block is \(pUb\,t^{-p-1}I\). These follow by differentiating \(t^{-p}U\) twice; the terms with \(dU\) and \(dt\) vanish on two tangent vectors. Hence \(\sigma_j(B[f_0])\) at its top pole order \(j(p+1)+1\) has coefficient
\[
 \binom{m-1}{j-1}p^{j}(p+1)b^{j-1}U^j(v\cdot v-b^2)\ne0
 \quad\text{along }D,\quad 1\le j\le m.
\]
The pole order strictly increases with \(j\); the top even term \(j=j_\ast\) cannot be canceled within \(P(R,f_0)\), contradiction. Thus \(f_0\) has no poles from the specified denominator. Each factor above cuts out a prime divisor in the coordinate ring of \(Q\) (its quotient ring is the reduced irreducible section), so cancel its powers in that ring. We conclude that \(f_0\) is a polynomial restricted to \(Q\). Applying (1) to the constant equation \(P(R,f_0)=\text{constant}\) forbids all top degrees \(\ge2\), whether odd or even, since this equation itself includes only even numbers of copies of \(B[f_0]\). Thus \(B[f]\) is a scalar matrix almost everywhere on these patches.

Finally \(B[f]\) is weakly Codazzi on the sphere, by covariant commutation for smooth approximations and passage to distributions from \(C^{1,1}\). If \(B[f]=c(x)I\) a.e., the Codazzi equation after contracting two indices gives \((m-1)\,dc=0\) distributionally. Hence \(c\) is constant; the antipodal oddness of \(B[f]\) forces \(c=0\). Now \(\Delta_S f+mf=0\) implies \(f\) is a first spherical harmonic, giving the asserted translated ball. This includes any full-measure family of polynomial patches, not just finite partitions.

## 5. Projection order \(k\), not just full brightness

For any \(2\le k\le d-1\), suppose the data are width and the \(k\)-projection function, assigning \(|P_EK|_k\) to each \(k\)-dimensional subspace \(E\). Restrict to each \((k+1)\)-dimensional vector subspace \(W\). The orthogonal projections of the bodies onto \(W\) have polynomial support functions given by their original restrictions; projected widths remain the widths on \(W\); and for \(E\subset W\), \(P_EP_WK=P_EK\). Thus the \(k\)-projection functions are the full brightnesses of the two bodies inside \(W\). In the proportionality cases, the same rescaling of widths works on every \(W\); the centrally symmetric comparator and constant-width hypotheses are inherited. The preceding theorem inside \(W\) shows that the respective odd-function difference or sum restricts to a linear form on \(W\).

To show that the reflection choice globalizes, let \(F=f-g\), \(G=f+g\) for the two odd parts after width normalization. If neither is linear, \(B[F]\) and \(B[G]\) are analytic tensor fields, neither identically zero, so their respective nonzero loci are open dense. Choose \(u\) in their intersection. There is a tangent \(v\) with both \(B[F]_u(v,v)\) and \(B[G]_u(v,v)\) nonzero, since the nonzero homogeneous quadratic forms have proper zero sets. Choose \(W\) containing \(u,v\) of dimension \(k+1\). On the totally geodesic sphere \(S\cap W\), both restricted radius forms are nonzero on the given tangent vector, contrary to at least one of the restricted functions being linear. Therefore \(F\) or \(G\) is globally linear. In the case of proportional data, the proof in every \(W\) first forces brightness proportionality factor one after normalization, so the same globalization applies. The sphere-projection reduction was also used in the earlier rational-support companion.

**Prior and limits.** [Goodey–Schneider–Weil (1997)](https://londmathsoc.onlinelibrary.wiley.com/doi/abs/10.1112/S0024609396001968) prove generic width/brightness determination in Baire category and provide examples of noncongruent bodies even with all projection functions equal. Genericity does not settle a fixed polynomial class, and there is no general uniqueness claim here. [Howard (2006)](https://ralph-howard.com/Papers/Reprints/brightness.pdf) settles constant width and constant brightness in \(d=3\) for arbitrary bodies and a relative theorem for a regular symmetric comparator; [Howard–Hug, §§1–2](https://ralph-howard.com/Papers/Reprints/nakajima.pdf) extend to other projection orders and explicitly leave full brightness \(d\ge4\), with smooth revolution cases known. The finite-polynomial mechanism is a highest-degree calculation on the complex null cone; the rational-patch result uses only the explicitly described poles, not all rational supports. Targeted searches for finite harmonic/polynomial support width–brightness inverse results found no earlier match. The [rational-support companion](nakajima-rational-support-rigidity.md) separately covers globally rational regular support functions for constant width and constant projection volume, and proves the symmetric polynomial comparator result. The new lead here is the inverse theorem for two unrestricted spherical-polynomial supports. The priority search is not definitive.
