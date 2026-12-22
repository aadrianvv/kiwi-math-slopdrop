# Exact geometric rate and an inverse theorem for the Chebyshev Widom factors

Let \(K\subset\mathbb C\) be a nondegenerate full continuum (compact connected, with connected complement). Let \(\Psi\) be its exterior inverse conformal map, normalized by
\[
 \Psi(w)=c w+c_0+\sum_{j\ge1}c_j w^{-j},\qquad |w|>1,\quad c=\operatorname{cap}K.
\]
Let \(T_n\) be its extremal monic degree \(n\) polynomial and \(W_n=\|T_n\|_K/c^n\). Define \(r_*(K)\in[0,1]\) to be the infimum of all \(r\in[0,1)\) with the following property: \(\Psi\) continues holomorphically to \(|w|>r\) (with its simple pole at infinity), and for every \(|v|=1\) the only preimage of \(\Psi(v)\) in \(|w|>r\) is \(v\), which is simple. If the set is empty, put \(r_*(K)=1\). This is a boundary-preimage radius; it is not the radius of univalence on the entire annulus.

Then
\[
                 \boxed{\quad\limsup_{n\to\infty}(W_n-1)^{1/n}=r_*(K).\quad} \tag{1}
\]
In particular \(W_n-1\) tends to zero geometrically if and only if \(K\) is the closure of a Jordan domain with regular analytic boundary, and \(r_*(K)=0\) occurs only for disks. The same root rate holds for the uniform Faber remainder \(\sup_{|w|>1}|F_n(\Psi(w))-w^n|\) and for the uniform relative Chebyshev error \(\sup_{|w|>1}|T_n(\Psi(w))/(c^n w^n)-1|\). These are root rates (limsup), not asymptotic equivalents. No smoothness or Jordan assumption is required before the conclusion.

**Scope and priority.** The direct implication from regular analyticity to some geometric rate is classical, from [Faber 1919/1920](https://doi.org/10.1515/crll.1920.150.79); see the explicit upper estimate in [Hübner–Rubin, (8), p.4](https://arxiv.org/pdf/2405.05067v3#page=4). The Faber generating function and contour-far remainder are classical (for example [Miña-Díaz–Rubin–Wennman, (2.2)–(2.3)](https://arxiv.org/pdf/2509.22588#page=6)); their piecewise Dini limit theorem is separate and credited. A different inverse theorem of [Saff–Totik (1990)](https://doi.org/10.1137/0521044), restated in [Christiansen–Simon–Zinchenko, IV, Theorem 3.6](https://arxiv.org/abs/1812.10667), starts from a zero-free boundary collar under connectedness hypotheses, not from the scalar norm rate. The claim here is an inverse from the scalar extremal norm, and its sharp boundary-preimage radius. Targeted searches did not locate this exact converse or rate identity; no claim is made about the distinct limit question on corners, the fixed-degree equipotential comparison, or degreewise exact equality of the Faber and Chebyshev polynomials.

## 1. Scalar norm excess controls every Faber coefficient

Write \(P_n=T_n/c^n\), \(\epsilon_n=W_n-1\), and \(H_n(w)=P_n(\Psi(w))/w^n\) on the exterior disk. All cluster points of \(\Psi(w)\) as \(|w|\downarrow1\) lie on \(\partial K\): unbounded escape is excluded by the expansion at infinity, and a finite exterior limit would have exterior conformal coordinate of modulus strictly above one. Thus \(|H_n|\le W_n\) by the maximum principle, with \(H_n(\infty)=1\), so \(\epsilon_n\ge0\). The analytic function \(1+\epsilon_n-H_n(1/\zeta)\) on the disk has nonnegative real part and value \(\epsilon_n\) at zero. The Carathéodory coefficient estimate gives all nonconstant power coefficients in modulus at most \(2\epsilon_n\) (at radius \(r<1\) write them as twice the corresponding positive-real-part Fourier coefficient and take \(r\uparrow1\)).

Let \(F_m\) be the polynomial part of \(\Phi^m\) with leading coefficient \(c^{-m}\), where \(\Phi=\Psi^{-1}\), and \(F_0=1\). Write
\[
 F_m(\Psi(w))=w^m+\sum_{j\ge1} b_{m,j}w^{-j},\quad
 P_n=F_n+\sum_{m=0}^{n-1}a_{n,m}F_m .
\]
An elementary area estimate gives \(\sum_j j|b_{m,j}|^2\le m\). Indeed for each \(R>1\) the signed-area identity for \(F_m\circ\Psi\) on the circle of radius \(R\) is
\[
 \pi\left[mR^{2m}-\sum_{j\ge1} j|b_{m,j}|^2 R^{-2j}\right]
     =\int_{\mathrm{int}(\Psi(R\mathbb T))}|F_m'(z)|^2\,dA(z)\ge0 .
\]
Use the Laurent expansion on the circle, then Green's theorem in the analytic Jordan region \(\mathrm{int}(\Psi(R\mathbb T))\), and let \(R\downarrow1\). In particular \(|b_{m,j}|\le\sqrt{m/j}\). Comparing the nonnegative powers of \(w\) in \(P_n(\Psi(w))\) shows \(|a_{n,m}|\le2\epsilon_n\); comparing the negative powers then shows
\[
 |b_{n,j}|\le 2\epsilon_n\left(1+\sum_{m=1}^{n-1}\sqrt{m/j}\right)
                     \le C n^{3/2}\epsilon_n\qquad(j\ge1). \tag{2}
\]
The first coefficient also has the exact identity \(b_{n,1}=n c_n/c\). For \(|v|>R>1\), the Cauchy formula for the polynomial part, moved past \(z=\Psi(v)\), gives
\[
 F_n(\Psi(v))-v^n
   =\frac{1}{2\pi i}\int_{|w|=R}
            \frac{w^n\Psi'(w)}{\Psi(w)-\Psi(v)}\,dw .
\]
The \(v^{-1}\) coefficient of the reciprocal denominator is \(-1/c\); integrating \(w^n\Psi'\) selects \(-n c_n\). This proves the identity and gives the quantitative consequence \(|c_n|\le Cc\,n^{1/2}\epsilon_n\).

## 2. Analytic extension and exclusion of hidden preimages

Put \(\lambda=\limsup\epsilon_n^{1/n}\le1\). The inequality follows, for example, by the Cauchy bound \(\|F_n\|_K\le C_R R^n\) on any level curve \(\Psi(R\mathbb T)\), \(R>1\), and \(W_n\le \|F_n\|_K\). Suppose \(\lambda<1\). The Laurent-coefficient bound just proved extends \(\Psi\) to \(|w|>\lambda\). Write
\[
 B_n(v)=F_n(\Psi(v))-v^n.
\]
For every \(\lambda<R<1\), on \(|v|=R\) the image \(\Psi(v)\) is compact, and a fixed sufficiently large exterior level curve encloses it. The Cauchy formula there gives \(\sup_{|v|=R}|B_n(v)|\le C D^n\) for constants \(C,D\) independent of \(n\). Hence Cauchy's coefficient bound gives \(|b_{n,j}|\le C D^n R^j\). Combining this with (2) and splitting the sum of coefficients at \(j=L n\) proves
\[
       \sup_{|v|=1}|B_n(v)|\le C_s s^n
                                  \qquad(\lambda<s<1). \tag{3}
\]
Indeed choose a fixed \(s_0\in(\lambda,s)\) to absorb polynomial factors on the first \(Ln\) terms, and choose \(L\) with \(D R^L<s\) for the tail. No boundary regularity was assumed in this argument.

For each fixed \(|v|=1\), the generating function, initially at large \(|w|\), reads
\[
       \frac{w\Psi'(w)}{\Psi(w)-\Psi(v)}
          =\frac{w}{w-v}+\sum_{n\ge1} B_n(v)w^{-n}. \tag{4}
\]
By (3) the series is holomorphic throughout \(|w|>\lambda\). The identity continues as one of meromorphic functions on this connected region. Every zero \(w_*\) of \(\Psi(w)-\Psi(v)\) in that region gives a genuine simple pole on the left with residue \(m_*w_*\) if its multiplicity is \(m_*\) (\(w_*\ne0\)). The right side admits just the pole at \(v\) with residue \(v\). Thus there is no other preimage there, and \(v\) is simple. This proves \(r_*(K)\le\lambda\) when \(\lambda<1\); if \(\lambda=1\) that inequality is automatic.

## 3. Sharp upper rate and geometric implications

If \(r\) is admissible in the definition and \(r<R<1\), use the Cauchy formula for \(F_n(\Psi(v))\) initially on a level circle outside \(|v|=1\). In shrinking its \(w\)-contour to \(|w|=R\) the only pole crossed is the simple pole at \(w=v\), with contribution \(v^n\). The denominator is bounded from zero uniformly for \(|w|=R,|v|=1\), so \(\sup_{|v|=1}|B_n(v)|\le C_R R^n\). The extended \(\Psi\) maps the unit circle onto \(\partial K\): the inclusion follows by taking exterior radial limits, and for each boundary point choose exterior approximants, whose bounded exterior coordinates have a limiting point on the unit circle. Hence \(\epsilon_n\le\|F_n\|_K-1\le C_R R^n\). Taking the infimum gives \(\lambda\le r_*(K)\); if there is no admissible radius use \(\lambda\le1\). This proves (1).

The limiting root of \(\sup_{|w|>1}|B_n(w)|\) is the same: if \(r_*<1\) use the boundary bounds and the maximum principle on the exterior, and \(\epsilon_n\le\sup_{|w|>1}|B_n(w)|\). The latter inequality also holds for a rough continuum by taking exterior approximants to every boundary point (their external moduli tend to \(1\), by the same compactness argument). In all cases \(\sup_{|w|>1}|B_n(w)|\le 1+\|F_n\|_K\), by the maximum principle and uniform approach of \(\Psi(R\mathbb T)\) to \(K\) as \(R\downarrow1\). This supplies the root upper bound \(1\) when \(r_*=1\). When \(r_*<1\), the Faber norms on \(K\) are uniformly bounded, and therefore \(\|P_n-F_n\|_K\le Cn\epsilon_n\) by the triangular coefficient bound. Together with (3), this proves the same root bound for \(\sup |H_n-1|\), taking exterior maxima from the boundary. Its matching lower bound is \(\epsilon_n\le \sup|H_n-1|\); if \(r_*=1\) use also \(\sup|H_n-1|\le2+\epsilon_n\).

If \(r_*<1\), the analytic unit-circle parametrization by \(\Psi\) is injective and regular; hence \(\partial K\) is an analytic Jordan curve and fullness gives its enclosed domain. Conversely an analytic Jordan curve gives an injective holomorphic extension across a sufficiently thin circle collar by Schwarz reflection and compactness (nonzero derivative everywhere, and any sequence of collar collisions approaching the circle would force a boundary collision or violate local univalence). Thus some radius is admissible. If \(r_*=0\), the absence of boundary preimages implies the punctured unit disk is mapped into the bounded interior: this holds in a thin inner collar by conformal continuation, and the image of the punctured disk is connected and avoids \(\partial K\). The map is bounded near zero and extends through it. Since it has only a simple pole at infinity, it is affine, so \(K\) is a disk. The converse is immediate.

For example, for the ellipse \(\Psi(w)=c(w+a/w)+c_0\), \(0<a<1\), secondary preimages of unit-circle values satisfy \(wv=a\), so \(r_*=a\), not the radius \(\sqrt a\) of annular univalence. This rate agrees with the classical exact ellipse computation \(W_n-1=a^n\); the example illustrates why the two radii must be distinguished.
