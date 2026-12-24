# Eisenberg–Sullivan random-triangle rotundity conjectures: two sharp maxima and a counterexample

**Original questions and priority.** [Bennett Eisenberg and Rosemary Sullivan, *A Modification of Sylvester’s Four Point Problem*, Math. Mag. 84 (2011), 173–184](https://doi.org/10.4169/math.mag.84.3.173) divides the expected area of a triangle from three independent points by the expected squared distance between two independent points from the same law. Their Conjecture 1 (printed p.178) proposes the disk for uniform convex populations; Conjecture 3 (p.180) proposes normalized arclength on a circle for arbitrary populations, and Conjecture 4 (p.180) proposes a larger ratio on the arclength boundary than in the uniform interior of every convex body. The first two proposed maxima are correct, uniquely up to similarities, and hold in every dimension with the natural normalization. The arclength comparison is false. Their Conjecture 2, the linear orbit of a regular polygon, is already an immediate consequence of their own covariance-whitening Theorem 1 and is not claimed afresh. [Eisenberg (2015)](https://doi.org/10.1016/j.spl.2014.10.009) discusses the closely related multivariate Gini ratio and the proposed circular extremizer. The lift-zonoid volume identity used here is classical [Vitale (1991)](https://doi.org/10.1214/aoap/1177005938), stated expressly for simplices by [Koshevoy–Mosler (1997), Theorem 5.1](https://wisotypo3.uni-koeln.de/sites/statistik/pdf_publikationen/1997_KoshevoyM97a_Gini.pdf#page=15). The new step is the one-point variational inequality for the spherical and solid-ball populations. This is not the fixed-volume unnormalized Sylvester question.

## 1. Statements

For a nonconstant probability measure \(\mu\) on \(\mathbb R^d\), \(d\ge2\), with finite second moment, write \(V_d(\mu)\) for the mean \(d\)-volume of a simplex from \(d+1\) independent samples. Put
\[
 R_d(\mu)=\frac{V_d(\mu)}
                  {(\mathbb E|X-X'|^2)^{d/2}},\qquad X,X'\ {\rm iid}\ \mu.
\]
Let \(\sigma\) be normalized area on the unit sphere and let \(\upsilon\) be the uniform probability in the unit ball.
- For every \(\mu\), \(R_d(\mu)\le R_d(\sigma)\), with equality exactly for the uniform laws on round spheres (with arbitrary center and positive radius).
- For uniform probability in any convex body, \(R_d(\mu)\le R_d(\upsilon)\), with equality exactly for balls. The same holds for uniform probability on a positive-volume finite-second-moment set star-shaped about its own centroid.
- More generally the solid-ball conclusion applies whenever \(|X-\mathbb E X|\) has the distribution of \(TU\), with \(T\ge0\) independent of \(U\) of density \(d u^{d-1}\mathbf1_{[0,1]}(u)\). No symmetry or independence of the *direction* of \(X\) is assumed.
- For Eisenberg–Sullivan’s planar ratio these bounds are \(3/(4\pi)\) and \(35/(48\pi)\), respectively. But if \(K_\delta=\operatorname{conv}\{(0,0),(1,0),(1/2,\delta)\}\), then its arclength boundary ratio is strictly smaller than its interior ratio for every \(0<\delta\le1/10\).

For completeness the exact mean constants in arbitrary dimension are
\[
 \begin{split}
 V_d(\sigma)&=\frac{(d+1)s_{d-2}^{\,d+1}}{d(d-1)^d\,s_{d-1}^{\,d}}
                  {\rm B}\left(\tfrac12,\tfrac{d^2-1}2\right),\\
 V_d(\upsilon)&=\frac{\kappa_{d-1}^{\,d+1}}{\kappa_d^{\,d}(d+1)^{d-1}}
                  {\rm B}\left(\tfrac12,\tfrac{(d+1)^2}2\right).
 \end{split}
 \tag{1}
\]
Here \({\rm B}\) is the beta function, \(\kappa_j\) is the \(j\)-ball volume and \(s_j=(j+1)\kappa_{j+1}\) is the \(j\)-sphere area. Divide these by \(2^{d/2}\) and \((2d/(d+2))^{d/2}\), respectively, for the two sharp \(R_d\) bounds. Whitening also gives the affine-invariant sharp bounds for \(V_d(\mu)/\sqrt{\det\operatorname{Cov}\mu}\) when the covariance is nonsingular: \(d^{d/2}V_d(\sigma)\) for arbitrary laws and \((d+2)^{d/2}V_d(\upsilon)\) for uniform convex populations. The equality populations there are, respectively, affine pushforwards of the sphere law and uniform laws in ellipsoids. An affine sphere pushforward is not in general ordinary surface area on its supporting ellipsoid.

## 2. A one-point inequality certifies a global maximizer

Write \(Z_\mu\) for the centered lift zonoid with support \(h_\mu(u,t)=\tfrac12\mathbb E|\langle u,X\rangle+t|\). Its \((d+1)\)-volume is \(V_d(\mu)/(d+1)\): the augmented determinant of \(d+1\) columns \((X,1)\) is \(d!\) times the simplex volume in absolute value, and the lift-zonoid formula divides its expectation by \((d+1)!\). Equivalently, for a finitely supported law use the zonotope sum over \((d+1)\)-tuples of distinct segments (each unordered tuple once); approximation in finite first moment extends this identity. The support function is linear in \(\mu\), so Brunn–Minkowski makes \(V_d^{1/(d+1)}\) concave on probability laws. This concavity is on **mixtures of populations**, not Minkowski sums of their domains.

Let \(\eta\) be \(\sigma\) or \(\upsilon\), and set \(F_\eta(x)=\mathbb E\operatorname{vol}_d(\operatorname{conv}(x,Y_1,\ldots,Y_d))\) for \(Y_i\) iid from \(\eta\). Along the law \((1-\varepsilon)\eta+\varepsilon\mu\) the right derivative of \(V_d\) at zero is
\[
 (d+1)\left(\int F_\eta(x)\,d\mu(x)-V_d(\eta)\right),
 \tag{2}
\]
by expanding the product probability. All first variations are finite by the first moment and the determinant bound. Thus \(\int F_\eta d\mu\le V_d(\eta)\) is sufficient for the global volume bound by concavity of the root. Equality of positive endpoint volumes then forces equality in Brunn–Minkowski (the concave root is bounded above by its nonincreasing tangent and below by the constant chord). The centered lift zonoids of equal volume must coincide. Knowledge of \(h_\mu(u,t)\) for every \(t\) determines the law of \(\langle u,X\rangle\) from right derivatives, and Cramér–Wold determines the whole law. So the equality after normalization is exactly \(\eta\).

## 3. Spherical and solid-ball one-point potentials

Let \(\alpha_S=(d-2)(d+1)/2\) and \(\alpha_B=(d-1)(d+2)/2\). Both are nonnegative. We show that for \(\eta=\sigma\) (respectively \(\upsilon\)) there is a positive constant \(c_\eta\) such that
\[
 F_\eta(x)
  =c_\eta\int_{S^{d-1}}\int_{-1}^1
     |\langle x,n\rangle-t|(1-t^2)^{\alpha_\eta}\,dt\,dS(n).
 \tag{3}
\]
Here all surface integrations before normalization are ordinary area measure.

The \(d\) random reference vertices affinely span a hyperplane almost surely; represent it with unit normal \(n\), height \(t\in(-1,1)\), and let \(r=(1-t^2)^{1/2}\). In the spherical case write its vertices \(y_i=tn+r u_i\), with \(u_i\in S^{d-2}\subset n^\perp\). This parametrizes each tuple twice (the two orientations). Angular coordinate variations contribute \(r^{d(d-2)}\) to the Jacobian on the product of \((d-1)\)-spheres. In the tangent space at \(y_i\) the remaining unit normal to those angular coordinates is \(r n-t u_i\). Differentiating in \(t\) gives component \(1/r\); differentiating in any normal-direction coordinate \(\nu\in n^\perp\) gives component \(-\langle \nu,u_i\rangle\), since the moving frame has \(\langle D_\nu u_i,n\rangle=-\langle u_i,\nu\rangle\) and \(\langle D_\nu u_i,u_i\rangle=0\). Thus the Jacobian factor after the angular coordinates is \(r^{-1}|\det[(u_i,1)]|\), using \(n^\perp\)-coordinates. This is valid on regular charts, whose exceptional affine-dependence sets have area-product measure zero; for \(d=2\) the angular \(S^0\)'s simply have counting measure. The determinant equals \((d-1)!\) times the facet volume in these scaled coordinates. The volume with new vertex \(x\) supplies another facet-volume factor, scaled by \(r^{d-1}\), times \(|\langle x,n\rangle-t|/d\). Combined powers give \(r^{d(d-2)-1+d-1}=(1-t^2)^{\alpha_S}\).

For the solid ball use \(y_i=tn+v_i\), \(v_i\in n^\perp\cap rB\), keeping their plane coordinates as free coordinates. After those, the normal Jacobian has rows \((-\langle \nu,v_i\rangle,1)\) over an orthonormal normal-coordinate basis \(\nu\). This is the ordinary hyperplane Blaschke–Petkantschin factor. On scaling \(v_i=r u_i\) the \(d\) Lebesgue plane measures give \(r^{d(d-1)}\), the Jacobian gives \(r^{d-1}\), and the facet volume supplies another \(r^{d-1}\). The product is \(r^{(d-1)(d+2)}=(1-t^2)^{\alpha_B}\), proving (3).

For any even nonnegative density weight \(w(t)\) nonincreasing on \(t\ge0\), extended by zero off \([-1,1]\), put \(f(a)=\int|a-t|w(t)\,dt\). For \(s>0\),
\[
 \frac{d}{ds} f(\sqrt{s})=\frac1{\sqrt{s}}\int_0^{\sqrt{s}} w(t)\,dt ,
\]
which is nonincreasing in \(s\) as an average of a decreasing function. Thus \(s\mapsto f(\sqrt{s})\) is concave, including at zero by continuity. In (3), fixing a direction of \(x\) replaces \(s=|x|^2\) by \(s\,n_1^2\). Rotational invariance and integration therefore show
\[
 F_\eta(x)=\Phi_\eta(|x|^2)
 \quad\text{for a concave function }\Phi_\eta .
 \tag{4}
\]

Translate to \(\mathbb E X=0\). For the sphere comparison rescale so \(\mathbb E|X|^2=1\). Jensen in (4) gives \(\int F_\sigma\,d\mu\le\Phi_\sigma(1)=V_d(\sigma)\). Use (2) and the equality analysis. For the ball comparison rescale so \(\mathbb E|X|^2=d/(d+2)\). The stated \(TU\) representation then has \(\mathbb E T^2=1\), and Jensen in \(T^2\) conditional on \(U\) gives \(\int F_\upsilon\,d\mu\le\mathbb E\Phi_\upsilon(U^2)=V_d(\upsilon)\). For uniform \(K\) star-shaped about the translated centroid, polar integration supplies the representation: choose direction with weight proportional to its radial function to the \(d\)th power, take \(T\) that radius, and independently take \(U\) with the stated power density. In particular every convex body satisfies the hypothesis. The Euclidean normalization uses \(\mathbb E|X-X'|^2=2\mathbb E|X|^2\); the determinant-covariance conclusions use an invertible whitening transform followed by scaling.

Here is a check of (1). In (3) the constant is \(\frac{(d-1)!}{2d}\) times the ratio of the reference plane-coordinate measure to the original measure, raised to power \(d\), times the squared mean facet volume in the sense \(\mathbb E[B_{d-1}^2]\). For \(d\) iid points in \(\mathbb R^{d-1}\) with covariance \(\Sigma\), expansion of the augmented determinant squared gives \(\mathbb E B_{d-1}^2=d!\det\Sigma/((d-1)!)^2\) (the rows are independent, their common second-moment matrix has determinant \(\det\Sigma\)). The plane covariance is \(I/(d-1)\) for the sphere slice and \(I/(d+1)\) for the ball slice. Thus the constants in (3) are \(s_{d-2}^d/[2(d-1)^{d-1}s_{d-1}^d]\) and \(\kappa_{d-1}^d/[2(d+1)^{d-1}\kappa_d^d]\). Average (3) also over \(x\sim\eta\). Its projected coordinate has power density with exponent \((d-3)/2\) or \((d-1)/2\), respectively. For any \(a,b>-1\), the unnormalized integral of \(|u-t|\) against the two weights \((1-u^2)^a(1-t^2)^b\) on the square is
\[
 \int_{[-1,1]^2}|u-t|(1-u^2)^a(1-t^2)^b\,du\,dt
   =\left(\frac1{a+1}+\frac1{b+1}\right){\rm B}\left(\frac12,a+b+2\right).
\]
Use the four quadrants, which combine to \(4\max(u,t)\) on the positive square, and integrate the larger coordinate first. Multiplying the stated angular and projection normalizations gives exactly (1).

## 4. The thin triangle reverses the boundary inequality

Let \(K_\delta\) be as in §1. The expected area of a random triangle uniformly sampled from a population triangle is its area divided by 12, already used in Eisenberg–Sullivan’s Example 2A. Here it is \(\delta/24\). Interior horizontal variance is \(1/24\) and vertical variance is \(\delta^2/18\), by the uniform barycentric (Dirichlet \((1,1,1)\)) coordinates. Thus the interior ratio is
\[
 \frac{\delta}{2(1+4\delta^2/3)} \ \ge\ \frac{75}{152}\delta,\qquad 0<\delta\le1/10.
\tag{5}
\]
For arclength on \(\partial K_\delta\), the horizontal coordinate is exactly uniform on \([0,1]\); conditional on it the vertical coordinate is \(\delta B f(x)\), where \(f(x)=2\min(x,1-x)\) and \(B\) is Bernoulli independent of \(x\), with
\(p=\Pr(B=1)=\sqrt{1+4\delta^2}/(1+\sqrt{1+4\delta^2})\).
This follows from the constant slope magnitude \(2\delta\) on both slanted pieces and the horizontal base. For ordered independent horizontal coordinates \(x_1<x_2<x_3\), the chord between the first and third rescaled boundary points has height \(c\in[0,f(x_2)]\) at \(x_2\), by concavity of \(f\). The conditional expected vertical gap of the middle point to that chord is \(p f(x_2)+(1-2p)c\le p f(x_2)\), since \(p\ge1/2\). Thus the expected boundary sample area is at most \(\frac12 \delta p\,\mathbb E[(x_3-x_1)f(x_2)]\). The conditional expected gap \(x_3-x_1\) given the median \(x_2\) is \(1/2\), and the median density is \(6x(1-x)\). Since \(\int_0^1 x(1-x)f(x)\,dx=5/48\), the mean area is at most \(5\delta p/32\). The expected squared line length is at least its horizontal contribution \(1/6\). Therefore the arclength ratio is at most \(15\delta p/16\). For \(\delta\le1/10\), \(\sqrt{1+4\delta^2}\le1.02\), so this is at most \((765/1616)\delta<(75/152)\delta\), strictly below (5). As \(\delta\downarrow0\) the arclength ratio indeed has leading coefficient \(15/32\) and the interior has coefficient \(1/2\). This is a fixed explicit counterexample family for Conjecture 4 using exactly the prescribed arclength measure.
