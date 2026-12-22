# Reitzner’s high-dimensional random simplex means: sharp constants for the simplex, cube and every fixed \(\ell_p\)-ball

**Original scope.** [Matthias Reitzner, Oberwolfach Report 10/2017, printed pp. 519–520](https://ems.press/content/serial-article-files/46672#page=21) asks for the asymptotic mean volume of the convex hull of \(d+1\) independent uniform points in a \(d\)-simplex, then separately in the cube and cross-polytope, as \(d\to\infty\). The report credits the exact ball expectation to Miles and the low-dimensional simplex formulas to earlier authors. The [2019 Alonso-Gutiérrez–Besau–Grote–Kabluchko–Reitzner–Thäle–Vritsiou–Werner work](https://arxiv.org/abs/1906.02471) studies normal approximation of **log** volume (including the unpinned cube and several other pinned models), not the mean of the volume. A targeted search for the three exact mean equivalents and the OWR questions found no exact prior. We prove equivalents for the mean, do not claim new CLTs, and preserve the distinction between unpinned and pinned.

Let
\[
  \mathcal G_d=\frac{\sqrt{d+1}\,2^{d/2}\Gamma((d+1)/2)}{\sqrt\pi\,d!},
\]
the mean volume of the simplex formed by \(d+1\) independent standard Gaussian vectors in \(\mathbb R^d\). Write \(V(K)\) for the random unpinned volume with uniform samples in \(K\). For the unit cube and any \(d\)-simplex \(T\),
\[
 \mathbb EV([0,1]^d)\sim e^{3/20}\,12^{-d/2}\mathcal G_d,\qquad
 \frac{\mathbb EV(T)}{|T|}\sim
 e^{-3/4}\frac{2^{d/2}\Gamma((d+1)/2)}{\sqrt\pi\,(d+1)^d}.
\tag{1}
\]
For each fixed \(1\le p<\infty\), put \(a=d/p+1\), \(\sigma_p^2=\Gamma(3/p)/\Gamma(1/p)\),
\[
 r_{p,d}=\sigma_p\,\frac{\Gamma(a)}{\Gamma(a+1/p)},\qquad
 \kappa_p=\frac{\Gamma(5/p)\Gamma(1/p)}{\Gamma(3/p)^2}-3 .
\]
Then
\[
 \mathbb EV(B_p^d)\sim e^{-\kappa_p/8}\,r_{p,d}^{\,d}\mathcal G_d .
\tag{2}
\]
In particular the unit cross-polytope has constant \(e^{-3/8}\) at scale \(r_{1,d}=\sqrt2/(d+1)\); (2) also agrees with the known Euclidean case. The scale in these formulas is exactly the one stated: dropping a relative \(O(1/d)\) term from a scale before taking its \(d\)-th power can change the leading constant.

## 1. Lifted zonoids, their sections, and the normalization

Work in a \(d\)-dimensional Euclidean space \(H\), realized as all of \(\mathbb R^d\) or as \(\mathbf1^\perp\subset\mathbb R^{d+1}\). Let \(\xi_i\) be independent copies of a fixed real mean-zero variance-one random variable, with fourth cumulant \(\kappa=\mathbb E\xi_i^4-3\) and a finite fifth absolute moment. Below we use the three explicit types: centered standardized uniform, centered exponential, and standardized density proportional to \(e^{-|x|^p}\). Denote by \(Y=P_H(\xi_i)_i\) the orthogonal projection. Suppose \(Y=R X\), where \(R>0\) is independent of \(X\in H\), \(\mathbb ER=1\), \(\mathbb E(1/R)-1=O(d^{-1})\), and the densities of all one-dimensional projections of \(X\) are bounded uniformly in \(d\) and the unit direction. The case \(R=1\) is included. Section 4 checks every condition in the stated cases. The centered variable \(X\) is not assumed symmetric.

Let \(Z\subset H\oplus\mathbb R\) have support \(h_Z(v,w)=\mathbb E|\langle v,X\rangle+w|\), equivalently \(Z=\mathbb E[-(X,1),(X,1)]\). The classical Vitale determinant identity gives
\[
 \mathbb E V_d(\operatorname{conv}(X_0,\ldots,X_d))
   =\frac{d+1}{2^{d+1}}|Z|_{d+1}.
\tag{3}
\]
Indeed the volume of this zonoid is \(2^{d+1}/(d+1)!\) times the expected absolute determinant of independent \((X_i,1)\) columns, by first expanding a sum of segments and then passing to expectations. The simplex volume is that determinant divided by \(d!\). See [Breiding–Bürgisser–Lerario–Mathis, Theorem 5.4 and its Vitale specialization](https://arxiv.org/abs/2109.14996).

For \(-1<s<1\), let \(Z_s=\{x:(x,s)\in Z\}\). It contains zero in its interior: Jensen gives the vertical segment \(\{(0,s):|s|\le1\}\subset Z\) and \(Z\) has interior around zero since \(X\) has full-dimensional law. Its support is
\[
       h_{Z_s}(v)=\inf_{w\in\mathbb R}\{\mathbb E|\langle v,X\rangle+w|-sw\}.
\tag{4}
\]
For example, project \(Z\) onto the \((\langle v,x\rangle,s)\) plane; the upper boundary is a finite concave function of height, so its supporting line at the interior height \(s\) gives equality in this formula.

For a unit \(v\in H\), put \(f_v(w)=\mathbb E|\langle v,X\rangle+w|\) and \(f_v^Y(w)=\mathbb E|\langle v,Y\rangle+w|\). The density bound for \(X\) implies \(f_v'\) is uniformly Lipschitz. Independence gives \(f_v^Y(w)=\mathbb E[R f_v(w/R)]\). Linearize \(f_v\) at \(w\): the linear term in this expectation cancels exactly, because \(\mathbb E[R(w/R-w)]=0\). The uniform quadratic Taylor bound therefore gives
\[
 |f_v^Y(w)-f_v(w)|\le Cw^2\,\mathbb E[R(1/R-1)^2]=O(w^2/d).
\tag{5}
\]
In particular there is no comparison error at \(w=0\).

## 2. A diffuse-direction support expansion with uniform tails

Let \(c=\mathbb E|G|=\sqrt{2/\pi}\) and \(F(w)=\mathbb E|G+w|\) for \(G\sim N(0,1)\). Write \(S_j(v)=\sum_i v_i^j\). For \(\|v\|_\infty\le 2d^{-9/20}\), uniformly in \(w\) in bounded intervals, we have
\[
 f_v^Y(w)
 = F(w)-\frac{c\kappa}{24} S_4(v)(1-w^2)e^{-w^2/2}
   +O\!\left(|w||S_3(v)|+S_3(v)^2+d^{-27/20}\right).
\tag{6}
\]
Here and below constants may depend on the fixed one-coordinate law.

For completeness let \(\phi(t)=\mathbb E e^{it\xi}\). Absolute integration of \(1-\cos\), then Tonelli, gives
\[
 f_v^Y(w)=\frac2\pi\int_0^\infty
        [1-\Re(e^{iwt}\prod_i\phi(tv_i))]\,\frac{dt}{t^2}.
\]
Near zero, \(\log\phi(z)=-z^2/2-i\kappa_3 z^3/6+\kappa z^4/24+O(|z|^5)\) with real \(\kappa_3=\mathbb E\xi^3\). All the stated laws have a Lebesgue density, hence \(|\phi(z)|<1\) for \(z\ne0\) and \(\phi(z)\to0\) at infinity. Together with the quadratic expansion this gives \(|\phi(z)|\le e^{-b\min(z^2,1)}\) for a fixed \(b>0\). If \(\delta=2d^{-9/20}\) bounds all \(|v_i|\), then
\[
 |\prod_i\phi(tv_i)|\le e^{-b\min(t^2,\delta^{-2})},
\]
since \(\min(t^2 v_i^2,1)\ge v_i^2\min(t^2,\delta^{-2})\) and \(\sum v_i^2=1\). Above \(t=d^{1/20}\) its integral with \(t^{-2}\) and the Gaussian reference tail are both exponentially small in \(d^{1/10}\). Below this cutoff the total perturbation of \(-t^2/2\) is uniformly \(o(1)\). Exponentiating and keeping the cubic and quartic linear terms gives an integrated remainder bounded by a constant times \(\sum_i|v_i|^5+S_3(v)^2+S_4(v)^2\); indeed the Taylor remainder and the squared cubic and quartic terms are bounded by the corresponding powers \(t^5,t^6,t^8\) times the Gaussian. Here \(\sum|v_i|^5\le\delta^3\) and \(S_4^2\le\delta^4\). The cubic term is imaginary before multiplication by \(e^{iwt}\), giving the bound \(C|w||S_3|\) after division by \(t^2\). The quartic integral uses \((2/\pi)\int_0^\infty t^2\cos(wt)e^{-t^2/2}dt=c(1-w^2)e^{-w^2/2}\). This proves (6).

For a uniform \(v\) on the unit sphere of \(H\),
\[
 \mathbb E S_4(v)=3/d+O(d^{-2}),\quad
 \mathbb E S_3(v)^2=O(d^{-2}),\quad
 d S_4(v)\to3\text{ in probability},\quad
 P(\|v\|_\infty>d^{-9/20})\le C d\,e^{-b d^{1/10}} .
\tag{7}
\]
These follow by representing \(v\) as a Gaussian in \(H\) divided by its independent radial norm. In the hyperplane case write the Gaussian coordinates as \(G_i-\bar G\); the fourth-power and second-power laws of large numbers are unchanged by \(\bar G\to0\). If \(P=P_H\), the Gaussian moments for the first two bounds are \(3\sum P_{ii}^2\) and \(\sum_{ij}(9P_{ii}P_{jj}P_{ij}+6P_{ij}^3)\), respectively. The latter is \(O(d)\) since \(P=I\) or \(P=I-\mathbf1\mathbf1^\top/(d+1)\), and radial moments divide by \(d(d+2)\) or \(d(d+2)(d+4)\), respectively. The maximum bound uses the Gaussian tail in each coordinate and the exponential lower tail for the radial \(\chi_d\) norm. Thus (6) averages with \(o(d^{-1})\) error at \(|w|=O(d^{-1/2})\). The complementary non-diffuse set has negligible effect: uniformly \(f_v^Y(w)\le 1+|w|\), and the finite-coordinate moments occurring on that set are bounded.

A stronger local uniform statement holds around a set of directions of spherical probability tending to one. Choose \(u\) with \(\|u\|_\infty\le d^{-9/20}\), \(|S_3(u)|\le d^{-3/4}\), and \(dS_4(u)=3+o(1)\) with a deterministic uniform \(o(1)\) chosen by (7). For any unit \(v\) with \(|v-u|\le\eta=d^{-19/40}\), the maximum is still at most \(2d^{-9/20}\). The cubic and quartic sums change by at most \(C d^{-9/20}\eta\) and \(C d^{-18/20}\eta\), respectively, by their gradients on the line segment and \(\|v\|_2=1\). It follows from (5)–(6) that for every fixed \(D<\infty\),
\[
 f_v(w)=F(w)-\frac{c\kappa}{8d}+o(d^{-1})\quad
 \text{uniformly on these caps and } |w|\le D/\sqrt d .
\tag{8}
\]

## 3. Sharp section volumes and height integration

Fix \(y\in\mathbb R\) and put \(s=y/\sqrt d\). Define \(w_s\) by \(F'(w_s)=2\mathbb P(G\le w_s)-1=s\). Then \(w_s=s/c+O(s^3)\), and \(F(w_s)-s w_s=c e^{-w_s^2/2}\). For directions in the caps in (8), the infimum in (4) may be restricted to \(|w|\le D/\sqrt d\) for a sufficiently large fixed \(D\): at both endpoints the quadratic expansion of \(F(w)-s w\) gives a positive margin of order \(1/d\) over its value at \(w_s\), and (8) adds the same constant plus \(o(d^{-1})\) everywhere on the interval. Convexity of \(f_v(w)-sw\) excludes a smaller value beyond those endpoints. Hence on the caps
\[
 h_{Z_s}(v)=b_d(s)+o(d^{-1}),\qquad
 b_d(s)=c e^{-w_s^2/2}-c\kappa/(8d).
\tag{9}
\]
The mean support also has the upper bound \(\int h_{Z_s}\,d\sigma \le b_d(s)+o(d^{-1})\): use \(w_s\) for all directions in (4), and average (5)–(7). Urysohn's inequality (Minkowski averaging over rotations followed by Brunn–Minkowski) now upper-bounds \(|Z_s|\) by \(|B_d|(b_d(s)+o(d^{-1}))^d\).

To match this by a lower bound it is important to convert (9) to radial, not merely support, information. For a good cap center \(u\), the radial function of \(Z_s\) at \(u\) is
\[
   \rho_{Z_s}(u)=\inf_{z\in H,\ z\perp u} h_{Z_s}(u+z).
\]
Indeed unit support directions not having positive dot product with \(u\) never constrain its positive radial distance, and the others uniquely normalize to \(u+z\). On \(|z|\le\eta\), the unit normalized vector is in the cap, and (9) applies. On its boundary the extra factor \(\sqrt{1+\eta^2}\) from homogeneity makes the value strictly greater than at \(z=0\), since \(d\eta^2\to\infty\). By convexity of \(h_{Z_s}(u+z)\) along every ray, no smaller value appears outside. Consequently \(\rho_{Z_s}(u)\ge b_d(s)+o(d^{-1})\) uniformly on the good centers, a set of measure \(1-o(1)\). Polar radial integration provides the matching lower bound. We obtain pointwise in \(y\)
\[
 \frac{|Z_{y/\sqrt d}|}{|B_d|c^d}
 \longrightarrow \exp(-\kappa/8-y^2/(2c^2)).
\tag{10}
\]

There is a uniform Gaussian domination for height integration, even for nonsymmetric \(X\). The density bound gives \(f_v(w)\le f_v(0)+w f_v'(0)+Cw^2\). The mean of \(f_v'(0)\) over the sphere is zero by pairing \(v\) and \(-v\). In (4) choose \(w=s/(2C)\) with the same constant \(C\ge1\) everywhere. Thus the mean support is at most \(\int f_v(0)\,d\sigma-s^2/(4C) \le c(1+C'/d)-s^2/(4C)\), using (5)–(7) at zero. Urysohn and \(1+x\le e^x\) show the left side in (10), extended by zero to \(|y|\ge\sqrt d\), is bounded by \(C_1 e^{-c_1 y^2}\). Integrating (10) gives
\[
       |Z|_{d+1}\sim \frac{2}{\sqrt d}\,|B_d|c^d e^{-\kappa/8}.
\tag{11}
\]
By (3) and \(|B_d|c^d/2^d=2^{-d/2}/\Gamma(1+d/2)\), this is exactly the universal equivalent \(e^{-\kappa/8}\mathcal G_d\) at the scale of \(X\) (use the Gamma duplication formula). To verify the Gaussian baseline directly, restrict the Gaussian column array to the orthogonal complement of the all-ones vector in sample coordinates; the augmented last row contributes \(\sqrt{d+1}\), and an independent square standard Gaussian determinant has mean absolute value \(\prod_{j=1}^d\mathbb E\chi_j=2^{d/2}\Gamma((d+1)/2)/\sqrt\pi\).

## 4. The three models and all fixed \(p\)

For the cube \(R=1\) with independent centered uniform coordinates scaled by \(\sqrt{12}\); \(\kappa=-6/5\). For the regular simplex take \(D=d+1\) independent mean-one exponentials \(E_i\), and \(H=\mathbf1^\perp\). The barycentric vector \(B=(E_i/\sum E_j)_i\) is uniform on the affine regular simplex \(\operatorname{conv}(e_1,\ldots,e_D)\), independently of the sum by the Gamma–Dirichlet change of variables. Set \(R=(\sum E_j)/D\), \(X=D(B-\mathbf1/D)\). Then \(RX=P_H(E_i-1)_i\), with \(\kappa=6\) and \(\mathbb E R^{-1}-1=1/(D-1)\). Rescaling back by \(D^{-d}\) and dividing by the regular simplex volume \(\sqrt D/d!\) gives (1) for any affine simplex.

For \(B_p^d\), take independent \(Y_i^*\) with density proportional to \(e^{-|x|^p}\) and an independent mean-one exponential \(Q\). Set \(S=(\sum |Y_i^*|^p+Q)^{1/p}\); the vector \(U=(Y_i^*/S)_i\) is uniform in \(B_p^d\), independently of \(S\). This is the usual [Barthe–Guédon–Mendelson–Naor representation](https://arxiv.org/abs/math/0503650): each \(|Y_i^*|^p\) is Gamma\((1/p,1)\), the independent signs remain fair, and the normalized positive coordinates have Dirichlet\((1/p,\ldots,1/p,1)\) law; taking the \(p\)-th roots cancels the Dirichlet powers and gives constant density in each orthant. Now \(X=(\mathbb ES/\sigma_p)U\), \(R=S/\mathbb E S\), so \(RX=(Y_i^*/\sigma_p)_i\). From \(S^p\sim\mathrm{Gamma}(a,1)\), \(\mathbb E R^{-1}=\Gamma(a+1/p)\Gamma(a-1/p)/\Gamma(a)^2=1+O(d^{-1})\) and \(\mathbb E R^2=1+O(d^{-1})\) by the fixed-shift Gamma ratios. The variance and fourth cumulant are exactly the stated \(\sigma_p^2\) and \(\kappa_p\); scaling from \(X\) to \(U\) gives (2).

In every case \(X\) is a centered uniform convex-body law up to linear scaling, hence its one-dimensional projections have log-concave densities. Their variances are \(1/\mathbb E R^2\), bounded below uniformly: \(Y\) has identity covariance on \(H\), and \(R\) is independent; for the simplex \(\mathbb E R^2=1+1/D\). The elementary one-dimensional log-concave density bound by a constant times inverse standard deviation (e.g. [Lovász–Vempala, Lemma 5.5](https://faculty.cc.gatech.edu/~vempala/papers/logcon.pdf)) supplies exactly the uniform density premise of (5). All characteristic-function hypotheses used in (6) hold for the indicated fixed product laws.
