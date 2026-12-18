# Local \(C^{1,1}\) recovery from central-section surface areas (Gardner Problem 7.6)

**Theorem.** Fix \(2\le k<d\). There is \(\varepsilon_k>0\) such that two origin-symmetric star bodies in \(\mathbb R^d\), whose positive radial functions \(r,s\) satisfy
\[
 \|r-1\|_{W^{2,\infty}(S^{d-1})},\ \|s-1\|_{W^{2,\infty}(S^{d-1})}<\varepsilon_k,
\]
are equal if all corresponding central \(k\)-sections have the same \((k-1)\)-dimensional boundary measure. Here the norm is the sum of the essential suprema of the function, its covariant gradient norm and its covariant Hessian operator norm. For \(d=k+1\), writing the data \(\mathcal A_r(u)\) on unit normals \(u\), we in fact have the uniform two-sided estimate
\[
 c_k\|r-s\|_{L^2(S^k)}
 \ \le\ \|\mathcal A_r-\mathcal A_s\|_{H^{(k-1)/2}(S^k)}
 \ \le\ C_k\|r-s\|_{L^2(S^k)}. \tag{1}
\]
In particular, within a possibly smaller such neighborhood, constant central-section boundary measure forces a ball. This is actual local injectivity for arbitrary pairs, not rigidity merely along analytic deformations.

## 1. A weighted Funk estimate with regularity only in the output

Use normalized area measure on spheres; multiplying the data by \(|S^{k-1}|\) restores literal section area. Set \(a=(k-1)/2\). The ordinary Funk average \(Rg(u)=\int_{v\perp u}g(v)\,d\sigma_u(v)\) satisfies \(\|Rg\|_{H^a}\lesssim\|g\|_2\) on all \(L^2(S^k)\), and \(\|Rg\|_{H^a}\gtrsim\|g\|_2\) on the even subspace. Indeed, by the Funk--Hecke formula its odd multipliers are zero, and its degree-\(2m\) multiplier is
\[
 \frac{C_{2m}^{(k-1)/2}(0)}{C_{2m}^{(k-1)/2}(1)}
 =(-1)^m\frac{\Gamma(k/2)\Gamma(m+1/2)}
                {\sqrt\pi\,\Gamma(m+k/2)}
 \asymp_{\mathrm{abs},\,k}(1+m)^{-a}.
\]
Take the Sobolev norm defined by \(1-\Delta_{S^k}\).

Suppose \(b(u,v)\) is defined on all \(S^k\times S^k\), measurable in \(v\), smooth in \(u\) with a uniform finite derivative bound, and let \(T_b g(u)=\int_{v\perp u} b(u,v)g(v)\,d\sigma_u(v)\). For an integer \(L=L(k)\),
\[
 \|T_bg\|_{H^a}\ \le\ C_k\sup_v\|(1-\Delta_u)^L b(\,\cdot\,,v)\|_\infty\,\|g\|_2. \tag{2}
\]
To see this, expand in a normalized orthonormal real spherical-harmonic basis \(Y_{\ell,i}(u)\) in the output variable alone. The coefficients have
\[
 \|b_{\ell,i}\|_\infty\le C_k(1+\ell)^{-2L}\sup_v\|(1-\Delta_u)^L b(\,\cdot\,,v)\|_\infty.
\]
Multiplication by \(Y_{\ell,i}\) on \(H^a\) has norm at most \(C_k\|Y_{\ell,i}\|_{C^{\lceil a\rceil+1}}\), by Leibniz at integer orders and interpolation. Sobolev embedding bounds this by \(C_k(1+\ell)^J\) for a fixed integer \(J>\lceil a\rceil+1+k/2\). The series
\[
 T_b g=\sum_{\ell,i}Y_{\ell,i}R(b_{\ell,i}g)
\]
converges with the asserted norm bound when \(2L>k+J\), since degree \(\ell\) has \(O_k((1+\ell)^{k-1})\) basis elements. The same choice gives absolute uniform convergence of the kernel expansion; it therefore agrees with the integral for continuous inputs, and the bounded operator extends by density. No derivatives in \(v\) were used.

## 2. A radial first variation without derivative loss

First work with smooth radial functions in \(\mathbb R^{k+1}\). Write \(q=k-1\). For \(v\perp u\), let \(p=\nabla_{S^k\cap u^\perp}r(v)\), \(H=\nabla^2_{S^k\cap u^\perp}r(v)\), and \(w=(r^2+|p|^2)^{1/2}\). The radial graph \(v\mapsto r(v)v\) in \(u^\perp\) has area density \(r^{q-1}w\). Differentiating in a radial direction \(f\) and integrating by parts on the closed great sphere gives \(D\mathcal A_r f=T_{B_r}f\) under normalized area, where
\[
 B_r=\frac{q r^q}{w}-\frac{r^{q-1}\operatorname{tr}H}{w}
       +\frac{r^{q-1}(r|p|^2+\langle Hp,p\rangle)}{w^3}. \tag{3}
\]
Explicitly the derivative before integration by parts is \(((q-1)r^{q-2}w+r^q/w)f+(r^{q-1}p/w)\cdot\nabla f\); use \(\nabla w=(rp+Hp)/w\) and \(w^2-|p|^2=r^2\).

Here is a single uniform smooth extension in the output variable for (3). Extend the spherical Hessian on \(v^\perp\) to an ambient matrix by zero on \(v\), put \(P=I-vv^{\mathsf T}-uu^{\mathsf T}\), and set \(p=P\nabla_{S^k}r(v)\), \(H=P(\nabla^2_{S^k}r(v))P\), and \(w=\sqrt{r^2+|p|^2}\). On the incidence set these are exactly the restricted tensors because great spheres are totally geodesic. Off incidence \(P\) need not project, but the expression remains smooth in \(u\) since \(w\ge r>0\). Only \(P\) and its products depend on \(u\); the other parameters are the two-jet at \(v\). On the compact parameter set \(1/2\le r\le3/2,\ |\nabla r|,\|\nabla^2 r\|\le1\), (3) and every \(u\)-derivative of any given finite order are uniformly Lipschitz in these jet parameters. The constant jet \((1,0,0)\) gives \(B_1=q\) everywhere. Thus
\[
 \sup_v\|(1-\Delta_u)^L(B_r-q)(\,\cdot\,,v)\|_\infty
 \le C_{k,L}\|r-1\|_{W^{2,\infty}}. \tag{4}
\]
In particular, high output regularity costs no third or higher derivative of the radial function.

For two smooth \(r,s\) in the stated ball integrate the derivative along \(r_t=s+t(r-s)\), which remains in the same radial norm ball and stays positive. Equations (2)--(4) give
\[
 \|\mathcal A_r-\mathcal A_s-qR(r-s)\|_{H^a}
 \le C_k\varepsilon_k\|r-s\|_2. \tag{5}
\]
The unweighted Funk lower bound on the even function \(r-s\) absorbs (5) when \(\varepsilon_k\) is sufficiently small. This proves (1) for smooth inputs. No convexity is needed in this area calculation.

## 3. Endpoint regularity and all ambient dimensions

A \(W^{2,\infty}\) radial function has a \(C^{1,1}\) representative. Smooth it by convolution with a nonnegative approximate identity on the rotation group. This preserves evenness and the three separate sup-norm bounds defining the displayed norm: isometries commute with pullback of covariant derivatives and preserve tensor norms, and averages are contractions in each sup norm. The smooth radii converge in \(C^1\), so their section area data converge uniformly by the explicit area density. Applied to two smooth approximants of the same radius, the upper bound (1) shows convergence in \(H^a\) as well and identifies the same limit. The lower bound passes to the limit. In \(d>k+1\), restrict first to every \((k+1)\)-plane. Smooth ambient approximants have at most the original norm on each great sphere by total geodesicity, and converge in \(C^1\) there, so restriction loses none of the stated smallness, including at nonsmooth Hessian points. The proved result on each such sphere gives equality everywhere. For constant data, the area formula makes their value close to the unit-ball value; homogeneity gives a unique ball radius close to 1 with that value. Starting in a smaller neighborhood ensures both radii lie within the injectivity neighborhood.

## 4. Priority and exact scope

Gardner, *Geometric Tomography* (1995 Problem 7.5; 2006 Problem 7.6), asks the \(d=3,k=2\) uniqueness question for origin-symmetric convex bodies. His [version-3 update, p.12](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=12) still states that its general versions are open, and distinguishes Howard--Nazarov--Ryabogin--Zvavitch for \(C^1\) bodies of revolution and [Yaskin 2010](https://www.math.ualberta.ca/~vladyaskin/papers/Perimeters.pdf) for origin-symmetric polytopes (all \(d,k\)). [Rusu's 2008 thesis, §1.2 Theorem 16](https://people.math.sc.edu/howard/Theses/rusu.pdf#page=21) proves rigidity for analytic one-parameter deformations of the ball, not pairwise uniqueness on a norm neighborhood. The [Alfonseca--Nazarov--Ryabogin--Yaskin survey, p.22 Problems 3--4](https://www.math.ualberta.ca/~vladyaskin/papers/SurveyANRY.pdf#page=22) explicitly flags the near-ball issue. Searches for weighted-Funk or inverse-function local solutions, and for this exact question in recent AI/benchmark repositories, did not locate an exact prior. No assertion is made for the Hausdorff or \(C^1\) neighborhood, for arbitrary bodies, or without central symmetry.