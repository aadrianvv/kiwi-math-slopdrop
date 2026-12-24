# A ball with one cap removed has infinite exact isometric-volume Helly number

**Theorem.** Let \(d\ge2\) and \(0<h<1\). Put \(K_h^d=B^d\cap\{x_1\le h\}\). For every positive integer \(N\) there is a finite family of compact convex bodies in \(\mathbb R^d\) such that every intersection of at most \(N\) members contains a volume-one scaled isometric copy of \(K_h^d\), but the intersection of all members does not. In particular the answer to Messina–Soberón's [Problem 3.0.4](https://arxiv.org/pdf/2010.04135#page=6) is negative in all dimensions \(d\ge2\), including the planar circular segment. We make no claim for arbitrary nonballs or for affine copies.

Here \(h>0\) is the cap-smaller-than-a-hemisphere range where the question has a new obstruction: the smallest enclosing ball is the unit ball and every hemisphere has positive spherical contact with \(K_h^d\). Thus their Theorem 1.0.1 does not apply. Example 3.0.3 of the same paper gives finite-sized lower bounds in this setting, not an unbounded Helly obstruction for fixed \(h\); Naszódi [Question 5.1](https://link.springer.com/content/pdf/10.1007/s10476-025-00127-z.pdf#page=6) reprises the broader question. The earlier companion [*Infinite exact Helly number for cap-cut balls in sufficiently high dimension*](exact-helly-cap-cut-balls-orbit.md), with a circle orbit in a frequency space, gives a more general latitude-hull mechanism but is not needed for this all-dimensional single-cap proof.

For completeness, caps of hemisphere size or larger (−1 < h ≤ 0) are covered by Messina–Soberón's own Theorem 1.0.1. At h=0 the unit ball is minimal and the removed hemisphere meets the remaining shape's spherical contact set only on its null equator. For h<0 the minimal ball is centered at h times the cap axis and has radius √(1−h²): it contains the whole truncated region and its radius is forced by the planar cut's diameter. Contact with that ball lies on the cut rim, which is spherical-measure zero. Thus the positive h range proved below is the part not supplied by that criterion.

## 1. A placement curve with three moving support maxima

Work first in the plane, with cap directions \(a(t)=(\cos t,\sin t)\); write \(b(t)=a'(t)\), \(K_t=B^2\cap\{x:a(t)\cdot x\le h\}\), \(\rho=\arccos h\in(0,\pi/2)\), and \(\sigma=\sqrt{1-h^2}\). The support of \(K_t\) in a unit direction whose angle from \(a(t)\) is \(s\) is
\[
 \psi(s)=
 \begin{cases}
   h\cos s+\sigma|\sin s|,& |s|\le\rho\pmod {2\pi},\\
   1,& \text{otherwise}.
 \end{cases}
 \tag{1}
\]
In fact the unit-ball maximizer is allowed when the direction is outside the cut cap; inside the cap the maximizing point lies on the flat cut, and maximizing along that line segment gives (1).

Choose \(\kappa>0\), \(0<\zeta<h\), and a smooth curve of centers
\[
    c(t)=\kappa t e_2+\frac{\zeta t^2}{2}e_1 .
\]
We construct, at each sufficiently small parameter \(\theta\), three unit directions \(u_0(\theta),u_-(\theta),u_+(\theta)\) that positively span the plane, and show that for each of them the support of \(c(t)+K_t\), as a function of \(t\), has a uniform strict maximum at \(t=\theta\).

Take \(u_0(\theta)\) perpendicular to \(c'(\theta)\), on the continuous branch with \(u_0(0)=-e_1\). This direction stays outside the shaved cap for all \(t,\theta\) near zero, so its support derivative in \(t\) at \(\theta\) is zero. Its second derivative near zero is \(\zeta e_1\cdot u_0(\theta)\), uniformly strictly negative.

For the other two directions, put
\[
 A_\theta=c'(\theta)\cdot a(\theta),\qquad
 B_\theta=c'(\theta)\cdot b(\theta),\qquad
 \delta_\pm(\theta)=\arctan\frac{\pm\sigma-A_\theta}{B_\theta+h}.
\]
Use the branch of arctan in \((-\pi/2,\pi/2)\) and define \(u_\pm(\theta)\) to have angle \(\theta+\delta_\pm(\theta)\). At zero, \(A_0=0\), \(B_0=\kappa\), and
\[
 0<\delta_+(0)=-\delta_-(0)=\arctan\frac{\sigma}{h+\kappa}<\rho .
\]
For small \(t,\theta\), the corresponding angle \(\theta+\delta_\pm(\theta)-t\) remains on the same strict shaved branch of (1). Let
\[
 H_i(t;\theta)=u_i(\theta)\cdot c(t)+h_{K_t}(u_i(\theta)),\qquad i=0,-,+,
\]
where \(h_{K_t}\) is the support function. Differentiating (1) with the normal fixed gives
\[
 \partial_t H_\pm(\theta;\theta)=
   (A_\theta\mp\sigma)\cos\delta_\pm(\theta)
        +(B_\theta+h)\sin\delta_\pm(\theta)=0 .
\]
On either shaved branch, the second derivative of the body's own support with respect to \(t\) is minus that support (it is a sinusoid on this branch). Thus
\[
 \partial_t^2 H_\pm(0;0)=
 \zeta\cos\delta_\pm(0)-h\cos\delta_\pm(0)-\sigma|\sin\delta_\pm(0)|<0.
\]
At \(\theta=0\), the two shaved normals lie on the two sides of \(e_1\), while \(u_0=-e_1\). Their triangle contains 0 in its interior. By continuity there exist \(\eta\in(0,\pi/4)\), \(\gamma>0\) such that the three directions still positively span throughout \(|\theta|\le\eta\), all the stated branch conditions hold on \(|t|,|\theta|\le\eta\), and all their second derivatives are at most \(-\gamma\) there. Therefore
\[
   H_i(t;\theta)\le H_i(\theta;\theta)-\frac{\gamma}{2}(t-\theta)^2
        \qquad (|t|,|\theta|\le\eta,\ i=0,-,+).
 \tag{2}
\]
This follows by integrating the second derivative with the first derivative zero at \(\theta\). The opposite unshaved normal is essential because the two shaved directions alone do not positively span.

## 2. Every few tests pass, but all orientations fail some test

We first choose a static compact container \(P_0=(1+\tau)K_0\), with \(\tau>0\) small enough that every unscaled translated \(K_t\) contained in \(P_0\) has orientation \(|t|<\eta\) modulo \(2\pi\). To justify the existence of \(\tau\), suppose instead there are \(\tau_n\downarrow0\) and excluded orientations with fits. Centers are bounded (the shape contains zero), so a subsequence gives a fit into \(K_0\) itself at an excluded orientation. Same positive volume and containment of convex bodies force equality. The smallest enclosing ball of each \(K_t\) is the unit ball centered at zero (it contains untouched antipodal points, so both radius and center are forced); equality of a translated \(K_t\) with \(K_0\) therefore forces translation zero. By (1) its unique minimal support direction is \(a(t)\), and equality then forces \(t=0\) modulo \(2\pi\), a contradiction. This reasoning also covers reflected copies since any orthogonal image is parameterized by its cap direction. Fix this \(\tau\), and choose \(0<r<\eta\) small so all witness poses \(c(t)+K_t\) for \(|t|\le r\) lie in \(P_0\). Indeed they converge to \(K_0\) in Hausdorff distance as \(t\to0\), and \(K_0+\tau h B^2\subset(1+\tau)K_0\).

Given \(N\), choose a trimming amount \(\varepsilon>0\) with \(N\sqrt{2\varepsilon/\gamma}<r\). At every \(|\theta|\le\eta\) define one convex test body
\[
 P_\theta=\bigcap_{i=0,-,+}
         \{x:u_i(\theta)\cdot x\le H_i(\theta;\theta)-\varepsilon\}.
 \tag{3}
\]
Each is bounded by positive spanning. From (2), the witness \(c(t)+K_t\), \(|t|\le r\), fits \(P_\theta\) whenever \(|t-\theta|\ge\sqrt{2\varepsilon/\gamma}\). For each \(\theta\) there is even a strictly fitting endpoint of \([-r,r]\) (one endpoint is at distance at least \(r\)), so \(P_\theta\) is a compact convex body with nonempty interior.

For fixed \(\theta\), no translated unscaled \(K_\theta\) fits \(P_\theta\). Take positive weights of sum one with weighted sum of the three normals zero. Summing the three necessary support inequalities cancels any translation and gives
\[
 \sum_i \lambda_i h_{K_\theta}(u_i(\theta))
 \le \sum_i \lambda_i\bigl(H_i(\theta;\theta)-\varepsilon\bigr)
 = \sum_i \lambda_i h_{K_\theta}(u_i(\theta))-\varepsilon ,
\]
impossible. The same summed inequality excludes an open neighborhood of orientation \(\theta\), by continuity of the shape's support in its orientation, without any restriction on centers. The resulting neighborhoods cover \([-\eta,\eta]\). Choose finitely many tests realizing a subcover and adjoin \(P_0\) as a separate family member. Their whole intersection allows no orientation. On the other hand, any at most \(N\) selected tests together exclude from the witness interval at most \(N\) intervals of total length at most \(2N\sqrt{2\varepsilon/\gamma}<2r\). A witness outside them meets all selected tests, and it also meets \(P_0\) if that member is selected. This proves the planar construction at unit scale.

## 3. All dimensions and volume normalization

In dimension \(d>2\), lift the planar family by inverse images under orthogonal projection onto the first coordinate plane \(V\). A cap-cut ball with its cap direction inside \(V\) projects exactly to the planar cap-cut disk with that direction (equivalently their supports coincide on \(V\)). Thus every small-subfamily planar witness still fits after lifting. Conversely take an arbitrary unit cap axis \(a\) in \(\mathbb R^d\) and its projection \(a_V\) into \(V\). For \(a_V\ne0\), put \(a'=a_V/\|a_V\|\); otherwise take any unit \(a'\in V\). The support in a unit direction \(u\in V\) is \(\varphi(a\cdot u)\) with \(\varphi\) as a function of the cosine in (1). It is nonincreasing for nonnegative arguments and equals one on all negative arguments. Consequently
\[
       \varphi(a'\cdot u)\le\varphi(a\cdot u)\qquad(u\in V,\ \|u\|=1).
\]
When \(a_V\ne0\), normalization only increases a nonnegative dot product; negative dots leave both support values at one. When \(a_V=0\) the right side is one. Thus the projection of any translated unscaled \(d\)-dimensional copy contains a translated unscaled planar cap-cut disk with axis \(a'\) and the projected center. A fit in the full lifted family contradicts the planar obstruction.

The lifted sets can be made compact by intersecting all of them with a common large ball containing the entire bounded curve of unit-scale witnesses with axes and centers in \(V\). Finally give the witness shape volume one by a common positive homothety of all family members. Volume fixes scale for isometric copies of a fixed shape, so any forbidden volume-one fit in the full rescaled family would pull back to the excluded unit-scale fit. This completes the proof.
