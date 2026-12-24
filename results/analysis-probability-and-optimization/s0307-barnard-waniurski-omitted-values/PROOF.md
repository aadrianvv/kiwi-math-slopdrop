# The sharp omitted-length endpoint for convex images, and a counterexample to the tangent-arc conjecture

Independently checked by a second internal reader, 18 December 2026.

Let \(K\) be the class of normalized holomorphic maps \(f(0)=0,\ f'(0)=1\) on the unit disk \(\mathbb D\) with convex image. Let \(\ell_K(r)\) be the supremum of the Euclidean length omitted by \(f(\mathbb D)\) on \(|w|=r\). Then
\[
 \boxed{\displaystyle 2\pi r-\ell_K(r)\sim (24\pi)^{1/3}(1-r)^{1/3}
          \quad\text{as }r\uparrow1.} \tag{1}
\]
In particular, for all \(r\) sufficiently close to \(1\), none of the following domains can maximize the omitted length: a half-plane, a symmetric sector, or a convex domain bounded by one arc of \(|w|=r\) and the lines tangent to that circle at the endpoints of the arc. This refutes the omitted-length clause of [Barnard's Conjecture 7, p. 10](https://www.math.ttu.edu/~rbarnard/Papers/Open_Problems_Conjectures_Complex_Analysis.pdf#page=10), announced in 1985 and printed in 1990. Formula (1) is a sharp endpoint answer to [Pearce's Pondicherry (2006) question, p. 276](https://www.math.utu.fi/projects/pondicherry/pondy06_openprob.pdf#page=4), not a formula or a classification of extremizers at every fixed radius. We do not address the separate omitted-area clause.

## 1. Reformulation by convex domains

For a proper convex domain \(\Omega\ni0\), let \(\mathcal R(\Omega)\) denote its conformal radius at zero. If \(\Omega=f(\mathbb D)\) for a normalized \(f\) as above, composing \(f\) with the inverse of a Riemann map and applying Schwarz's lemma gives \(\mathcal R(\Omega)\ge1\). Thus the upper bounds below also cover the literal formulation that does not explicitly require univalence; the matching examples use normalized Riemann maps. The whole-plane image omits nothing. For any supporting line of \(\Omega\) at distance \(d\) from zero, comparison with the containing half-plane gives \(\mathcal R(\Omega)\le 2d\). Therefore every admissible \(\Omega\) contains the open disk of radius \(1/2\) at zero. Also, when \(\Omega\) is bounded the area formula for its normalized Riemann map gives
\[
 |\Omega|\ge \pi \mathcal R(\Omega)^2\ge\pi.
 \tag{2}
\]

Write \(\rho(\theta)\in[1/2,\infty]\) for the radial size of \(\Omega\), and \(t=|\{\theta:\rho(\theta)>r\}|\) for the included angular measure. The corresponding included length is \(rt\). Set \(v(\theta)=1-r/\rho(\theta)\). If \(h\) is the support function of the polar of \(\overline\Omega\), the bipolar identity gives \(h(e^{i\theta})=1/\rho(\theta)\), including value zero in an unbounded radial direction. This compact polar is contained in the disk of radius two, so \(v\) is uniformly Lipschitz with constant at most two, and \(-1\le v\le1\) for \(r\in(1/2,1)\). Convex support functions satisfy \(h+h''\ge0\) in angle: a support point at \(\theta\), tested at \(\theta\pm u\), gives \(h(\theta+u)+h(\theta-u)\ge2\cos(u)h(\theta)\), implying that inequality in distributions. Therefore
\[
 v''+v\le1. \tag{3}
\]

## 2. A sharp signed-area upper bound for the radial surplus

We consider \(r\uparrow1\) and \(t\downarrow0\); any family with \(t\) bounded from zero already gives the required lower bound on included length. Every positive component of \(v\) has length at most \(t\) and a zero endpoint, so the maximum \(H\) of \(v\) is at most \(2t\). In particular a domain with small \(t\) is bounded. Write \(v_+=\max(v,0)\), \(v_-=\max(-v,0)\). The polar-area formula and \(-1\le v\le1/2\) give, for small \(t\) and \(r\) near one,
\[
 0<\pi(1-r^2)\le|\Omega|-\pi r^2
 \le C Ht-c\int v_- . \tag{4}
\]
Indeed \((1-v)^{-2}-1\le Cv\) on \(0\le v\le1/2\) and is at most \(-c|v|\) on \(-1\le v\le0\); integrate and use (2).

If \(v''\le K\), its one-sided derivative at a point provides the usual quadratic upper support with curvature \(K\), by concavity after subtracting \(K\theta^2/2\) on the lifted real line. In a positive component \((a,b)\), put \(p=v'_+(a)\ge0,\ q=-v'_-(b)\ge0\). The bound before entry is \(v(a-s)\le -ps+Ks^2/2\), and the corresponding bound after exit is \(v(b+s)\le -qs+Ks^2/2\). A nonzero slope \(x=p\) or \(x=q\) thus forces an adjacent strictly negative interval of width \(2x/K\) and negative area at least
\[
 \int_0^{2x/K}(xs-Ks^2/2)\,ds=\frac{2x^3}{3K^2}. \tag{5}
\]
Use \(K=2\) first by (3). The slopes are at most two by Lipschitzness, so these intervals do not wrap around the circle onto themselves. In a component containing a maximum \(H\) we have \(H\le pt+t^2\) by the quadratic upper support at its entry. From (4)–(5), \(p^3\le C Ht\), which gives \(H\le Ct^2\) (if \(H\ge2t^2\), use \(p\ge H/(2t)\)). Equation (4) then gives \(\int v_-\le Ct^3\), and (5) implies all the slopes \(p,q\) are \(O(t)\). By the uniform Lipschitz bound a negative minimum of magnitude \(m\) forces negative area at least \(c m^2\), giving \(\|v_-\|_\infty=O(t^{3/2})\). We can now use
\[
 K=1+O(t^{3/2})
\]
in (3). In particular \(\int |v|=O(t^3)\) and \(\int v^2=o(t^3)\).

For a positive component of length \(\lambda=b-a\), integrate the quadratic upper supports from \(a\) on the left half and \(b\) on the right half, obtaining
\[
 \int_a^b v\le \frac{\lambda^2(p+q)}8+\frac{K\lambda^3}{24}. \tag{6}
\]
Group the nonzero endpoint slopes by the open component of \(\{v<0\}\) containing their forced negative intervals in (5). Each such negative gap has at most two associated endpoints, since each forced interval abuts the endpoint of its negative component. If both endpoints belong to the same positive component, that is the sole positive component and the negative gap has length \(2\pi-t\); its two forced intervals of width \(O(t)\) are disjoint. In this case charge the two intervals separately as one-endpoint groups. This also treats any single positive interval adjacent to two different negative gaps. Zero slopes have no cost and need no groups.

For any group let the distinct associated positive-component lengths be \(\lambda,\lambda'\), setting \(\lambda'=0\) when only one is associated, and let \(x\) be the maximum of the associated slopes. The group contributes at most \((\lambda^2+\lambda'^2)x/8\) to the slope terms of (6), and its allocated negative area is at least \(2x^3/(3K^2)\) by (5). Their difference is at most
\[
 \max_{x\ge0}\left(\frac{\lambda^2+\lambda'^2}{8}x-\frac{2x^3}{3K^2}\right)
 =\frac{K}{48}(\lambda^2+\lambda'^2)^{3/2}. \tag{7}
\]
In this sum over groups one has \(\lambda+\lambda'\le t\) for each group and \(\sum_{\rm groups}(\lambda+\lambda')\le2t\), since every positive component contributes at most two ends. Hence the sum of \((\lambda^2+\lambda'^2)^{3/2}\) is at most \(2t^3\). Also \(\sum_{\rm positive\ components}\lambda^3\le t^3\). Unallocated negative area only improves the bound. These sums apply also to countably many components by integrability, with the absolute sum of the positive bounds finite by these inequalities and the uniform slope bounds. Combining (6)–(7) gives
\[
 \int v\le \frac{K t^3}{12}.
\]
Expanding \(\frac{r^2}{2}\int(1-v)^{-2}\) and using \(\int v^2=o(t^3)\) in (2), we conclude
\[
 \pi(1-r^2)\le r^2\bigl(t^3/12+o(t^3)\bigr). \tag{8}
\]
In particular the asymptotic lower constant for the minimum included angular measure is \((24\pi)^{1/3}\).

## 3. A convex competitor attaining the constant

For a small positive parameter \(a\), take the interior of the intersection of all unit tangent half-planes at angles \(|\theta|\ge2a\) and the two half-planes with normals at \(\pm3a/2\) and distances \(\cos(a/2)\) from zero. Call this domain \(U_a\). Its radial profile is
\[
 \rho_a(u)=
 \begin{cases}
 \cos(a/2)/\cos(|u|-3a/2),& |u|\le2a,\\
 1,& |u|\ge2a.
 \end{cases} \tag{9}
\]
In fact for \(0\le u\le2a\) the nearer of the two special normals is \(3a/2\). It gives a bound no larger than the nearest unit tangent's bound \(1/\cos(2a-u)\), since \(\cos(2a-u-a/2)\ge\cos(a/2)\cos(2a-u)\) there. Outside that sector the unit circle satisfies the two special inequalities and is bounded there by its own tangent. Thus the included angular aperture at the unit circle is exactly \(2a\). The special lines dip inside that circle before crossing it again at angles \(\pm a\).

Here is an elementary conformal-radius estimate usable for (9). Suppose a bounded convex domain has log radial profile \(g_a\) supported in \([-2a,2a]\), with \(\|g_a\|_\infty=O(a^2)\) and Lipschitz constant \(O(a)\). Then its conformal radius \(\mathcal R_a\) satisfies
\[
 \log\mathcal R_a=\frac{1}{2\pi}\int g_a+O(a^4\log(1/a)). \tag{10}
\]
The upper bound follows from its area, \(\pi+\int g_a+O(a^5)\). For the lower bound, periodically mollify \(g_a\) at scale \(a^2\), with a smooth kernel of integral one and support in \([-a^2,a^2]\), and denote the result by \(\widetilde g_a\). The uniform error is \(O(a^3)\), and the same size, Lipschitz and support bounds (with support widened by \(a^2\)) hold. Subtract \(M a^3(1+\log(1/a))\chi(u/a)\) from \(\widetilde g_a\) to get \(b_a(u)\), where \(0\le\chi\le1\) is smooth, one for \(|u/a|\le5/2\) and zero for \(|u/a|\ge3\). For fixed \(M\) and sufficiently small \(a\), \(\|b_a\|_\infty=O(a^2)\) and its Lipschitz constant is \(O(a)\), with constants independent of \(M\) by taking \(a\) sufficiently small after fixing it. Its circular Hilbert transform satisfies
\(\|\mathcal H b_a\|_\infty\le C a^2(1+\log(1/a))\): subtract the value at the center in the cotangent-kernel integral, use the Lipschitz bound for angular differences at most \(a\), and the supremum bound for larger differences. Choose \(M\) large enough that
\[
 b_a(u)\le g_a\bigl(u+\mathcal H b_a(u)\bigr).
\]
For \(|u|\le5a/2\) this follows from the modulus estimates and the subtracted margin. For \(|u|>5a/2\) the mollified function is zero and the angular displacement is \(o(a)\), so the right side is zero and the left side nonpositive. Let \(H_a\) be analytic on \(\mathbb D\) with boundary values \(b_a+i\mathcal H b_a\) and real \(H_a(0)\). By the last inequality the boundary curve of \(F_a(z)=z\exp H_a(z)\) is in the closed convex domain. The harmonic maximum principle on its supporting half-planes puts the image of the disk in the open domain. Schwarz's lemma against its Riemann map gives \(\log\mathcal R_a\ge H_a(0)=\frac{1}{2\pi}\int b_a\), proving (10) as the subtracted margin has integral \(O(a^4\log(1/a))\).

Apply (10) to \(g_a=\log\rho_a\). Expansion of \(\log\cos\) in (9) gives
\[
 \int g_a =2\int_0^{2a}\left(\frac12(u-3a/2)^2-\frac{a^2}{8}\right)du+O(a^5)
          =\frac{2a^3}{3}+O(a^5).
\]
Thus \(\log\mathcal R(U_a)=a^3/(3\pi)+o(a^3)\). For any fixed \(\eta>0\), take \(a=(1+\eta)(3\pi\log(1/r))^{1/3}\). For \(r\) sufficiently close to one, \(r\mathcal R(U_a)\ge1\). Normalize \(U_a\) by dividing by its conformal radius, so its Riemann map belongs to \(K\). Measuring its included aperture at radius \(r\) is equivalent to measuring in \(U_a\) at radius \(r\mathcal R(U_a)\ge1\), for which the aperture is at most \(2a\). Let \(\eta\downarrow0\) and combine with (8); since the Euclidean included length is \(rt\), this proves (1).

## 4. Why the conjectured extremizers fail

Half-planes and nondegenerate sectors are unbounded, whereas by §2 a convex domain of included aperture tending to zero must be bounded. For the third conjectured type, up to rotation a bounded domain with an arc of \(|w|=r\) and its two endpoint tangents, and with small included aperture \(2a\), is \(rV_a\), where \(V_a\) is the interior of the convex hull of the unit disk and the real point \(\sec a\). Indeed the tangent lines meet at this point after scaling; the boundary takes the long circle arc and the two tangent segments to their intersection. Its log radial profile is \(-\log\cos(a-|u|)\) for \(|u|\le a\), zero outside, and \(\int\log\rho_{V_a}=a^3/3+O(a^5)\). Equation (10) gives \(\log\mathcal R(V_a)=a^3/(6\pi)+o(a^3)\). To be admissible, \(rV_a\) must have \(\mathcal R(rV_a)\ge1\), so along any sequence of such caps with \(r\uparrow1,\ a\downarrow0\) their included aperture is bounded below to leading order by \((48\pi)^{1/3}(1-r)^{1/3}\). This is strictly worse than (1), established by ordinary normalized univalent competitors. Conjectured domains whose apertures do not tend to zero are also beaten. This proves the asserted failure for all radii sufficiently close to one.

**Prior and scope.** [Waniurski, *On values omitted by convex univalent mappings* (1987)](https://doi.org/10.1080/17476938708814228), as recorded in the primary [Barnard–Campbell–Pearce survey, p. 10, Conjecture 1 and preceding discussion](https://kjpearce100.github.io/mathwebsite/papers/survey.pdf#page=10), already settled the half-plane and symmetric-sector ranges up to about \(r=0.673\); those ranges are not new. The survey credits the same proposed shape family independently to Waniurski, but the conjecture refuted here is precisely Barnard's published unrestricted omitted-length clause. The notched competitors do not contain the full disk of radius \(r\); this does not refute claims restricted to that narrower class. The distinct conjecture on integral means of the reciprocal derivative was proved by [Barnard–Pearce](https://kjpearce100.github.io/mathwebsite/papers/sharp.pdf#page=1), and the distinct circular-cut conformal-radius minimization by [Solynin](https://www.mathnet.ru/php/archive.phtml?jrnid=znsl&option_lang=eng&paperid=913&wshow=paper); neither computes the included length on the fixed circle in the convex-image problem. Targeted scans did not locate the endpoint constant or prior counterexample to Barnard's exact shape claim.
