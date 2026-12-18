# Weighted path inequalities do not determine Euclidean Sobolev traces on arbitrary domains

Research draft, 18 December 2026.

**Theorem.** For every \(n\ge3\) and \(2<p<n\), there exist a bounded connected \(\Omega\subset\mathbb R^n\), bounded boundary data \(\varphi:\partial\Omega\to\mathbb R\), and a nonnegative \(\rho\in C(\Omega)\cap L^p(\Omega)\) such that
\[
      |\varphi(x)-\varphi(y)|\le\int_\gamma \rho\,ds
\]
for **all** boundary pairs and every locally rectifiable arc \(\gamma\) between them with interior in \(\Omega\). Nevertheless \(\varphi\) is not the quasi-everywhere Euclidean approximate trace of any \(u\in L^{1,p}(\Omega)\). In particular it is not the quasi-everywhere mean-limit trace
\(\lim_{r\downarrow0}\dashint_{B(x,r)\cap\Omega}|u-\varphi(x)|=0\), nor a trace assigned by full Euclidean limits. The obstruction is on a positive-capacity flat \((n-2)\)-dimensional patch, not on a polar endpoint. Here \(L^{1,p}\) is the locally anchored derivative space used in Maz'ya's §2. Capacity can be taken to be the usual local ambient Sobolev capacity; the same obstruction holds for the relative closure capacity with admissibility on an interior neighborhood of the boundary set and the anchored \(L^{1,p}(\Omega)\) norm.

The path inequality is the exact right-hand condition of [Maz'ya's 2018 Problem 3, §3.3](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=6). The source does **not** specify which trace on an arbitrary domain it intends. This disproves the sufficiency implication for the Euclidean approximate/mean-limit interpretation, not every intrinsic trace convention. For comparison, [Shvartsman 2010, *On the boundary values of Sobolev \(W_p^1\)-functions*, §1 and Theorems 1.5–1.6](https://arxiv.org/abs/1003.1697) uses a different, intrinsic subhyperbolic completion for \(p>n\). Below we also give the exact corrected assertion for the weighted-length completion determined by the specified density. The [table of contents of reference 83](https://users.mai.liu.se/vlama82/books/pobor.html) describes its Chapter 6 in terms of domains bounded by Lipschitz surfaces, not arbitrary domains. [Maz'ya–Poborchi (1999), §1](https://www.mathnet.ru/php/getFT.phtml?jrnid=aa&paperid=1043&what=fullt) uses a quotient-norm trace description in restricted geometries. [Gol'dshtein–Ukhlov](https://www.impan.pl/shop/en/publication/transaction/download/product/91890) study a different conformal-capacitary boundary completion in the plane. Neither supplies the arbitrary-domain Euclidean approximate convention. Targeted searches for the literal curve condition and counterexamples did not locate this construction; no priority claim is made.

## 1. The domain and all-arc inequality

In base coordinates \((x_1,x_2)\) let \(W=(-1,0)\times(-2,2)\), and put \(r_k=2^{-k}\). In the right half-plane take rooms
\[
 Q_k=(0.9r_k,1.1r_k)\times(-0.1r_k,0.1r_k)
\]
and narrow corridors \((r_{k+1},r_k)\times(-w_k,w_k)\) between them, where \(w_k=0.01r_k^\beta\) and \(\beta>p-1\). Each corridor overlaps both adjacent rooms. Join \(W\) to \(Q_0\) well outside a fixed neighborhood of the origin, e.g. by the rectangles \((-1/2,6/5)\times(0.9,1.1)\) and \((0.9,1.1)\times(-0.1,1.05)\). Let \(D\) be this union, \(T=(0,1)^{n-2}\), \(\Omega=D\times T\), and \(E=\{(0,0)\}\times[0,1]^{n-2}\subset\partial\Omega\). Near the base origin the two arms are on opposite sides of \(x_1=0\), with no connecting points.

Take a smooth base cutoff \(\chi\) supported in \(B(0,1/4)\) and equal to one near zero. On \(\Omega\), let \(u_0=\chi(x_1,x_2)\) for \(x_1>0\) and zero otherwise. This is smooth in \(\Omega\) with bounded gradient: no point of \(x_1=0\) inside its support belongs to \(D\). It extends continuously to each boundary point off \(E\) (the right arm can accumulate on \(x_1=0\) locally only at the base origin). Define \(\varphi=u_0\) there using these limits, and \(\varphi=0\) on \(E\).

Let \(\psi\ge0\) be smooth, compactly supported in \((0.6,0.8)\), with integral one. Let \(\eta(x_2)\) be a nonnegative smooth cutoff supported in \((-1/4,1/4)\), equal to one for \(|x_2|\le1/8\). Define
\[
           \rho=|\nabla u_0|+
                  \eta(x_2)\sum_{k\ge3} r_k^{-1}\psi(x_1/r_k).
\]
The series is locally finite in \(\Omega\). The \(k\)th band meets the base domain, on this cutoff support, only in its narrow corridor: \(0.6r_k\) and \(0.8r_k\) lie strictly between the two adjacent rooms. Its \(p\)th energy is \(O(r_k^{1-p}w_k)=O(r_k^{\beta+1-p})\), so \(\rho\in C(\Omega)\cap L^p(\Omega)\).

If a locally rectifiable approaching arc tends to a point of \(E\), its base coordinates eventually stay on one arm (the sign of \(x_1\) cannot change near the origin). On the left arm \(u_0\) tends to the stated value zero. On the right arm the arc must cross every sufficiently late band. The contribution of each crossing is at least \(\int r_k^{-1}\psi(x_1/r_k)\,dx_1=1\) by projection onto \(x_1\), so its total \(\rho\)-length is infinite. For all other endpoints \(u_0\) has the prescribed limit. Integrating \(|\nabla u_0|\) along compact interior subarcs and passing to those limits proves the desired inequality wherever neither approach has infinite \(\rho\)-length. This proves it for every endpoint pair.

## 2. Failure of approximate trace on a positive-capacity patch

Suppose \(u\in L^{1,p}(\Omega)\) had Euclidean approximate trace \(\varphi\) outside a capacity-zero set. For any sufficiently late \(k\), the top face of \(Q_k\) times \(T\) is a smooth local boundary portion on which \(\varphi=1\), and the ordinary Sobolev trace there is therefore one surface-almost everywhere. Indeed local capacity-null sets on such a patch are surface-null, and the ordinary Sobolev trace agrees surface-almost everywhere with the Euclidean approximate limit on a flat Lipschitz patch. Restrictions of the anchored derivative space to any fixed Lipschitz subrectangle in \(\Omega\) belong to ordinary \(W^{1,p}\) there, by Poincaré with an interior normalization. Equivalently exhaust the subrectangle by smaller concentric rectangles, apply relative Poincaré uniformly with one fixed interior box, and take limits; the interior box norm is controlled from the original anchor by a finite chain of interior balls. In particular these facts apply to \(Q_k\times T\) for each \(k\).

By Fubini and the Sobolev trace on a product rectangle, for almost every tangent parameter \(z\in T\) the section \(u_z\) lies in \(W^{1,p}(Q_k)\) with trace one on the top side. This slicing assertion follows also by smooth approximation in \(W^{1,p}(Q_k\times T)\) and applying the fixed bounded trace map in each two-dimensional slice. Since \(p>2\), two-dimensional Morrey after scaling gives
\[
  \sup_{Q_k}|u_z-1|
      \le C_p r_k^{1-2/p}
            \left(\int_{Q_k}|\nabla_{\rm base}u(x,z)|^p\,dx\right)^{1/p}.
\]
For example, subtract the boundary value at a top edge point from the continuous representative on the closed room. The set \(Z_k\) of bad slices where the displayed upper bound exceeds \(1/2\) satisfies
\[
             |Z_k|\le C_p r_k^{p-2}\|\nabla u\|_{L^p(\Omega)}^p.
\]
In particular \(\sum_k|Z_k|<\infty\). For tangent centers \(z_0\in(1/4,3/4)^{n-2}\), the average fraction of \(Z_k\) in the tangent ball of radius \(r_k\) has integral at most \(|Z_k|\), by Fubini and the ball-volume normalization. Summability implies this fraction tends to zero for almost every \(z_0\). For each such center, the Euclidean ball of radius \(3r_k\) about \((0,0,z_0)\) therefore contains a set of volume at least \(c_n r_k^n\) where \(u\ge1/2\): take \(Q_k\) times the good tangent portion of that ball. The same is true relative to \(\Omega\)'s local volume as the latter is at most the Euclidean ball volume. Thus the Euclidean approximate limit at \((0,0,z_0)\) cannot be the prescribed zero. The room centers are even at a fixed positive fraction of \(r_k\) from their side walls, so the issue is not limited to a vanishingly thin wall strip within the rooms.

The failure set has positive \((n-2)\)-dimensional measure on \(E\). It cannot be discarded as ambient \(C_{1,p}\)-polar, since \(n-2>n-p\). For a direct relative-capacity check, use a fixed small rectangle inside the wide arm against its flat boundary \(x_1=0\), and a fixed tangent inner cube. Two-dimensional Morrey on each closed base slice gives
\[
 \int_{T'} |u(0,0,z)|^p\,dz
 \le C\|u\|_{W^{1,p}(\text{wide rectangle}\times T')}^p
 \le C'\|u\|_{L^{1,p}(\Omega)}^p .
\]
The second comparison is the same anchored Poincaré argument. An admissible function at a boundary set (at least one in an interior neighborhood of that set) is then at least one on the corresponding slice boundary points. Infimizing proves that a subset of \(E\) of positive tangent measure has positive relative capacity. The corresponding surface-null assertion at the room walls follows by the ordinary codimension-one trace bound there. This establishes the claimed contradiction under either capacity convention.

## 3. A precise intrinsic substitute

Here is the direct positive implication in the natural weighted-length boundary. Let \(\Omega\) be bounded, \(\rho\in C(\Omega)\cap L^p\) nonnegative, and let the curve inequality hold for all endpoints in a boundary subset \(F\). Fix any \(\delta>0\) and put \(g=\rho+\delta\). Give \(\Omega\) the length metric \(d_g\) of the path length \(\int g\,ds\). Its metric boundary points are **lifts** of Euclidean boundary points, possibly with several distinct lifts over one point, and possibly with no lift over some points. The Euclidean projection is well-defined because \(d_g\ge\delta|\cdot|\); a completion point projecting into \(\Omega\) is interior by the local upper bound on \(g\). The condition implies that there is \(u\in L^{1,p}(\Omega)\), locally Lipschitz, with \(|\nabla u|\le g\) and with continuous extension in \(d_g\) taking value \(\varphi(x)\) at **every** lift of every \(x\in F\).

To prove this, each lift has a finite-length \(d_g\) approach from the inside: take a geometrically fast Cauchy sequence and concatenate nearly shortest interior paths between successive points. Its Euclidean length is finite and only its endpoint lies outside \(\Omega\). For two lifts take near-endpoints in the interior and join by a nearly shortest path there, adjoining the tails of the approaches. This gives a path between their boundary endpoints of \(g\)-length at most the lifts' distance plus a quantity tending to zero. If the Euclidean endpoints are distinct, it can be simplified to an arc of no greater \(g\)-length: the image of the concatenated path is compact in the completion, and a shortest path in that image exists by arclength parametrization and Arzelà–Ascoli; its interior is still in \(\Omega\) (it has no repeated endpoints). Metric length on each compact interior subarc equals the integral of the positive continuous density, by local comparison with the density at each point. If Euclidean endpoints agree, their prescribed values agree automatically. It follows that the lifted data are 1-Lipschitz in \(d_g\). The McShane extension to the completion gives a finite function throughout, locally Lipschitz in Euclidean coordinates and with \(|\nabla u|\le g\) by the line-segment inequality on small interior balls. If there are no prescribed lifts, take a constant. On a bounded domain \(g\in L^p\), so this is in the anchored Sobolev space. Conversely any such \(d_g\)-Lipschitz function imposes the curve inequality with density \(g\), since finite-\(g\)-length approaches have those completion limits.

The counterexample above has a Euclidean boundary point with a lift from the wide arm but no finite-weight approach via the narrow room chain. Values approaching through that chain are still visible to the Euclidean mean-limit trace. The intrinsic substitute therefore does not imply the Euclidean statement, and does not decide what convention Maz'ya intended.
