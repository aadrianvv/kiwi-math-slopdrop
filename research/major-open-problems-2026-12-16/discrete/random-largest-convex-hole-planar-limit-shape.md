# The third term and elliptical shape of the largest planar random convex holes

Companion to the [sharp all-dimensional hole-size theorem](random-largest-convex-hole-sharp-constant.md). Independent proof audit passed; literature priority remains provisional. This is about maximum **vertex count**, not maximum area. All asymptotics below are uniform over planar convex bodies \(K\). As usual normalize \(|K|=1\) and affinely put \(B(0,b)\subset K\subset B(0,B_0)\), with absolute positive \(b,B_0\). The area assertion below is in this normalization.

Let \(r=r_n>1\) solve \(r\log r=\log n\), and put \(w_n=r/\log r\), \(c_*=\log(2\pi^2 e^2)\). For \(n\) independent uniform points in \(K\) and \(H_n\) the largest vertex count of an empty convex polygon,
\[
           H_n=r+\tfrac12 c_* w_n+o(w_n)                         \tag{1}
\]
in probability and in \(L^1\). Equivalently, writing \(L=\log n\), \(\ell=\log\log n\),
\[
 H_n=\frac{L}{\ell}
    +\frac{L\log\ell}{\ell^2}
    +\big(1+\tfrac12\log(2\pi^2)\big)\frac{L}{\ell^2}
    +o(L/\ell^2).
\]
There is also a simultaneous geometric conclusion. For any deterministic \(t_n\ge0\) with \(t_n=o(w_n)\), every hole \(P\) of at least \(H_n-t_n\) vertices has \(n|P|/r\to1\), and after mapping its John ellipse to the unit disk, its Hausdorff distance to that disk tends to zero. Here the maximum of either error over all these holes tends to zero in probability. No limit of the position, orientation or eccentricity of the **unnormalized** polygon is asserted.

## 1. Convex-position probability and its one special optimizer

For a compact convex planar \(M\) with interior, write \(p_k(M)\) for the probability of convex position of \(k\) independent uniform points in \(M\), and \(A^*(M)=\max_{C\subset M}\operatorname{AP}(C)\), the largest affine perimeter of a compact convex subset. By [Bárány, *Sylvester's Question*, Ann. Probab. 27 (1999), Theorem 1 and §4](https://projecteuclid.org/journals/annals-of-probability/volume-27/issue-4/Sylvesters-Question--The-Probability-That-n-Points-are-in/10.1214/aop/1022874826.pdf#page=1),
\[
 \log p_k(M)=-2k\log k+c(M)k+o_M(k),\qquad
 c(M)=\log\frac{e^2 A^*(M)^3}{4|M|}.                            \tag{2}
\]
By Blaschke's [affine isoperimetric inequality, equality only for ellipses](https://people.math.sc.edu/howard/Reprints/affine.pdf#page=8), \(c(M)\le c_*\). Indeed \(A^*(M)^3\le8\pi^2|M|\), with equality only if a maximizing subset is an ellipse of full area, hence is \(M\) itself. The disk \(D\) attains equality (a radius-\(s\) disk has affine perimeter \(2\pi s^{2/3}\)). Formula (2) for the disk therefore has constant \(c_*\). See also [Bárány’s 2001 note, equation (1)](https://www.renyi.hu/~barany/cikkek/83.pdf) for the unit-area normalization. We do not assume any finite-\(k\) extremality of the disk.

On a uniformly bounded family of bodies containing a fixed positive-radius disk centered at the origin, \(c(M)\) is continuous in Hausdorff distance: if \(d_H(M,N)\le \eta\) and both contain \(sD\), then each is contained in the \((1+\eta/s)\) dilation of the other. Use monotonicity of \(A^*\), its scaling exponent \(2/3\), and analogous bounds on area. On the compact family of John-normalized shapes \(D\subset M\subset 2D\) whose John ellipse is \(D\), \(c(M)\) is thus uniformly bounded away from \(c_*\) on \(d_H(M,D)\ge\epsilon>0\). This family is closed: a larger-area inscribed ellipse in a limit body would, after a dilation by \(1-\delta\) about the origin for small \(\delta>0\), still have larger area and be contained in all sufficiently close approximants (their supports are at least \(1\) in all unit directions).

## 2. A small-volume envelope net with near-unit area ratio

Fix \(0<\eta<\eta_0\) sufficiently small independently of \(n\). For each \(a=2^{-j}\), \(j\ge0\), all convex \(P\subset K\) of area \(a/2<|P|\le a\) admit deterministic envelopes \(E\) satisfying
\[
 P\subset E,\quad |E|\le (1+C\eta)|P|,\qquad
 \#\{E\}\le C_\eta a^{-2}(1+j)^2.                               \tag{3}
\]
Every such \(E\) is an affine image of one of finitely many fixed bodies \(M\) depending only on \(\eta\). In fact \(M\) is within Hausdorff distance \(C\eta\) of the John-normalized shape of the represented \(P\) in the chosen coordinates.

For the proof, write the John ellipse of \(P\) as \(z+Q D_\lambda D\), with rotation \(Q\), ordered half axes \(\lambda_1\ge\lambda_2\), and \(D_\lambda=\operatorname{diag}(\lambda_1,\lambda_2)\). By John's theorem the shape \(P_0=D_\lambda^{-1}Q^{-1}(P-z)\) lies between \(D\) and \(2D\). The larger axis is bounded and \(\lambda_1\lambda_2\asymp a\); each axis is at least a constant times \(a\). Snap each axis upwards to a scale in a factor-\((1+\eta)\) progression, calling the results \(L_1\ge L_2\); there are \(O_\eta((1+j)^2)\) possible pairs. For a pair fix a rotation mesh of spacing at most \(\eta L_2/L_1\). For each of its \(O_\eta(L_1/L_2)\) rotations \(Q'\), use the center lattice with spacings \(\eta L_1,\eta L_2\) in that frame, restricted to a fixed bounded disk enlarged by a fixed margin. There are \(O_\eta((L_1L_2)^{-1})\) choices. The product is \(O_\eta(L_2^{-2})=O_\eta(a^{-2})\).

For nearest chosen rotation and center \(z'\), the represented body \(P'=D_L^{-1}{Q'}^{-1}(P-z')\) is \(S P_0+t\), with \(\|S-I\|+|t|\le C\eta\); see the off-diagonal entries of \(D_L^{-1}({Q'}^{-1}Q)D_\lambda\), bounded by \(|\sin(\angle(Q,Q'))| L_1/L_2\). Thus \(d_H(P',P_0)\le C\eta\) and \(P'\) contains \((1-C\eta)D\). Take a finite Hausdorff \(\eta\)-net \(N\) for the compact collection \(D\subset N\subset2D\), with net members in that collection, and use normalized shapes \(M=N+C_1\eta D\) for a fixed sufficiently large \(C_1\). A nearest \(N\) for \(P_0\) satisfies \(P'\subset M\subset P'+C_2\eta D\subset (1+C_3\eta)P'\). Apply \(z'+Q'D_L\) to \(M\). This proves (3) and the shape assertion. We may discard all envelopes whose areas are not in \((a/2,2a]\). All packings, center bounds and normalized shape nets are independent of the sample.

## 3. Sharp upper bound and the volume saddle point

For fixed \(k\asymp r\), put \(L_\eta=\max_M c(M)\) over the finite allowed normalized shapes in a given application, and \(v=|E|\). A tuple whose hull is contained in \(E\) and has area at least \(v/(1+C\eta)\) contributes to the union bound by no more than
\[
 \binom nk v^k p_k(M)e^{-(n-k)v/(1+C\eta)}
     \le n^k v^k p_k(M)e^{-\gamma n v}/k!,\qquad
 \gamma=\frac{1-k/n}{1+C\eta}.                                 \tag{4}
\]
The position integral has been enlarged from \(E\cap K\) to \(E\), not conditioned to be uniform on \(E\). On the original eligible tuples the hull is actually in \(K\), so the probability to avoid it is bounded by the displayed factor. This is the only use of sample avoidance here. By (2), uniformly over this fixed finite shape set,
\(p_k(M)\le\exp(-2k\log k+(L_\eta+o_\eta(1))k)\).

At a scale \(a\), (3) and \(a/2<v\le2a\) bound the contribution by \(C_\eta n^2 (1+j)^2 p_{\max}/k!\) times the supremum of
\[
                      f_\gamma(x)=x^{k-2}e^{-\gamma x}
\]
in the admissible range \(na/2<x\le2na\). The scales with \(2na\ge1\) have summed weights \(O((1+\log n)^3)\). The remaining scales sum to \(O((1+\log n)^2)\) by their geometric factor \((2na)^{k-2}\), for \(k\ge3\). The global maximum of \(f_\gamma\) is at \(x=(k-2)/\gamma\), where it is \(((k-2)/(e\gamma))^{k-2}\). Dividing by \(k!\) and using Stirling incurs at most \(\exp((O(\eta)+o(1))k)\) for \(k\asymp r\); the subunit-scale sum is smaller still. Thus the log probability of an eligible \(k\)-hole is at most
\[
 2\log n-2k\log k+(L_\eta+O(\eta)+o_\eta(1))k+O(\log\log n).     \tag{5}
\]
In this expression and below, a fixed \(\eta\) is chosen first, then \(n\to\infty\).

If we impose \(|n|P|/k-1|\ge\epsilon\) for fixed \(0<\epsilon<1/2\), take \(\eta\) small enough compared with \(\epsilon\). Since \(|P|\le v\le(1+C\eta)|P|\), the eligible \(x=n v\) satisfy \(|x/k-1|\ge\epsilon/2\), and hence \(|\gamma x/(k-2)-1|\ge\epsilon/4\) for large \(n\). For \(y=\gamma x/(k-2)\),
\[
       f_\gamma(x)/\max f_\gamma
             =\exp(-(k-2)(y-1-\log y)).
\]
The restricted supremum loses \(\exp(-\kappa_\epsilon k)\) for some \(\kappa_\epsilon>0\) independent of sufficiently small \(\eta\). The previous subunit-scale sum is negligible even against this discounted upper bound, since \(\max f_\gamma=\exp(k\log k+O(k))\). In (5) we can therefore subtract \(\kappa_\epsilon k\). If instead we impose \(d_H(P_0,D)\ge\epsilon\), the shape assertion in (3) and §1 allow discarding all normalized envelope shapes with \(c(M)>c_*-\kappa'_\epsilon\), for sufficiently small \(\eta\) and some \(\kappa'_\epsilon>0\). Thus (5) again loses a positive multiple of \(k\).

## 4. Lower bound: thin ellipses and a subexponential separation cost

Fix a small absolute major half-axis \(L_0>0\). Test ellipses of area \(k/n\), minor half-axis \(h=k/(\pi L_0 n)\), minor direction \(u\) in a fixed small arc, and centers at \(b'u\) with \(b'\) in a fixed small interval. Choose both constants so all ellipses lie inside the inner disk of \(K\). Within each orientation separate offsets by \(3h\), making their ellipses disjoint. An orientation grid of spacing \(\delta\to0\) gives \(N\ge c/(\delta h)\) tests. For different orientations differing by angle \(\theta\ge\delta\), intersect their two supporting strips of width \(2h\); the overlap intensity is at most \(4nh^2/\sin\theta\le C k h/\delta\).

First work under a Poisson process of intensity \(n\) on \(K\). A test succeeds if it contains exactly \(k\) points and they are in convex position. Its success probability is \(\pi_k=e^{-k}k^kp_k(D)/k!\), using affine invariance. With \(\mu\) the shared intensity of any pair, condition on the number \(s\) of common points. The \(k-s\) exclusive points on either side must be in convex position. Their integrals over their exclusive regions can be enlarged to the whole corresponding ellipse, canceling the factors of \((k-\mu)^{k-s}\) in the count probabilities. The shared positions are unrestricted in this upper bound. Consequently
\[
 \frac{\Pr(\text{both succeed})}{\pi_k^2}
   \le e^\mu\sum_{s=0}^k\frac{\mu^s}{s!}
       \left[\frac{(k)_s}{k^s}\frac{p_{k-s}(D)}{p_k(D)}\right]^2.  \tag{6}
\]
Set \(p_0=p_1=1\), \(0\log0=0\) and
\[
 e_k=\max_{0\le i\le k}|\log p_i(D)+2i\log i-c_*i|=o(k).
\]
For \(s\ge1\), the ratio of position probabilities in (6) is at most \(e^{2e_k}(C_4k)^{2s}\), since \(k\log k-(k-s)\log(k-s)\le s(\log k+1)\). Take \(\delta=h e^{4e_k}k^8\), which tends to zero for \(k\asymp r\). Then \(e^{4e_k}\mu k^4=O(k^{-3})\). Summing the terms \(s\ge1\) gives an \(O(k^{-3})\) error uniformly over all pairs. Moreover \(N\ge n^2 e^{-o(k)}\). Thus
\[
                 \log(N\pi_k)\ge 2\log n-2k\log k+c_*k-o(k).
\]
To return to fixed sample size, the count law on the union of any one or two tests, of area \(u/n\le2k/n\), differs multiplicatively from the Poisson law by \((n)_q n^{-q}(1-u/n)^{n-q}e^u=1+O(k^2/n)\) on total counts \(q\le2k\). The conditional positions are unchanged. Since only those counts enter success events, their first and second moments change by the same relative orders. The probability of no successful test is at most \(O((N\pi_k)^{-1}+k^{-3}+k^2/n)\). Every success is an actual empty polygon because all further points avoid the entire test ellipse, which contains its hull.

## 5. Conclusion and scope

At \(k=r+(\tfrac12 c_*\pm b)w_n+O(1)\), for a fixed \(b>0\), the quantity \(2\log n-2k\log k+c_*k\) is \(\mp 2br+o(r)\). Choose \(\eta\) sufficiently small in the upper estimate (5) and use the lower estimate of §4. If there is a larger hole, there is a \(k\)-hole by deleting extreme vertices (in general position); only this unrestricted size estimate invokes deletion. This proves (1) in probability. For \(L^1\), the companion all-dimensional theorem's §5 proof bounds the expected excess and shortfall **outside** its deterministic \(O(w_n)\) window by \(O(r e^{-c r})\), from its summable upper-tail estimates and exponentially small lower-tail event. Inside that window the normalized difference in (1) is bounded and tends to zero in probability. This proves the \(L^1\) assertion. Finally \(r\log r=\log n\) gives the displayed elementary expansion.

For either fixed \(\epsilon\) geometric failure of §3, choose \(b>0\) smaller than a fixed fraction of its loss in (5), and then choose \(\eta\) smaller if needed. With high probability every hole being considered has \(k\ge r+(\tfrac12c_*-b)w_n\) and \(k\le2r\). Apply the strengthened (5) to each integer \(k\) in that interval, not to a deletion: its exponent is at most \(-c_\epsilon r\) throughout since \(-2k\log k\) plus the linear term is decreasing there. The \(O(r)\) sum still tends to zero. This yields both simultaneous claims; \(k/r\to1\) then turns volume \(n|P|/k\) into volume \(n|P|/r\).

Bárány's limit shape is for a **fixed sampling window conditioned on convex position**; its affine-perimeter optimizer enters the proof, but is not the random empty-hole selection theorem here. [Balogh–González-Aguilar–Salazar (2013)](https://arxiv.org/abs/1206.0805) proved the order of magnitude of the largest hole by vertex count. The [later paper of Arizmendi and Salazar](https://arxiv.org/abs/1506.04307) concerns holes optimized by area. [Morin's 2026 general-polygon result](https://arxiv.org/abs/2410.11706) refines the fixed-window probability (2) for polygonal windows; it does not study the largest empty polygon. Focused searches found no extremal-hole third term or simultaneous normalized shape theorem. This does not claim a higher-dimensional third coefficient, a limiting distribution in a narrower planar window, or finite-\(k\) disk extremality.
