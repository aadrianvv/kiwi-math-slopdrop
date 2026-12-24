# The planar cross-covariogram determines pairs of \(C^2_+\) bodies

Research draft, 18 December 2026, proof checked independently internally; not externally refereed. For convex bodies \(H,K\subset\mathbb R^2\) put \(g_{H,K}(x)=|H\cap(K+x)|\). A \(C^2_+\) body has \(C^2\) boundary and everywhere strictly positive curvature.

**Theorem.** If \(H,K,H',K'\) are planar \(C^2_+\) convex bodies and \(g_{H,K}=g_{H',K'}\), then for some \(t\in\mathbb R^2\) either
\[
 (H,K)=(H'+t,K'+t)
 \quad\text{or}\quad
 (H,K)=(-K'+t,-H'+t).
\]
These are exactly the unavoidable trivial associates. This resolves [Bianchi, *Some open problems regarding the covariogram*, Problem 3, printed p.6](https://people.dimai.unifi.it/bianchi/lavori/bianchi_open_prob_covar_Matematiche.pdf#page=6) in the stated \(C^2_+\) class (all four bodies belong to it). No uniqueness against arbitrary competitor pairs is asserted.

**Priority.** [Bianchi, *The covariogram and Fourier–Laplace transform in \(\mathbb C^n\)* (2016), Theorems 4.2 and 6.3](https://arxiv.org/pdf/1312.7816#page=17) gives this cross-covariogram theorem for planar pairs of class \(C^8_+\), using Kobayashi's asymptotic-zero mechanism. We retain the analytic matching idea, prove the needed bounded-imaginary-part asymptotic at the exact \(C^2_+\) threshold by elementary cap estimates, and identify the unordered widths directly from leading real phases. [Bianchi's 2009 polygon theorem](https://arxiv.org/abs/0805.1805) has genuine exceptions. [Sihan Chen's 2026 preprint](https://hexagonmath.org/pdf/2611.00679v1) addresses the distinct ordinary autocovariogram and the zero set of one Fourier–Laplace transform, not the cross-covariogram of two unrelated planar bodies. Targeted primary, arXiv and aiXiv searches found no exact \(C^2_+\) cross result.

## 1. Complex bounded-strip asymptotics at \(C^2_+\)

For a body \(X\), let \(h_X\) be its support function and put
\[
 a_X(u)=-h_X(-u),\quad b_X(u)=h_X(u),\quad w_X(u)=b_X(u)-a_X(u).
\]
Let \(L_u(t)=|X\cap\{x:u\cdot x=t\}|_1\), and let \(\kappa_\pm(u)>0\) be the curvatures at the points with outward normals \(\pm u\). Near either endpoint, with \(s\) the inward distance in the height coordinate, let \(A_\pm(s)\) denote the corresponding chord length. Then, uniformly in \(u\) as \(s\downarrow0\),
\[
 A_\pm(s)=c_\pm s^{1/2}+o(s^{1/2}),\quad
 A_\pm'(s)=\frac{c_\pm}{2}s^{-1/2}+o(s^{-1/2}),\quad
 A_\pm''(s)=-\frac{c_\pm}{4}s^{-3/2}+o(s^{-3/2}),\qquad
 c_\pm=2\sqrt{2/\kappa_\pm(u)}. \tag{1}
\]
Indeed write the boundary about its support point in tangent coordinate as a \(C^2\) positive inward height function. On each half-axis its graph \(\psi(r)\), \(r\ge0\), has \(\psi(0)=\psi'(0)=0,\ \psi''(r)=\kappa_\pm+o(1)\). Each inverse \(r(s)\) has \(r'=1/\psi'(r)\) and \(r''=-\psi''(r)/\psi'(r)^3\), giving (1) by summing two inverse branches. All bounds are uniform by compactness of the normal directions, local graph charts, and the common positive lower bound and modulus of continuity of curvature. Away from the endpoints the boundary intersects the parallel lines transversely, so the chord length is \(C^2\) in height with uniform bounds on regions a fixed distance from the endpoints (compactness/implicit differentiation).

Use the convention \(F_X(\zeta)=\int_X e^{i\zeta\cdot x}\,dx\). For \(z=t+iy,\ t\to+\infty\), and every fixed bound \(|y|\le M\), it follows that
\[
 z^{3/2}F_X(zu)=\Gamma(3/2)\left(c_+(u)e^{iz b_X(u)-3\pi i/4}
                      +c_-(u)e^{iz a_X(u)+3\pi i/4}\right)+o(1) \tag{2}
\]
uniformly in \(u,y\), with the power on the right half-plane branch. Here are the decay details at this low regularity. Use smooth endpoint cutoffs and integrate the interior part twice by parts, giving \(O(t^{-2})\). In an endpoint error \(E(s)=\chi(s)(A_\pm(s)-c_\pm\sqrt{s})\), the bounds on \(E'\) and \(E''\) are respectively \(o(s^{-1/2})\) and \(o(s^{-3/2})\), uniformly. Integrate \(E\) by parts once. In the remaining integral of \(E'\), \(0<s<1/t\) contributes \(o(t^{-1/2})\); on \(s\ge1/t\), integrate by parts again. Its lower boundary is \(o(t^{-1/2})\) after dividing by \(|z|\); the part up to a fixed small \(s_0\) of \(\int|E''|\) is at most \(2\epsilon\sqrt t\) if \(s_0\) is chosen so \(|E''|\le\epsilon s^{-3/2}\); the rest is bounded for fixed \(s_0\). The bounded imaginary part keeps all exponential factors uniformly bounded. Thus the original error is \(o(t^{-3/2})\). For the main cutoff term \(\chi(s)\sqrt{s}\), replace \(\chi(s)\) by \(e^{-Bs}\) with \(B>M+1\); the difference is \(O(s^{3/2})\) at zero with integrable second derivative and has exponentially decaying tails, so its integral is \(O(t^{-2})\). The remaining integral is \(\Gamma(3/2)(B\pm iz)^{-3/2}\), yielding (2) with the indicated upper/lower phase.

## 2. Simple analytic branches, including exclusion of other strip zeros

After division by \(\Gamma(3/2)e^{iz a_X(u)}\), the leading expression in (2) is a two-term exponential. Its simple zeros are
\[
 z_{m,X}(u)=\frac{2\pi m+\pi/2}{w_X(u)}
       + i\,\frac{\log(c_+(u)/c_-(u))}{w_X(u)}. \tag{3}
\]
Widths are bounded above and positively below and the coefficients are positive continuous. Choose a common strip \(|\operatorname{Im}z|<M\) containing all these centers with positive margin for all four factor bodies below. For any fixed sufficiently small disk radius \(\delta>0\), the modulus of the leading expression is uniformly bounded below on the disk circles and throughout the closed strip off the open disks: reduce \(\operatorname{Re}(w_X(u)z)\) modulo \(2\pi\) and use compactness. Normalize as above, take real parts tending to positive infinity, and apply the uniform \(o(1)\) estimate (2). Then Rouché gives one zero, counted with multiplicity, in every high-index disk, and the same bound excludes all remaining sufficiently rightward zeros in that strip. Shrinking fixed \(\delta\) shows that the unique root is
\[
 F_{m,X}(u)=z_{m,X}(u)+o(1)
\]
uniformly in \(u\). It is continuous (pass to limits inside a disk, using the smaller-disk bound and uniqueness). It is real analytic on the connected \(S^1\) by the implicit-function theorem, since \((u,z)\mapsto F_X(zu)\) in local analytic angular coordinates is analytic and the zero is simple. No analyticity of the body's boundary is used. In following a root of another factor which lies in this rightward strip, its disk index cannot change along \(S^1\): the normalized real part \((w_X(u)\operatorname{Re}z-\pi/2)/(2\pi)\) is continuously within a fixed distance less than \(1/4\) from that integer.

## 3. Exact factor matching

Put \(A=H,\ B=-K,\ A'=H',\ B'=-K'\). The equality of cross-covariograms is equality of the two convolutions of indicators, hence
\[
 F_A(\zeta)F_B(\zeta)=F_{A'}(\zeta)F_{B'}(\zeta).
 \tag{4}
\]
This identity also holds for complex frequencies directly by compact support and Fubini. For each fixed \(u\), multiply the real-axis specialization by \(t^3/\Gamma(3/2)^2\) and use (2). The leading exponential polynomial has the two extreme frequencies \(a_A+a_B,\ b_A+b_B\) and the interior frequencies \(a_A+b_B,\ b_A+a_B\). At a coincidence of the interior frequencies their strictly positive coefficients add (the upper and lower phases cancel). Each extreme coefficient is nonzero. The exact distinct frequencies and coefficients are unique under an \(o(1)\) error at \(+\infty\), by integrating against each frequency over \([0,T]\) and dividing by \(T\). The spread between the extremes is \(w_A+w_B\); the difference between the inner frequencies is \(|w_A-w_B|\), interpreted as zero at coincidence. Hence \(\{w_A,w_B\}=\{w_{A'},w_{B'}\}\) pointwise.

If the two widths differ at some \(u_0\), relabel within the unordered pairs so that \(A,A'\) are the wider factors there. For infinitely many high \(m\), \(F_{m,A}(u_0)\) is not a zero of the narrower \(B'\): two consecutive such branches cannot both be zeros of \(B'\) when \(m\) is sufficiently large, since their real separation tends to \(2\pi/w_A(u_0)\), strictly less than the minimum asymptotic separation \(2\pi/w_{B'}(u_0)\) of distinct high strip zeros. For each of those \(m\), (4) along the analytic branch \(F_{m,A}(u)\) forces \(F_{A'}(F_{m,A}(u)u)=0\) identically on \(S^1\). Indeed the composition with \(F_{B'}\) is nonzero at \(u_0\), hence the other factor vanishes on an open set and is real analytic. Its index among the \(A'\) strip zeros is \(m\) at \(u_0\) by equal widths there and (3). The index cannot change, so this is a global equality \(F_{m,A}=F_{m,A'}\) for infinitely many \(m\).

If \(w_A=w_B\) everywhere, all four widths agree. For each \(m\) the same two analytic compositions have identically zero product on \(S^1\), so at least one vanishes identically (a nonzero analytic factor is nonzero on some open set). At least one fixed factor does so for infinitely many \(m\); relabel that one \(A'\). The strip indexing with equal widths again gives the global equality of the \(m\)-th branches along this sequence. No supposition of disjoint zero sets or a rule for splitting coincident multiplicities is needed.

## 4. Reconstruction from the matched sequence

In both cases (3) along the infinite matched sequence gives \(w_A=w_{A'}\) and \(c_+/c_-\) equal at every \(u\). In the plane \(h''+h\) is the positive curvature radius, so equality of widths gives equality of the antipodal sums of curvature radii. The ratio \((c_+/c_-)^2\) is the ordered ratio of those radii; their positive sum and ratio determine them individually. The support functions thus differ by a solution of \(h''+h=0\), which is precisely a translation \(A=A'+x\). Substitute into (4) and cancel the nonzero entire factor \(F_{A'}\) (e.g. on a neighborhood of zero, then by analytic continuation) to obtain \(B=B'-x\). Undoing the possible interchange of factors gives exactly the two associates in the theorem.
