# The diameter disk of a unicritical compressed shift

Research proof, 17 December 2026. The Clark-polygon and radius arguments have been independently checked.

For \(n\ge2,\ 0\le t<1\), put \(B_t(z)=((z-t)/(1-tz))^n\) and \(S_{B_t}=P_{H^2\ominus B_tH^2} M_z|_{H^2\ominus B_tH^2}\). Write \(W_t=W(S_{B_t})\). For \(a,z\in\mathbb D\), their pseudohyperbolic distance is \(\rho(a,z)=|(z-a)/(1-\bar a z)|\).

**Theorem.** The closed Euclidean disk whose horizontal diameter is \(W_t\cap\mathbb R\) is contained in \(W_t\). Its pseudohyperbolic radius is at least \(\cos(\pi/(n+1))\), with strict inequality for \(t>0\). In fact the radius of this particular disk is strictly increasing with \(t\), and tends to \(1\) for \(t\uparrow1\). The uniform lower bound is sharp at \(t=0\).

This proves Bickel–Corbett–Glenning–Guan–Vollmayr-Lee's [2023 Conjecture 2.4](https://arxiv.org/abs/2312.04537), exactly for their form (6) (their statement begins at \(n=3\)). In their paper the same radius bound was proved for \(n=5\), with numerical evidence for further dimensions; the earlier [Bickel–Gorkin Theorem 1.6](https://arxiv.org/abs/2112.06321) matches this radius for n=3 and gives weaker general radii in higher dimensions. The [complete Crouzeix theorem](https://github.com/openai/math/tree/main/preprints/The-complete-Crouzeix-theorem-September-23-2026) does not imply the disk assertion; this is a geometric containment, not another proof of the Crouzeix bound. The all-degree, all-parameter disk, its diameter placement and the monotonicity below are the scope. I did not locate an intervening proof by exact-statement, author and KMS-numerical-range searches. The theorem does not claim that this disk is the largest possible pseudohyperbolic disk individually for \(t>0\), nor that all non-unicritical compressed shifts enjoy the same geometry.

## 1. The Clark-polygon test, with no support-of-intersections assumption

By the [Gau–Wu unitary-dilation intersection theorem](https://doi.org/10.1080/03081089808818577) in its disk model (see [Bickel–Gorkin, §3 and Theorem 3.5](https://arxiv.org/pdf/1810.11680)), \(W_t\) is the intersection over \(\lambda\in\mathbb T\) of the polygons with vertices the preimages of \(\lambda\) under \(z\mapsto zB_t(z)\). More precisely these are the spectra of the Clark one-dimensional unitary dilations. For the unrotated \(B_t\), the map \(\xi\mapsto \xi B_t(\xi)\) on the unit circle is strictly orientation preserving, of degree \(n+1\).

Write \(\phi_t(z)=(z-t)/(1-tz)\). A direction has unit normal \(e^{i\theta}\); for support level \(s\in(-1,1)\), the closed circle cap \(\Re(e^{-i\theta}z)\ge s\) is the arc between \(z_\pm=e^{i\theta}(s\pm i\sqrt{1-s^2})\), centered at \(e^{i\theta}\), of angular half-length \(\eta=\arccos s\). This cap contains a vertex of every Clark polygon exactly when the argument advance of \(zB_t(z)\) across the arc is at least \(2\pi\): the advance is monotone, so its image covers the whole circle exactly in that case. Equivalently, **every** polygon's support in direction \(\theta\) is at least \(s\). Thus to include a proposed disk in \(W_t\) it suffices to check this condition at its own support levels in all directions, and then apply support inclusion in each polygon separately. No formula exchanging a support function of an intersection with a minimum is used.

The angular half-length \(\gamma\in(0,\pi)\) of the image arc under \(\phi_t\) satisfies
\[
 \cot\gamma=\frac{(1+t^2)s-2t\cos\theta}{(1-t^2)\sqrt{1-s^2}} .
\tag{1}
\]
Indeed \(e^{i\gamma}\) is the normalization to unit modulus of
\[
 e^{-i\eta}(z_+-t)\overline{(z_--t)}
 =e^{i\eta}+t^2e^{-i\eta}-2t\cos\theta .
\]
This square root for the ratio of the two transformed endpoints is the correct one: it has positive imaginary part \( (1-t^2)\sin\eta>0\) and agrees with \(e^{i\eta}\) at \(t=0\), where \(\phi_0\) is the identity. For all \(t<1\) the image arc half-length stays in \((0,\pi)\), so continuity determines the same branch.

The full angular advance is \(2\eta+2n\gamma\). Using that cotangent is decreasing on \((0,\pi)\), the cap criterion is therefore equivalent to
\[
 H_n(s):=\sqrt{1-s^2}\cot\!\left(\frac{\pi-\arccos s}{n}\right)
 \ \ge\ \frac{(1+t^2)s-2t\cos\theta}{1-t^2}.                       \tag{2}
\]
For \(t=0\) the argument advance is simply \(2(n+1)\arccos s\), giving the regular-polygon disk of radius \(\cos(\pi/(n+1))\). In what follows take \(0<t<1\).

## 2. A concavity that certifies the real-diameter disk

\(H_n\) is concave on \((-1,1)\) for \(n\ge2\), strictly for \(n\ge3\). To prove this let \(s=-\cos(nq)\), \(0<q<\pi/n\), so \(H_n(s)=\sin(nq)\cot q\). Differentiating with respect to \(s\), or first putting \(v=nq\), gives
\[
 \sin v\,H_n''(s)
 =-\csc^2v\cot q-\frac1n\cot v\,\csc^2q
    +\frac2{n^2}\cot q\,\csc^2q.
\]
Divide by positive factors (including \(\cot q>0\)) and multiply by \(\sin^2v\). The inequality \(H_n''(s)\le0\) is equivalent to
\[
 1+\frac{\sin(nq)\cos(nq)}{n\sin q\cos q}
     -2\left(\frac{\sin(nq)}{n\sin q}\right)^2\ge0.               \tag{3}
\]
For \(A(q)=\sin(nq)/(n\sin q)\), this is \(1-A^2+A A'\tan q\ge0\), or precisely that \((1-A^2)/\sin^2q\) is nonincreasing. The elementary Fejér expansion yields
\[
 \frac{1-A(q)^2}{\sin^2q}
 =\frac4{n^2}\sum_{j=1}^{n-1}(n-j)
      \left(\frac{\sin(jq)}{\sin q}\right)^2 .
\]
Each summand is nonincreasing: \(0<jq<\pi\) and \(j\cot(jq)\le\cot q\) by strict decrease of \(x\cot x\) for \(0<x<\pi\). For \(j\ge2\) it is strictly decreasing. This proves (3) and concavity.

Let \(s_+\) and \(-s_-\) be the unique support levels giving equality in the cap criterion at \(\theta=0,\pi\), respectively. These exist uniquely in \((-1,1)\) because in each direction the angular advance increases continuously and strictly from 0 to \(2(n+1)\pi\) as the cap level decreases from 1 to \(-1\). For each of these levels there is a specific Clark polygon whose two outside-most vertices are the cap endpoints: their images under \(zB_t(z)\) coincide when the advance is \(2\pi\), and no root having that value lies in the open cap. Therefore every point of \(W_t\) has real coordinate in \([s_-,s_+]\). The interval is nondegenerate: \(S_{B_t}\) is the real upper triangular matrix (7) of the conjecture paper, with diagonal \(t\) and nonzero first off-diagonal \(1-t^2\); the real part is not scalar. Its numerical range has distinct extremal real coordinates, even without any assertion about the intersection's supports. The \(\cos\theta=1\) and \(-1\) support right sides in (2), compared at any fixed \(s\), also show \(s_+\ge -s_-\), strictly for \(t>0\), so \(c=(s_++s_-)/2>0\).

Consider the Euclidean disk with center \(c\) and radius \(R=(s_+-s_-)/2>0\). Its support levels are \(s=R+c\cos\theta\in[-s_-,s_+]\). Substitute \(\cos\theta=(s-R)/c\) into the right hand side of (2). This becomes an affine function of \(s\), coinciding with \(H_n(s)\) at both interval endpoints. Concavity places the graph above its chord, proving the cap criterion in all directions. Hence the disk lies in every Clark polygon and in \(W_t\). This also proves that the actual real intersection with \(W_t\) is exactly \([s_-,s_+]\).

## 3. Its pseudohyperbolic radius

Write \(\eta_\pm\in(0,\pi)\) for the corresponding cap half-lengths, so \(s_+=\cos\eta_+\), \(s_-=-\cos\eta_-\). Put \(a=(1+t)/(1-t)\), \(\lambda=\log a\). On the arc about \(+1\), the map \(\phi_t\) multiplies the tangent of the half-angle by \(a\); on the arc about \(-1\) it multiplies that coordinate (measured from \(-1\)) by \(a^{-1}\). This follows by the Cayley transform, or by substituting \(e^{i\eta}=(1+i\tan(\eta/2))/(1-i\tan(\eta/2))\). Setting \(x_+=\tan(\eta_+/2)\) and \(x_-=\tan(\eta_-/2)\), their equality conditions \(\eta_\pm+n\gamma_\pm=\pi\) become
\[
 \arctan x_+ + n\arctan(e^\lambda x_+)=\pi/2,\qquad
 \arctan x_- + n\arctan(e^{-\lambda} x_-)=\pi/2.                 \tag{4}
\]
Let \(f(\lambda)=\log x_+\) denote the unique solution of the first equation for each real \(\lambda\), so \(x_-=e^{f(-\lambda)}\). We show \(f\) strictly concave. Set \(g(y)=\arctan(e^y)\), \(u=f(\lambda)\), \(v=f(\lambda)+\lambda\) and \(A=g'(u),\,B=n g'(v)\). Implicit differentiation gives \(f'=-B/(A+B)\). Since \(g''(y)=-g'(y)\tanh y\), a second differentiation gives
\[
 f''(\lambda)=\frac{AB}{(A+B)^3}\left(B\tanh u+A\tanh v\right).
\]
Put \(\phi=2n g(v)\in(0,\pi)\). Then \(2g(u)=\pi-\phi\), and \(g'(y)=\frac12\sin(2g(y))\), \(\tanh y=-\cos(2g(y))\). The sign of \(f''\) is the sign of
\[
 n\sin(\phi/n)\cos\phi-\sin\phi\cos(\phi/n).
\]
It is negative for \(\phi\ge\pi/2\), because \(n\ge2\) and \(\cos(\phi/n)>0\) in the interior. For \(0<\phi<\pi/2\) it is negative by the strict inequality \(n\tan(\phi/n)<\tan\phi\). Therefore \(f\) is strictly concave; \(f(\lambda)+f(-\lambda)\) is strictly decreasing for positive \(\lambda\) and at \(\lambda=0\) equals \(2\log\tan(\pi/[2(n+1)])\). In particular
\[
 x_+x_-\le \tan^2\!\left(\frac{\pi}{2(n+1)}\right),
\tag{5}
\]
strict if \(t>0\).

Finally the pseudohyperbolic distance between the real endpoints is
\[
 \frac{s_+-s_-}{1-s_+s_-}
 =\frac{1-(x_+x_-)^2}{1+(x_+x_-)^2}.
\]
A real disk automorphism maps their hyperbolic midpoint to zero and the endpoints to \(\pm r_t\). It maps the diameter circle to the circle centered at zero with radius \(r_t\), since it preserves circles and the real line. Thus \(2r_t/(1+r_t^2)\) equals the last displayed distance, which gives
\[
 r_t=\frac{1-x_+x_-}{1+x_+x_-}.
\]
By (5) this is at least \(\cos(\pi/(n+1))\), strictly for \(t>0\), and is strictly increasing. For the limiting claim, as \(\lambda\to+\infty\), (4) gives \(x_+\sim e^{-\lambda}\tan(\pi/(2n))\), because \(x_+\to0\) and \(e^\lambda x_+\) tends to the indicated finite constant. The second equation gives \(x_-\to\infty\), \(e^{-\lambda}x_-\to0\), and \(x_-\sim e^{\lambda/2}/\sqrt n\) by \(\pi/2-\arctan y\sim1/y\) and \(\arctan z\sim z\) at their respective endpoints. Thus \(x_+x_-\to0\) and \(r_t\to1\), as claimed. At \(t=0\) the classical regular-polygon numerical range has radius \(\cos(\pi/(n+1))\) about zero; no disk of larger pseudohyperbolic radius fits inside it, since \(W_0\)'s pseudohyperbolic diameter is \(2r_0/(1+r_0^2)\).
