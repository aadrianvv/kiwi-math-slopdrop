# Exactly which spin-factor subspaces have a positive tracial joint spectral measure?

Research draft. Independent proof audit passed; final priority checking remains separate. This concerns the *single simultaneous radial trace measure*, not every individual \(L_p\)-embedding separately.

On a real Euclidean spin factor \(\mathbb R\oplus\mathbb R^m\) the normalized spectral law of \((s,v)\) assigns weight \(1/2\) each to \(s+|v|\) and \(s-|v|\). This is also the normalized spectral law of the corresponding self-adjoint Clifford pencil \(sI+\sum_j v_j\Gamma_j\); one may take traceless anticommuting Hermitian involutions \(\Gamma_j\). Write
\[
  Hf(q)=\int_0^1 \frac{1-t}{t} f(tq)\,dt .
\]
For a real subspace \(V\simeq\mathbb R^d\), call a positive Radon measure on \(\mathbb R^d\setminus\{0\}\) a tracial joint measure if, for every \(\theta\in\mathbb R^d\),
\[
 \int f(\theta\cdot x)\,d\mu(x)=\tfrac12\bigl[Hf(\lambda_+(\theta))+Hf(\lambda_-(\theta))\bigr],            \tag{1}
\]
where \(\lambda_\pm(\theta)\) are the two spectral values of the parameter \(\theta\) in \(V\). It is enough to require (1) for continuous compactly supported \(f\) away from zero: this fixes every projected measure on the punctured line, hence also (1) for all Borel \(f(0)=0\) with the right-hand absolute integrals finite. The property is invariant under invertible real changes of coordinates in \(V\).

**Theorem.** A positive tracial joint measure exists for \(V\) exactly in the following cases:
- \(d\le2\);
- \(3\le d\le5\) and \(V\) contains no definite element, i.e. every \((s,v)\in V\) satisfies \(|s|\le |v|\).

For \(d=0\) this uses the zero measure. Thus the theorem classifies every real subspace of the Hermitian \(2\times2\) matrices, and, in arbitrarily high-dimensional spin factors, gives the sharp cutoff at dimension five. In the positive cases the same measure yields
\[
   \frac{|\lambda_+(\theta)|^p+|\lambda_-(\theta)|^p}{2}
       =p(p+1)\int|\theta\cdot x|^p\,d\mu(x)\qquad (p>0).
\]
Failure of (1) does not by itself imply an individual \(L_p\)-embedding fails.

## 1. Normal form, support and a dimension-three distribution

If projection to the spatial coordinate is injective, choose orthonormal coordinates in its image and write \(V\) as a graph. Its spectral values become
\[
   \lambda_\pm(\theta)=a\cdot\theta\pm|\theta|
\]
for a fixed \(a\in\mathbb R^d\); the no-definite condition is exactly \(|a|\le1\). If the projection is not injective then the scalar line lies in \(V\), and subtracting scalar parts gives the vertical product \(V=\mathbb R\oplus W\), \(W\) a spatial subspace. Restricting (1) to a parameter subspace preserves existence: project the measure and discard its value at the origin. This is locally finite on the punctured target because inverse images of compact sets away from zero stay away from the original origin, and the supporting measure is bounded in the sense below. For \(d=1\) use the explicit one-dimensional radial law in (1). For \(d=2\) existence is Heinävaara's planar theorem, applied to the two Hermitian Clifford representatives (equivalently, two generators use at most two spatial directions and ordinary Pauli matrices).

In the graph case, any measure in (1) is carried by \(K=\operatorname{conv}(\{0\}\cup(a+\overline B_2^d))\). In fact each scalar projection prescribed by (1) lies between the extreme support values of \(K\) in its direction. Apply this to a countable dense set of directions and intersect the corresponding halfspaces. The complement of their intersection has measure zero and the intersection is \(K\). Taking \(f(q)=|q|\) in coordinate projections shows \(\int|x|\,d\mu<\infty\), and \(f(q)=q^2\) shows \(\int|x|^2\,d\mu<\infty\).

Let \(\sigma_t^{(d)}\) be normalized uniform surface measure on \(t(a+S^{d-1})\) and \(D_a=a\cdot\nabla_x\). In dimension three define the compactly supported distribution
\[
 T_3[\phi]=\int_0^1\frac{\sigma_t^{(3)}[\phi-\phi(0)]}{t}\,dt
                  -\int_0^1 (1-t)\sigma_t^{(3)}[D_a\phi]\,dt .       \tag{2}
\]
For a ridge function \(\phi(x)=f(\theta\cdot x)\), \(f(0)=0\), this is exactly the right side of (1). To see it put \(\ell=a\cdot\theta\), \(r=|\theta|\) and
\[
 F_t=\tfrac12\int_{-1}^1 f(t(\ell+ru))\,du,\qquad
 G_t=\tfrac12\int_{-1}^1 \ell f'(t(\ell+ru))\,du .
\]
The scalar projection of the uniform law on \(S^2\) is uniform on \([-1,1]\). Changing variables in \(tF_t\) and differentiating gives
\[
 (tF_t)'=\tfrac12 \bigl[f(t(\ell+r))+f(t(\ell-r))\bigr]+tG_t .
\]
Integrate against \((1-t)/t\) by parts. The boundary at 0 vanishes since \(F_t=O(t)\), and the one at 1 vanishes by the factor \(1-t\). This gives (2). The direction \(r=0\) is immediate.

If a positive measure in (1) exists then (2) must agree with it on tests supported off zero. In fact the measure defines the compactly supported distribution \(U[\phi]=\int(\phi(x)-\phi(0))\,d\mu(x)\), finite by the first moment. Test (2) and \(U\) on the Fourier exponentials; the identity for the smooth scalar function \(f(q)=e^{iq}-1\) gives the same Fourier transform for all \(\theta\). Both distributions have compact support, so Fourier uniqueness gives \(U=T_3\). Consequently any region of strictly negative smooth density for \(T_3\) away from zero rules out (1).

## 2. Positive measure in five dimensions

For \(d=5\) and \(|a|<1\), every nonzero point in \(a+B_2^5\) is written uniquely as
\[
 x=t(a+\omega),\quad 0<t<1,\quad \omega\in S^4 .
\]
In fact the unit ball centered at \(a\) is convex and contains zero in its interior, so each ray from zero meets its boundary once. Put \(A=|a|^2,\ \zeta=a\cdot\omega,\ D=1+\zeta\) and \(C=|S^4|^{-1}\). The measure has the following nonnegative volume and boundary components:
\[
  d\mu_{\rm int}(x)
     =C\,\frac{(1-A)\{1-A+t(A+\zeta)\}}{t^5D^5}\,dx,\qquad
  d\mu_{\rm bdry}\bigl(a+\omega\bigr)
     =\frac{1}{3D^2}\,d\sigma_1^{(5)}(a+\omega).                    \tag{3}
\]
Here \(1-A+t(A+\zeta)>0\) since it is linear in \(t\), and its endpoints \(1-A\), \(1+\zeta\) are positive. The displayed measure is locally finite on the punctured space and has finite first moment.

To verify (3), write \(F_t=\sigma_t^{(5)}[\phi]\), \(G_t=\sigma_t^{(5)}[D_a\phi]\), \(J_t=\sigma_t^{(5)}[D_a^2\phi]\) for a ridge test \(\phi(x)=f(\theta\cdot x)\) with \(f(0)=0\). In one coordinate the uniform spherical law on \(S^4\) has density \(3(1-u^2)/4\) on \([-1,1]\). Let \(F_t^{[3]}\) be the same one-dimensional average using the uniform density \(1/2\). Integration by parts in \(u\) gives
\[
    F_t^{[3]}=F_t+\frac t3(F_t'-G_t).
\]
Indeed the derivative in \(t\) minus the \(a\)-derivative inserts \(ru f'\), and \(-[u(1-u^2)]' = -1+3u^2\) corrects the density to \(1/2\). Applied to the derivative test it similarly gives \(G_t^{[3]}=G_t+\frac t3(G_t'-J_t)\). Insert both in the dimension-three scalar computation giving (2), and integrate \(F'_t\) and \(t(1-t)G'_t\). The radial trace in (1) equals
\[
  T_5[\phi]=\tfrac13\sigma_1^{(5)}[\phi]
              +\int_0^1\frac{\sigma_t^{(5)}[\phi]}t\,dt
              -\int_0^1(1-t/3)\sigma_t^{(5)}[D_a\phi]\,dt
              +\tfrac13\int_0^1t(1-t)\sigma_t^{(5)}[D_a^2\phi]\,dt .         \tag{4}
\]
The endpoint \(F_0\) is zero by \(f(0)=0\). Formula (4) makes sense on all smooth tests vanishing at zero.

For algebraic details, the Jacobian of \((t,\omega)\mapsto x\) is \(t^4D\) with respect to \(dt\) times surface area. Thus an integral with weight \(g(t)\,\sigma_t^{(5)} dt\) has density \(C g(t)/(t^4D)\) inside the translated ball. Also
\[
 D_a t=\frac{\zeta}{D},\qquad D_a\zeta=\frac{A-\zeta^2}{tD},
 \qquad D_a(t^q/D)=t^{q-1}\frac{N_q}{D^3},\quad
 N_q=q\zeta+(q+1)\zeta^2-A .
\]
The first formula follows by differentiating \(|x-ta|=t\); the next by differentiating \(\omega=x/t-a\). Put \(W=A-\zeta^2\). Differentiating once more gives
\[
 D_a^2(t^q/D)=t^{q-2}\frac{(q-1)\zeta D N_q+W(DN_q'-3N_q)}{D^5}.
\]
Inside \(0<t<1\), (4)'s density divided by \(C\) is
\[
 \frac{t^{-5}}D
   + D_a\bigl((t^{-4}-t^{-3}/3)/D\bigr)
   + \tfrac13D_a^2\bigl((t^{-3}-t^{-2})/D\bigr).
\]
Multiplying by \(t^5D^5\), the constant coefficient in \(t\) is
\[
 D^4+D^2N_{-4}
   +\tfrac13[-4\zeta D N_{-3}+W(DN'_{-3}-3N_{-3})]=(1-A)^2,
\]
and its coefficient of \(t\) is
\[
 -\tfrac13D^2N_{-3}
   -\tfrac13[-3\zeta D N_{-2}+W(DN'_{-2}-3N_{-2})]=(1-A)(A+\zeta).
\]
This gives the first density of (3).

For the boundary terms, write the surface measure as \(C\,\delta(t-1)/D\) in ambient distribution notation, where \(\delta(t-1)\) means integration with surface density \(1/|\nabla t|=D\). The first derivative of the truncated density \((1-t/3)/(t^4D)\) produces boundary coefficient \(-2\zeta/(3D^2)\); the untruncated derivative of \((1-t)/(t^3D)\) at \(t=1\) is \(-\zeta/D^2\). Because the latter density itself vanishes at \(t=1\), its second distributional derivative produces no derivative of a boundary delta and gives coefficient \(\zeta^2/D^3\). Together the total coefficient from (4) is
\[
 \frac{1}{3D}-\frac{2\zeta}{3D^2}+\frac{\zeta^2}{3D^3}
       =\frac1{3D^3}.
\]
This is the boundary formula in (3). These operations initially identify (4) with (3) on smooth tests supported off the origin. To extend to smooth tests \(\phi\) with \(\phi(0)=0\), cut them off at \(|x|\le\varepsilon\) with cutoff changing on \([\varepsilon,2\varepsilon]\). The discarded test has magnitudes \(O(|x|),O(1),O(1/\varepsilon)\) for order \(0,1,2\); its support has \(t=O(\varepsilon)\) since \(|x|\ge t(1-|a|)\). Each discarded integral of (4) is \(O(\varepsilon)\), and the same is true of its (3) integral by the Jacobian. Thus no extra origin term contributes, and the ridge calculation proves (1).

The case \(d=5, |a|=1\) follows by a positive measure limit. For \(a_j\to a\) with \(|a_j|<1\), the finite measures \(\nu_j=|x|^2\mu_{a_j}\) are carried on a common compact ball and have total mass \((5+|a_j|^2)/6\), by their second moments from (1). Pass to a weak subsequential limit \(\nu\), and define \(d\mu=|x|^{-2}d\nu\) off zero. For any continuous scalar test supported away from zero, the test \(x\mapsto f(\theta\cdot x)/|x|^2\) extends continuously by zero at the origin. The right sides of (1) converge as well, since these scalar tests vanish near zero. This proves (1) in the limit. To obtain \(d=3,4\) with \(|a|\le1\), embed \(a\) in \(\mathbb R^5\), apply this construction and project on the selected spatial subspace.

## 3. Definite directions obstruct positive joint measures

Consider a graph in dimension three with \(|a|>1\). On any region away from zero, the outer boundary and the tangent cone to \(a+S^2\), the map \((t,\omega)\mapsto x=t(a+\omega)\) can have two smooth branches. Include every branch with \(0<t<1\); its positive volume Jacobian is \(t^2|D|\), \(D=1+a\cdot\omega\). From (2) the signed density on each branch is obtained by adding \(C/(t^3|D|)\) to the directional derivative of \(C(1-t)/(t^2|D|)\), now with \(C=|S^2|^{-1}\). The same derivatives \(D_a t=\zeta/D\), \(D_a\zeta=(A-\zeta^2)/(tD)\), using the locally fixed sign of \(D\), give the result
\[
        C\frac{1-A+t(A+\zeta)}{t^3|D|D^2}.                         \tag{5}
\]
For \(x\) on the axis \(\mathbb R_+ a\) sufficiently close to zero, the two preimages have \(t=|x|/(|a|\pm1)\), \(D=1\pm|a|\), and both numerators in (5) are strictly negative because \(A>1\) and \(t\) is small. This persists in an open neighborhood around such a point, disjoint from all branch boundaries. The sum of the densities in that neighborhood is strictly negative. By the Fourier uniqueness following (2), (1) is impossible. In higher graph dimensions restrict to a three-dimensional spatial subspace containing \(a\); it retains the same \(|a|\).

The vertical product with \(d\ge3\) also fails, already on the scalar line and two orthogonal spatial directions. For these directions write \(X_0,X_1,X_2\) for the coordinates in the putative measure. The fourth-moment projection formula would be
\[
 \int (u X_0+vX_1+wX_2)^4 d\mu
   = \tfrac1{20}\bigl[u^4+6u^2(v^2+w^2)+(v^2+w^2)^2\bigr].
\]
The \(u^4,v^4,u^2v^2\) coefficients force \(\int (X_0^2-X_1^2)^2d\mu=0\), and similarly \(X_0^2=X_2^2\) almost everywhere. But then the \(v^2w^2\) coefficient must be \(6/20\), not \(2/20\), a contradiction. This uses only the single fourth-moment representation in that particular restriction.

## 4. No graph works in dimension above five

Suppose (1) holds in graph dimension \(d\ge6\). Take a fixed positive-area patch of directions \(\theta\in S^{d-1}\) with \(\ell=a\cdot\theta\ge0\), and set \(L_\theta=1+\ell\). By (1), the halfspace cap
\[
       B_{\theta,\varepsilon}=\{x\in K:\theta\cdot x>L_\theta-\varepsilon\}
\]
has mass at least
\[
 \tfrac12\int_{1-\varepsilon/L_\theta}^1(1-t)/t\,dt
          \ \ge\ \varepsilon^2/[4(1+|a|)^2]
\]
for \(0<\varepsilon<1/2\), by the upper endpoint of the spectral pair. Every \(x\in K\) can be written \(x=s(a+y)\), \(0\le s\le1,\ |y|\le1\). If \(x\) lies in the cap then
\[
 (1-s)L_\theta+s(1-\theta\cdot y)<\varepsilon .
\]
Consequently \(1-s=O(\varepsilon)\) and \(|y-\theta|=O(\sqrt\varepsilon)\); hence \(x\) lies within \(C_a\sqrt\varepsilon\) of \(a+\theta\). The patch permits \(\gg_a\varepsilon^{-(d-1)/2}\) directions with pairwise spacing more than \(3C_a\sqrt\varepsilon\), for example by a maximal packing and the area bound for spherical caps. The corresponding \(B_{\theta,\varepsilon}\) are disjoint, and all lie away from the origin since \(\theta\cdot x>1-\varepsilon\). Their total mass is \(\gg_a\varepsilon^{2-(d-1)/2}\), unbounded as \(\varepsilon\downarrow0\) when \(d\ge6\). This contradicts local finiteness on the compact punctured portion of \(K\). This argument does not assume \(|a|\le1\); together with §§1–3 it completes the classification.

## Literature boundary

Heinävaara, [*Tracial joint spectral measures*](https://arxiv.org/abs/2310.03227), especially Theorem 1.4 and the paragraph following Corollary 1.5, establishes the planar theorem in 2023 (published [Invent. Math. 239, 505–530](https://doi.org/10.1007/s00222-024-01309-6)) and notes the existence of higher-dimensional obstructions to individual Schatten-\(p\) embeddings. This work does not change the already settled two-dimensional or Hanner conclusions. Chen, [*Tracial joint spectral measures in finite von Neumann algebras and Hanner inequalities in noncommutative \(L_p\)*](https://hexagonmath.org/pdf/2611.01228v1), gives a bounded self-adjoint pair extension and a planar Pauli example, not the higher-dimensional spin-factor classification. Recent [*Phase Inversion in Noncommutative \(L_q\)-Embeddability*](https://airr.science/papers/ARR-2026-03VAH0CC09877BFY/) discusses individual \((p,q)\) embeddings and distortion of the full Jordan spin factors; those are not (1), and no conclusion about its proposed fixed-\(p,q\) phase diagram is claimed. The 3D vertical obstruction is consistent with known fixed-\(p\) failures. The claimed novelty is the higher-dimensional sharp simultaneous measure criterion, particularly the explicit 5D positive formula, projection consequences and the dimension-six cap-count obstruction. No exact overlap appeared in targeted searches; priority remains provisional.
