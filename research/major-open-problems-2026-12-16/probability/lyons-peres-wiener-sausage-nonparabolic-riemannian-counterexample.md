# A nonparabolic Wiener sausage on a complete transient four-manifold

Research draft. The arbitrary-manifold version of the reflected Brownian trace conjecture recorded by [Lyons–Peres, *Probability on Trees and Networks*, §9.6, printed p. 337, author PDF p. 354](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf#page=354) is false. There is a smooth complete connected transient Riemannian 4-manifold with nonexplosive Brownian motion whose open unit sausage is almost surely **not** Neumann-parabolic. In fact each sausage contains the same nonparabolic end. This is separate from the Euclidean Wiener-sausage conjecture posed in 2005 and repeated in Benjamini–Gurel-Gurevich–Lyons (2007), which has an [affirmative Euclidean proof](benjamini-gurel-gurevich-lyons-wiener-sausage-parabolicity.md); compare the [affirmative result under a Ricci lower bound](lyons-peres-wiener-sausage-parabolicity-lower-ricci.md). No Ricci lower bound or bounded-geometry assumption is imposed in the literal book passage; our example does not have a global Ricci lower bound. Targeted searches for this book problem and nonparabolic manifold sausages did not identify this obstruction in prior literature.

## 1. Bounded-diameter fibers whose volume grows exponentially

Identify \(S^3\) with the unit quaternions \(SU(2)\), with the standard left-invariant vector fields \(X,Y,Z\) corresponding to \(i,j,k\). Define
\[
  M=\mathbb R\times SU(2),\qquad
  g=dx^2+\eta^2\bigl(X^*\otimes X^*+Y^*\otimes Y^*+e^{2x}Z^*\otimes Z^*\bigr),
\tag{1}
\]
where the coframe is dual to \(X,Y,Z\) on the group and \(\eta=1/(10\pi)\). With \(\nu\) normalized Haar measure, volume is \(C_\eta e^x\,dx\,d\nu\), since only the vertical-in-the-fiber \(Z\)-length is scaled by \(e^x\).

Despite this growth, every fiber \(\{x\}\times SU(2)\) has **intrinsic** diameter at most \(1/4\). Indeed, every unit quaternion has the form
\[
 \exp(i\alpha)\exp(j\beta)\exp(i\gamma)
 =\cos\beta\,\exp(i(\alpha+\gamma))
   +\sin\beta\,j\exp(i(\gamma-\alpha))
\]
with \(0\le\beta\le\pi/2\), \(|\alpha|,|\gamma|\le\pi\): choose phases of the two complex quaternion coefficients in \([-\pi,\pi]\) and take their half-sum and half-difference. Concatenate the corresponding left-translated integral curves of \(X,Y,X\). Every such leg has speed \(\eta\) per unit parameter, independent of \(x\), so the total length is at most \(\eta(5\pi/2)=1/4\). Left translations are fiber isometries, giving the same estimate from any starting point. The family of small fibers is thus a consequence of horizontal noncommutation, not an assertion that the stretching direction itself is short.

The manifold is complete: \(x\) is 1-Lipschitz and any closed bounded \(x\)-strip is compact with its ordinary smooth manifold topology. In particular every Cauchy sequence has a convergent subsequence in such a strip. The unit ambient ball around \((x,y)\) contains all fibers with \(|x'-x|\le1/2\) by vertical travel followed by horizontal travel inside the destination fiber. Its volume therefore tends to infinity as \(x\to+\infty\), which would contradict Bishop–Gromov for any global Ricci lower bound.

## 2. Brownian motion sweeps out the entire positive end at radius one

For a smooth function of \(x\) alone, the Laplace–Beltrami operator of (1) is
\(\Delta f=f''+f'\); also \(|\nabla x|=1\). Consequently for Brownian motion with generator \(\Delta/2\) started at \((0,1)\), the \(x\)-coordinate \(A_s\), up to lifetime, is a standard one-dimensional Brownian motion plus drift \(s/2\). This follows by the stopped martingale characterization (quadratic variation \(s\) up to the stopping time) on compact strips. There is no finite explosion: escape from compact sets requires \(|A_s|\) unbounded, whereas on any finite time interval the probability of exiting \(|x|\le L\) is at most the ordinary drifted Brownian exit probability there, tending to zero as \(L\to\infty\). Thus the representation holds globally.

Almost surely \(A_s\to+\infty\), proving transience of the underlying Brownian motion. Its continuous path attains each level \(x\ge0\). At the attained time some point of the fiber is visited, and the entire fiber is within distance \(1/4<1\) of that point. Consequently the unit sausage
\(
 U=\bigcup_{s\ge0}B_M((A_s,Y_s),1)
\)
contains \(V=(0,\infty)\times SU(2)\) almost surely. It is an open connected domain.

## 3. The included end is Neumann-nonparabolic

For \(u\in W^{1,2}(V)\) its Haar mean \(m(x)=\int_{SU(2)}u(x,y)\,d\nu(y)\) has a locally absolutely continuous representative, by ordinary Sobolev slicing on compact strips. Since the volume density in (1) is independent of \(y\) relative to Haar, Jensen gives \(m,m'\in L^2((0,\infty),e^x dx)\), and
\[
 {\cal E}_V(u,u)=\tfrac12\int_V|\nabla u|^2\,d\mathrm{vol}
 \ \ge\ \frac{C_\eta}{2}\int_0^\infty e^x|m'(x)|^2\,dx .
\]
Weighted Cauchy–Schwarz makes \(m'\) absolutely integrable on each tail, so \(m(\infty)\) exists and must be zero by the weighted \(L^2\) bound. Another Cauchy–Schwarz estimate now gives
\[
 |m(x)|^2\le
 \left(\int_x^\infty e^{-s}\,ds\right)
 \left(\int_x^\infty e^s|m'(s)|^2\,ds\right)
 \le \frac{2}{C_\eta}\,e^{-x}{\cal E}_V(u,u).
\tag{2}
\]
If the Neumann form on \(U\) were recurrent, it would admit form-domain cutoffs \(0\le u_n\le1\) converging to 1 almost everywhere with energy tending to zero (the standard symmetric form recurrence criterion). Restrict them to \(V\); these are in \(W^{1,2}(V)\), with no larger energy. By Fubini and dominated convergence their fiber means approach 1 for almost every \(x>0\). This contradicts (2). The same contradiction works for any reflected-form realization on \(U\) with domain contained in \(W^{1,2}(U)\) and its ordinary gradient energy, in particular the closure of ambient smooth restrictions. No claim about reflected starts at every boundary point is needed.

This separates the Euclidean and arbitrary-Riemannian readings: bounded metric fiber diameter and growing Riemannian area can coexist when local geometry is unrestricted, letting a single Brownian path capture an entire transient end inside its fixed-radius neighborhood.