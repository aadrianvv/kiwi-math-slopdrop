# No harmonic gradient homeomorphism from the three-ball onto all of space

*December 18, 2026. Proof draft for independent review.*

## 1. Exact question and reduction to a Legendre potential

[Mateljević's April 2015 question](https://www.researchgate.net/post/Is-there-a-univalent-harmonic-gradient-mapping-of-the-unit-ball-in-mathbbR3-onto-the-hole-space-mathbbR3) asks whether a univalent harmonic gradient map carries the open three-dimensional unit ball onto \(\mathbb R^3\). Here harmonic gradient means the gradient of a real harmonic potential, the conventional definition also used by the author (see his [related April 2015 question](https://www.researchgate.net/post/Are_there_characterization_of_harmonic_gradient_mapping_from_the_unit_ball_onto_itself_in_3-space), whose discussion distinguishes gradients of nonharmonic potentials). This is the gradient specialization of Shapiro's general coordinatewise harmonic homeomorphism question, printed as Problem 7.26 in [Hayman–Lingham, *Research Problems in Function Theory*](https://doi.org/10.1007/978-3-030-25165-9_7). The latter, without a gradient hypothesis, is not addressed here. Targeted exact-question and harmonic gradient searches did not locate a matching answer.

**Theorem.** There is no harmonic \(U\) on the open ball \(B^3\) such that \(\nabla U:B^3\to\mathbb R^3\) is a homeomorphism. More generally, in every \(d\ge3\) there is no such gradient **diffeomorphism** of a harmonic potential if its Hessian has exactly one eigenvalue of one sign and \(d-1\) of the other sign everywhere.

For \(d=3\), a harmonic gradient homeomorphism is a diffeomorphism by [Lewy's 1968 theorem](https://annals.math.princeton.edu/1968/88-3/p06). Since its real nonsingular Hessian is trace zero, the signature is constant and is one of the stated signatures. In the general conditional theorem, replace \(U\) by \(-U\) if necessary to make the number of negative eigenvalues one. Subtract the linear term with gradient \(\nabla U(0)\) so that the image of \(0\) is \(0\).

Suppose such a gradient diffeomorphism exists. Denote its inverse by \(x(y)\) and define the (not necessarily convex) Legendre function
\[
v(y)=x(y)\cdot y-U(x(y))+\mathrm{constant},\qquad v(0)=0.
\]
Differentiation gives \(\nabla v(y)=x(y)\) and \(D^2v(y)=[D^2U(x(y))]^{-1}\). In particular \(v\) has a unique critical point \(0\), of Morse index one. Its gradient obeys
\[
|\nabla v|<1,\qquad |\nabla v(y)|\longrightarrow1\quad\text{uniformly as }|y|\longrightarrow\infty.
\tag{1}
\]
Indeed the gradient image is \(B^d\) and the forward image of each closed ball \(\{|x|\le1-\epsilon\}\) is compact. If the positive eigenvalues of \(D^2U\) are \(\lambda_1,\ldots,\lambda_{d-1}\), the negative one equals \(-\sum_i\lambda_i\). Therefore
\[
\Delta v=\sum_i\frac1{\lambda_i}-\frac1{\sum_i\lambda_i}>0,\qquad
\operatorname{tr}\bigl[(D^2v)^{-1}\bigr]=0.
\tag{2}
\]
We show that (1)–(2), the index-one signature, and the unique critical point are incompatible.

## 2. An affine blow-down

Set \(v_R(y)=v(Ry)/R\). These functions are uniformly 1-Lipschitz and vanish at \(0\), so along some \(R_j\to\infty\) they converge locally uniformly to a globally 1-Lipschitz \(w\). Since each \(v_R\) is subharmonic, \(w\) is distributionally subharmonic. We prove that each such limit is a linear function with unit gradient.

First let \(D\) be any ball whose closure misses \(0\). For sufficiently large \(R\), \(|\nabla v_R|\ge1-\delta_R\) on \(\overline D\), with \(\delta_R\to0\) by (1). From \(y\in D\), run the unit-speed descending flow \(-\nabla v_R/|\nabla v_R|\) until it exits \(D\) at \(z\). It exits in finite time since \(v_R\) falls by at least \(1-\delta_R\) per unit time while in the ball. Its length is at least \(|y-z|\) and hence \(v_R(y)\ge v_R(z)+(1-\delta_R)|y-z|\). For any boundary point \(z'\), the opposite bound \(v_R(y)\le v_R(z')+|y-z'|\) is just 1-Lipschitz continuity. Letting \(R=R_j\to\infty\) gives
\[
w(y)=\min_{z\in\partial D}\bigl(w(z)+|y-z|\bigr).
\tag{3}
\]
On a smaller concentric ball all functions of \(y\) under this minimum have Hessian bounded above by the same constant times the identity. Thus \(w\) is semiconcave there: subtract a fixed quadratic and use that the infimum of concave functions is concave. It is in fact locally \(C^{1,1}\) away from \(0\). To see this, mollify on an interior subball. Then \(D^2w_\epsilon\preceq C I\) by semiconcavity and \(\operatorname{tr}D^2w_\epsilon\ge0\) by subharmonicity, so \(D^2w_\epsilon\succeq -(d-1)C I\); the uniform Hessian bounds and convergence give local \(C^{1,1}\). At each \(y\in D\), the minimizing term in (3) touches \(w\) from above. Differentiating at this contact proves \(|\nabla w(y)|=1\).

The integral curves of \(\nabla w\) on \(\mathbb R^d\setminus\{0\}\) are straight unit-speed lines as long as they exist. Indeed along the flow both the path length and the increase of \(w\) equal elapsed time. The globally 1-Lipschitz bound forces the distance between endpoints to equal that path length. Now let
\[
A=\{y\ne0:\nabla w(y)\text{ is not parallel to }y\}.
\]
At each \(y\in A\), the straight flow avoids \(0\) and exists for all real times. For each fixed time \(t\) the flow map \(y'\mapsto y'+t\nabla w(y')\) is locally bi-Lipschitz at \(y\): use local Lipschitz regularity of the vector field and the forward and backward flows in a compact tube away from \(0\). At almost every \(y\in A\), the symmetric Hessian exists as the derivative of \(\nabla w\). If it had an eigenvalue \(\lambda\ne0\), the derivative \(I+tD^2w(y)\) at \(t=-1/\lambda\) would be singular, contrary to the local lower Lipschitz bound. Thus \(D^2w=0\) almost everywhere in the open set \(A\). The locally Lipschitz gradient is constant, say \(a\), on each connected component of \(A\). A component with value \(a\) is contained in \(\mathbb R^d\setminus\mathbb Ra\); all its boundary there would, by continuity, still have gradient \(a\) and lie in \(A\), so it is relatively closed in that complement. The complement is connected for \(d\ge3\), hence if \(A\ne\emptyset\) the gradient is \(a\) there and then everywhere off \(0\) by continuity. This gives \(w(y)=a\cdot y\) with \(|a|=1\).

If \(A=\emptyset\), the gradient is \(\pm y/|y|\). Its sign on the connected punctured space is constant. The negative case \(w=-|y|\) violates subharmonicity. To exclude \(w=|y|\), take a small ball about some \(y_0\ne0\), and
\[
q(y)=|y|-\eta|y-y_0|^2,\qquad \eta>0
\]
very small. Since \(w-q\) has a strict interior minimum, \(v_{R_j}-q\) does also for all sufficiently large \(j\). At its minimum, \(D^2v_{R_j}\succeq D^2q\). In this ball the radial eigenvalue of \(D^2q\) is \(-2\eta\) and the other \(d-1\) eigenvalues are \(|y|^{-1}-2\eta\ge c>0\), where \(c\) can be kept fixed as \(\eta\downarrow0\). By eigenvalue monotonicity and the index-one signature, the single negative eigenvalue of \(D^2v_{R_j}\) is in \([-2\eta,0)\) and the rest are at least \(c\). Its inverse trace is consequently at most \((d-1)/c-1/(2\eta)<0\), contradicting the second identity in (2), preserved under scaling by \(R_j\). We have proved the affine blow-down assertion.

## 3. Topology of a unique saddle

The affine blow-down forces the negative sublevel \(\{v<0\}\) to be path connected. In detail, start with any compact subset \(K\subset\{v<0\}\) and run the normalized descending flow \(-\nabla v/|\nabla v|\) of speed one. Along this flow \(v\) is decreasing. On the sublevel containing all these trajectories, \(|\nabla v|\) has a uniform positive lower bound by the unique critical point and the lower bound at infinity in (1). The trajectories therefore exist for all positive times and after a time uniform on \(K\) stay outside any prescribed large ball: their values go below the minimum of \(v\) on that ball. In particular after such a time they decrease at speed at least \(9/10\). At time \(R_j/2\), their positions \(y\) have \(|y|\le 3R_j/5\) and \(v(y)\le-2R_j/5\), for all large \(j\). The affine blow-down implies \(a\cdot y\le -R_j/3\). The whole convex cap
\[
\{\,|y|\le3R_j/5,\ a\cdot y\le-R_j/3\,\}
\]
lies in \(\{v<0\}\) by the same uniform approximation. For a pair of initial points in the sublevel, their two flow paths and the segment in this cap connect them within the sublevel, as claimed.

On the other hand, this negative sublevel is disconnected for the present \(v\). The following argument gives the requisite global control without a compactness assumption on level strips. By the Morse lemma fix a chart \((z,s)\in\mathbb R^{d-1}\times\mathbb R\) about \(0\) in which \(v=|z|^2-s^2\). Choose a smooth bounded vector field \(X\) equal to the chart field \((\dot z,\dot s)=(-z,s)\) in a small box, and equal to \(-\nabla v\) outside the chart, using a convex combination in between. Then \(Xv<0\) off \(0\). Its flow \(\Psi_t\) exists for all real times by bounded speed. For each fixed \(\epsilon>0\), \(Xv\le-\kappa_\epsilon<0\) on \(\{|y|\ge\epsilon\}\), by the compact annulus and (1). Define the closed set
\[
W=\bigcap_{t\ge0}\{y:v(\Psi_t(y))\ge0\}.
\]
The trajectories from \(W\) converge to \(0\): if they made arbitrarily late visits outside some \(\epsilon\)-ball, bounded speed would force infinitely much time outside the \(\epsilon/2\)-ball and hence unbounded descent. Conversely a trajectory converging to \(0\) stays at nonnegative \(v\), since \(v(\Psi_t(y))\) decreases to \(0\). These descriptions also show \(W\) is invariant under the full flow. Near \(0\), \(W\) is exactly the flat sheet \(s=0\) in the Morse chart. For \(s=0\) the chart flow converges to \(0\); starting in a smaller box with \(s\ne0\), \(s\) grows in magnitude before exit while \(z\) shrinks, so the trajectory reaches \(v<0\) still in the chart. Every other point of \(W\) enters this small chart under the forward flow, so invariance and the diffeomorphism \(\Psi_t\) give a smooth embedded hypersurface structure on all of \(W\), without boundary. It is closed as its defining intersection.

A short segment of the \(s\)-axis crosses \(W\) once transversely at \(0\), and its two endpoints have \(v<0\). If the negative sublevel were path connected, join these endpoints by a path in that sublevel, disjoint from \(W\). Smoothing the join away from \(W\) gives a smooth loop with exactly one transverse crossing. Such a loop cannot occur for a closed embedded hypersurface in \(\mathbb R^d\): extend it to a disk and make the extension transverse to \(W\) relative to its boundary. The inverse image of \(W\) is a compact one-manifold with the boundary intersections as its endpoints, an even number. This contradicts the single crossing. The path-connected negative sublevel from the affine blow-down gives the theorem.
