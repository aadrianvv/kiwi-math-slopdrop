# Burdzy–Kendall shy couplings need not admit a rigid companion

**Theorem.** There is a bounded connected open set \(D\subset\mathbb R^3\) and a coupling of two reflected Brownian motions in \(D\), starting at distinct deterministic interior points, such that their Euclidean distance is always at least \(2\) almost surely. But for this same \(D\), if two reflected Brownian motions satisfy \(Y_t=f(X_t)\) for all \(t\ge0\) almost surely, with a deterministic Borel map \(f\), they coincide almost surely and are not shy.

Here “reflected Brownian motion in \(D\)” on an arbitrary bounded domain is exactly the convention of [Burdzy–Chen, *Discrete approximations to reflected Brownian motion*, Ann. Probab. 36 (2008), PDF p.5](https://arxiv.org/pdf/math/0611114#page=5): the continuous Euclidean projection of the canonical Neumann diffusion of \((\frac12\int_D|\nabla u|^2,H^1(D))\) on the abstract closure. The authors expressly call the projection reflected Brownian motion in \(D\), and note that the Euclidean projection across an internal slit need not be strong Markov on the unsplit closure. The example has an internal screen. It does **not** settle a separate Lipschitz/smooth-domain version or a version imposing the strong Markov property on the unsplit Euclidean closure. The lifted processes are canonical strong Markov diffusions, and the coupling below is Markov on the Euclidean pair at deterministic times.

**Exact question and prior.** [Burdzy, *My favorite open problems*, §7, pp.3–4](https://sites.math.washington.edu/~burdzy/open.pdf#page=3), and [the author’s current §7](https://sites.math.washington.edu/~burdzy/open_mathjax.php), explicitly assume only a bounded connected open Euclidean set and ask whether existence of a shy coupling implies existence of a deterministic-companion shy coupling. The author cites the graph example of [Benjamini–Burdzy–Chen, Example 3.9](https://doi.org/10.1007/s00440-006-0008-3); its state space is not a Euclidean domain. Their Example 4.4 gives the usual antipodal annulus coupling. [Bramson–Burdzy–Kendall §5.3, Conjecture 2 and discussion](https://arxiv.org/pdf/1007.3199#page=40) contrast examples on graphs and symmetry-produced examples in Euclidean domains; the annulus-product idea there keeps a deterministic symmetry of its domain. The new mechanism is a genuine Neumann screen preserving the horizontal factor as a Brownian factor while killing every deterministic companion. A targeted search by question, screen/slit, and rigidity did not locate this Euclidean counterexample.

## 1. A screen that does not change the horizontal dynamics

Let \(A=\{h\in\mathbb R^2:1<|h|<2\}\), \(I=(-1,2)\). Let \(K\Subset A\) be two closed disjoint disks with different radii and center vectors not collinear with the origin, and \(K\cap(-K)=\varnothing\); e.g. centers \((3/2,0),(3/2,1/4)\), radii \(1/40,1/50\). Set
\[
D=(A\times I)\setminus(K\times\{0\}).
\]
It is open, bounded, connected, and its Lebesgue measure and closure are those of the unscreened product (up to null sets for the former). To see connectedness, first leave the exceptional height \(0\) vertically when necessary, move horizontally at nonzero height to \(h_0\in A\setminus K\), and there move between positive and negative heights.

For the coupling use the bounded connected open auxiliary set in \(\mathbb R^4\)
\[
G=\{(h,z_1,z_2)\in A\times I^2:
 (h,z_1)\in D,\ (-h,z_2)\in D\}.
\]
It is connected by the same argument with a fixed \(h_0\notin K\cup(-K)\), and off the two null slices it is the full product. Define \(q_1(h,z_1,z_2)=(h,z_1)\), \(q_2(h,z_1,z_2)=(-h,z_2)\). The Euclidean projections are taken on continuous coordinate paths of the canonical RBM in \(G\).

Write \(\mu_D,\mu_G\) for normalized volume, and \(P_t^D,P_t^G\) for their Neumann semigroups. For \(i=1,2\), pullback \(J_if=f\circ q_i\) is an \(L^2\) isometry. For \(i=1\) and \(v\in H^1(G)\), a.e. \(z_2\ne0\) gives the full \(D\) as a slice; restriction is in \(H^1(D)\) with the corresponding weak derivatives, by the product Sobolev slicing theorem separately on \(z_2<0\) and \(z_2>0\). Thus \(J_1^*v\), the average over \(z_2\), belongs to \(H^1(D)\), with derivatives given by these averages. Conversely \(J_1 f\in H^1(G)\) for \(f\in H^1(D)\) by restriction from \(D\times I\). Hence
\[
\mathcal E_G(J_1 f,v)=\mathcal E_D(f,J_1^*v).
\]
The same calculation for \(i=2\) averages over \(z_1\) after the orthogonal change \(h\mapsto-h\). The equality of forms on test \(v\) and uniqueness for the variational resolvent give \(P_t^GJ_i=J_iP_t^D\). In particular these equalities are for the full Sobolev \(H^1\) space, not a smooth-core assertion that would make a screen invisible.

Start the process \(Z\) on \(G\) with \(\mu_G\). The semigroup intertwinements and the Markov property give exactly the reflected-Brownian path laws for \(X=q_1(Z),Y=q_2(Z)\), with their respective stationary marginals. They likewise do so for \(\mu_G\)-almost every deterministic \(Z_0\): for each finite rational-time cylinder and a countable generating class, iterate the same kernels from \(Z_0\) and discard the null exceptional set in the \(L^2\) identities; then use continuity of the projected paths. Fix such a deterministic interior start. At all times its horizontal coordinate \(H_t\) lies in \(\overline A\), so
\[
 |X_t-Y_t|\ge|H_t-(-H_t)|=2|H_t|\ge2.
\]
This construction does not rely on switching independently sampled paths at random times or on an assertion about whether reflected motion hits a screen edge. The pair is a one-to-one image of the joint Euclidean Markov coordinates; at each deterministic time the positions are in the interior almost surely. The canonical strong Markov process is on the abstract closure, not on a Euclidean state with two faces identified.

## 2. Deterministic companions of a Neumann diffusion preserve its form

Here is the rigidity argument for a bounded connected domain, using the preceding canonical convention, including the domain \(D\) at issue. Its Neumann semigroup \(P_t\) is self-adjoint on \(L^2(\mu)\); it preserves normalized volume \(\mu\). The only functions of zero energy in \(H^1(D)\) are constants since \(D\) is connected. The spectral theorem therefore gives convergence of \(P_t g\) to \(\int g\,d\mu\) in \(L^2\), hence in \(L^1\) for each \(g\in L^1\) by contraction and density.

For any interior start, at any strictly positive deterministic time \(t\) the law is absolutely continuous with respect to volume. Indeed follow ordinary Brownian motion until exit from a ball centered at the start and compactly inside \(D\). On survival to \(\delta\in(0,t)\) the law at \(\delta\) has a density, which remains a density under the Neumann semigroup; the exceptional mass is at most the probability of exiting the ball by \(\delta\), tending to zero as \(\delta\downarrow0\). The Brownian interior description and deterministic-time Markov property are precisely those of the standard process above. More generally, if starting at an admissible boundary state of that process, zero time spent on the boundary gives some deterministic shift at which the unshifted process is in the interior almost surely; apply this reasoning after the shift. Thus both marginals of an arbitrary proposed deterministic companion converge in total variation to \(\mu\). For each \(s>0\), their two-time laws at \((t,t+s)\) converge in total variation to the stationary two-time law, since appending a fixed transition kernel contracts total variation.

Suppose \(Y_t=f(X_t)\) for all \(t\) almost surely for a Borel map \(f\). Restrict it to \(D\) at the positive observation times below.

Marginal and two-time convergence, applied to this exact graph relation, give \(f_*\mu=\mu\) and, with \(Ug=g\circ f\),
\[
 U^*P_sU=P_s,\qquad s>0.
\]
In fact for bounded \(g,h\), the stationary limit of \(\mathbb E[g(Y_t)h(Y_{t+s})]\) is both \(\langle g,P_s h\rangle\) and \(\langle Ug,P_sUh\rangle\). No co-adaptedness or joint Markov assumption on this proposed coupling is used. Since \(U\) is an isometry, \(UU^*\) is the projection onto its range. The equality at \(s\) and \(2s\), using self-adjointness, implies
\[
 U^*P_s(I-UU^*)P_sU
  =P_{2s}-P_s^2=0.
\]
The left side is a squared norm on each vector. Hence \((I-UU^*)P_sU=0\), and \(P_sU=UP_s\). In particular \(U\) maps \(H^1(D)\) into itself and preserves its energy, by \(\mathcal E(g,g)=\lim_{s\downarrow0}s^{-1}\langle g,(1-P_s)g\rangle\). It also commutes with the generator and each generator power on its corresponding domain.

## 3. The composition map agrees a.e. with a Euclidean rigid motion

For \(g\in C_c^\infty(D)\), all integer powers of the Neumann generator applied to \(g\) remain smooth with compact support, and the generator is \(\frac12\Delta\) on these functions. It follows that \(Ug\) is in the domain of all powers and smooth in the interior by local elliptic regularity. Its distributional generator identity in \(D\) is \(\Delta (Ug)=U(\Delta g)\).

Choose countably many \(0\le \chi\le1\) in \(C_c^\infty(D)\), each supported in a relatively compact ball, with their sets \(\{\chi=1\}\) covering \(D\). Each \(V_\chi=\{U\chi>1/2\}\) is open, and their union has full measure. On \(V_\chi\), the \(j\)th coordinate of \(f\) agrees a.e. with the smooth function \(U(y_j\chi)/(U\chi)\); the resulting smooth map takes values in the closed ball containing \(\operatorname{supp}\chi\), a subset of \(D\). On this open set the Laplacian identity for linear and quadratic test functions localized near the image gives
\[
 \Delta f_j=0,\qquad \nabla f_j\cdot\nabla f_k=\delta_{jk}
\]
on the smooth representative, by the chain rule. The identities hold for almost every point of \(D\). Also \(f_j\in H^1(D)\) globally since the target coordinate \(y_j\) is in \(H^1(D)\) and \(U\) preserves the form domain. Thus the weak Jacobian has Euclidean operator norm \(1\) almost everywhere, and \(f\) has a continuous representative \(F\) that is 1-Lipschitz on every relatively compact Euclidean ball in \(D\) (for example extend the mollification argument on interior balls to the closure). It agrees with \(f\) a.e. and takes values in \(\overline D\).

For any closed ball \(\overline B(x,r)\) compactly contained in \(D\), \(F(\overline B(x,r))\subset\overline B(F(x),r)\). Compactness and \(f_*\mu=\mu\) give
\[
 |F(\overline B(x,r))\cap D|
 = |\{z\in D:f(z)\in F(\overline B(x,r))\}|
 \ge |\overline B(x,r)|.
\]
So there is equality, and the compact image fills the entire closed ball of radius \(r\), since any missing point would leave a relative open set of positive volume. Moreover the preimage of that image agrees a.e. with the original ball. Apply this to closed balls at two nearby interior points \(x,x'\), each of radius \(|x-x'|/2\). They overlap only on a null set; their images therefore have disjoint interiors, since any overlap of positive volume would by pushforward have a common preimage of positive volume. Hence \(|F(x)-F(x')|\ge|x-x'|\), with the reverse inequality from the local Lipschitz property. Every point of \(D\) thus has a neighborhood on which \(F\) preserves every distance. On a small open ball such a map is the restriction of a Euclidean rigid motion (distances to \(d+1\) affinely independent points determine the map); overlaps and connectedness give a single rigid motion on \(D\).

## 4. The screen is detected by the Neumann form

Since the support of \(\mu_D\) is \(\overline A\times[-1,2]\), the rigid motion from §3 must preserve this compact product. Its centroid is \((0,0,1/2)\), and its covariance has horizontal eigenvalue \(5/4\) and vertical eigenvalue \(3/4\). Consequently it has the form \((h,z)\mapsto (Qh,z)\) or \((Qh,1-z)\) with \(Q\in O(2)\).

It must preserve the screen, not merely preserve volume. Otherwise its inverse image of the relative interior of the screen contains a small flat disk lying in \(D\): this is immediate for the vertical flip (height \(1\)); at unchanged height, \(Q^{-1}K\ne K\) implies the relative interior of \(Q^{-1}K\) is not contained in \(K\). For the latter, inclusion of the interiors would imply inclusion of the closed disks by closure, and equality by equal area and the fact both are closures of interiors. Choose a smaller test disk in the original screen whose inverse image lies in \(D\), and choose a smooth bump supported in a cylinder about that disk, vanishing before any lateral edge of the disk. Multiply the bump by \(\mathbf 1_{\{z>0\}}\). This is an \(H^1(D)\) function: its only jump lies strictly inside the removed screen, while it is smooth on the rest of \(D\) and its classical gradients there are bounded. Under composition with \(F\), it would have a nonzero jump across an interior flat disk of \(D\), violating \(H^1_{\rm loc}(D)\), e.g. by one-dimensional Sobolev absolute continuity on almost every transverse line. This contradicts the form preservation in §2.

Thus the flip is impossible and \(QK=K\). The disjoint disks have unequal radii, so \(Q\) fixes each center, which are linearly independent. Therefore \(F\) is the identity. Since the marginal laws are absolutely continuous at all sufficiently late deterministic times, every deterministic companion agrees at those times almost surely; by continuity (or just coincidence at a single such time) it cannot be shy. In fact the absolute-continuity argument and continuity also give coincidence throughout from an interior start (and after any admissible starting state by taking the deterministic shift arbitrarily close to zero). This proves the asserted negative answer under the reference’s precise arbitrary-domain convention.
