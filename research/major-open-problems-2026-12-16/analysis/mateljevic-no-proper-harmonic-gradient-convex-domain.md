# The harmonic-gradient obstruction for arbitrary positively curved source bodies

*December 18, 2026. Optional companion to “No harmonic gradient homeomorphism from the three-ball onto all of space.” This proves a broader source-domain statement, not a result on coordinatewise harmonic maps.*

**Theorem.** Let \(\Omega\subset\mathbb R^3\) be a bounded convex domain with \(C^2\) boundary of everywhere positive principal curvatures. No harmonic potential \(U\) on \(\Omega\) has gradient a homeomorphism onto \(\mathbb R^3\). The same assertion holds in every \(d\ge3\) for a harmonic gradient diffeomorphism whose Hessian has one eigenvalue of one sign and all others of the other sign. The original [Mateljević question](https://www.researchgate.net/post/Is-there-a-univalent-harmonic-gradient-mapping-of-the-unit-ball-in-mathbbR3-onto-the-hole-space-mathbbR3) specifies the ball; the proof here replaces its Euclidean blow-down by an anisotropic one. We make no claim for nonsmooth, nonconvex or zero-curvature source boundaries.

Translate the source so \(0\in\Omega\), replace \(U\) by its negative if necessary to give one negative Hessian eigenvalue, and subtract the image of \(0\) from the gradient. In dimension three [Lewy's theorem](https://annals.math.princeton.edu/1968/88-3/p06) makes the supposed homeomorphism a diffeomorphism, with the asserted signature up to sign. As in the ball proof, the inverse is the gradient of a smooth Legendre function \(v\) on \(\mathbb R^d\), with \(v(0)=0\), unique index-one critical point \(0\), and
\[
\nabla v(\mathbb R^d)=\Omega,\qquad
\operatorname{dist}(\nabla v(y),\partial\Omega)\to0\ \text{uniformly at infinity},
\qquad
\Delta v>0,\quad \operatorname{tr}[(D^2v)^{-1}]=0.
\tag{1}
\]
The distance assertion follows by taking the compact forward gradient image of \(\{p\in\Omega:\operatorname{dist}(p,\partial\Omega)\ge\epsilon\}\); the last identities follow by inverting the eigenvalues of the trace-zero Hessian of \(U\).

Put \(K=\overline\Omega\), with support function \(h(x)=\max_{q\in K}q\cdot x\), and choose \(\rho>0\) with \(B_\rho\subset\Omega\). The support function is \(C^2\) away from \(0\), and its Hessian is positive definite on \(x^\perp\) with radial kernel. Indeed the boundary Gauss map \(N\) is a \(C^1\) diffeomorphism onto the sphere by convexity, positive principal curvatures and the inverse function theorem. At \(x\ne0\), \(\nabla h(x)=N^{-1}(x/|x|)\); differentiating tangentially gives \(|x|^{-1}\) times the inverse positive-definite shape operator. These facts use the stated positive curvature, not only strict convexity.

The blowdowns \(v_R(x)=v(Rx)/R\) converge along a sequence \(R_j\to\infty\) locally uniformly to a subharmonic \(w\), since they vanish at \(0\) and their gradients are bounded by \(\max_{q\in K}|q|\). Their more precise Lipschitz estimate passes to the limit:
\[
w(x)-w(z)\le h(x-z).
\tag{2}
\]
This follows by integrating the gradients in \(K\) along the segment. On a fixed ball \(D\) away from \(0\) the gradients \(p_R=\nabla v_R\) lie uniformly in a thin inner tubular collar of \(\partial K\) by (1). Write \(q_R\) for the nearest boundary point, \(\epsilon_R=\sup_D|q_R-p_R|\to0\), \(e_R=N(q_R)\). Then \(p_R\cdot e_R=h(e_R)-|q_R-p_R|\ge\rho-\epsilon_R\). Descending along the unit-speed direction \(-e_R\) exits \(D\) in a uniformly bounded time \(T\), since \(v_R\) drops at speed at least \(\rho/2\) there. If \(z\) is the exit point from \(x\), subadditivity and homogeneity of \(h\) show
\[
v_R(x)-v_R(z)=\int_0^T p_R\cdot e_R\,dt
\ge \int_0^T h(e_R)\,dt-\epsilon_RT\ge h(x-z)-\epsilon_RT .
\]
The normal and nearest-point maps in a small tubular collar are locally Lipschitz by the \(C^2\) assumption, so this use of the flow is legitimate. The bound (2) in the opposite direction gives
\[
 w(x)=\min_{z\in\partial D}\{w(z)+h(x-z)\}\quad(x\in D).
\tag{3}
\]
On a smaller ball the functions under the minimum have uniformly upper-bounded Hessian. Thus \(w\) is semiconcave locally away from \(0\); mollifying and using \(\Delta w\ge0\) gives uniform two-sided Hessian bounds locally, hence \(w\in C^{1,1}_{\rm loc}\) there, just as in the ball case. Each minimizing translate of \(h\) touches from above, so \(p=\nabla w\in\partial K\).

Set \(e(x)=N(p(x))\), a locally Lipschitz unit field off \(0\). Its positive-time flow is straight as long as it exists. In fact along any segment of flow,
\[
w(x_t)-w(x_s)=\int_s^t h(e(x_r))\,dr
\ \le\ h(x_t-x_s)\ \le\ \int_s^t h(e(x_r))\,dr,
\]
where the first inequality is (2). Equality means any support point of \(K\) in the nonzero direction \(x_t-x_s\) is simultaneously a support point for all \(e(x_r)\): integrate the continuous nonnegative deficit from that support point. The unique normal there forces \(e(x_r)\) to be constant. Thus the same holds for time intervals in either direction.

On the open set \(A=\{x\ne0:e(x)\not\parallel x\}\), the full straight flow line avoids \(0\). At almost every \(x\in A\), the symmetric Hessian \(H=D^2w(x)\) has image in \(e^\perp\), since the differentiated gradient takes values on \(\partial K\). In particular \(He=0\). The derivative \(De=dN_p H\) annihilates \(e\) and on \(e^\perp\) is the product of the positive definite shape operator and the symmetric tangential Hessian. Thus it is similar there to a symmetric matrix. For each real time \(t\), \(x\mapsto x+t e(x)\) is locally bi-Lipschitz along this line by its local forward and inverse flows in a compact tube away from \(0\). A nonzero real eigenvalue of \(De\) would make one of its derivatives \(I+tDe(x)\) singular for a suitable real \(t\), a contradiction. Consequently \(H=0\) almost everywhere on \(A\). Each component has constant gradient \(q\) and normal \(e=N(q)\), and is relatively closed as well as open in the connected complement of the line \(\mathbb R e\), by continuity (a limit point off that line is still in \(A\)). Therefore, if \(A\) is nonempty, \(w=a\cdot x\) globally with \(a\in\partial K\).

If \(A\) is empty, continuity makes \(e(x)=x/|x|\) everywhere off \(0\), or everywhere its negative. Hence \(w=h\) or \(w=-h(-\cdot)\), respectively, by uniqueness of the support point for the given normal and \(w(0)=0\). The negative sign contradicts subharmonicity because \(h\) has strictly positive tangential Hessian. The positive sign is excluded by touching \(v_{R_j}\) from below with \(h(x)-\delta|x-x_0|^2\) on a small ball about \(x_0\ne0\), exactly as for the positive Euclidean cone: at the interior minimum the one negative Hessian eigenvalue is no smaller than \(-2\delta\), while the others are bounded below by a fixed \(c>0\). For small \(\delta\) the inverse trace is \(<0\), contradicting (1) after rescaling. Thus an affine blowdown always exists.

The topological conclusion is the same as in the ball proof, and needs only a positive gradient-norm lower bound at infinity, available from \(B_\rho\subset\Omega\) and (1). For explicit constants, the Euclidean normalized descending flow decreases \(v\) at rate at least \(\rho/2\) after a bounded initial time for starting points in any compact subset of \(\{v<0\}\). At time \(R_j/2\) it sends those points into the convex cap \(\{|y|\le3R_j/5,\ a\cdot y\le-\rho R_j/8\}\), entirely negative by the affine blowdown. So the negative sublevel is path connected. But in an index-one Morse chart, use \((\dot z,\dot s)=(-z,s)\) for \(v=|z|^2-s^2\), patched to the ordinary descending gradient outside the chart. This is a complete bounded smooth descending field, with uniform strict descent outside every neighborhood of its only critical point. The closed set of trajectories that never hit \(\{v<0\}\) is its stable set of \(0\), which is the flat sheet \(s=0\) in a smaller chart and hence by invariance is a closed smooth embedded hypersurface globally. A small \(s\)-axis segment crosses it once and has two negative endpoints. Joining the endpoints in the negative sublevel would give a loop meeting the hypersurface transversely once, impossible by mod-two disk intersection. This proves the extension.
