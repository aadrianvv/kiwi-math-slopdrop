# An absolute breakpoint bound in the triangular one-profile problem

**Uniform strengthening of the finite-breakpoint reduction.** In the setting of [the finite curvature proof](sylvester-radial-extremal-curvature.md), there is an absolute integer \(N\) such that **every** local maximizer has at most \(N\) breakpoints of \(L\) in \((0,1)\). Hence the radial global maximum is already attained among the mixtures of at most \(N+2\) normalized hinges (including the endpoint rays). The constant below is deliberately enormous. This is a fixed-dimensional reduction, not a verification that the maximizing profile is affine, a frustum, or a tetrahedron.

Normalize \(V=1\) by scaling the \(t\)-axis; both relative volume and the local maximizer property are invariant under this rescaling. Use the same notation \(F,\phi,\beta,G,\bar C,\mu\) as in the companion. In particular at the finitely many knots \(a_j\) one has \(G(a_j)=G_0,\ G'(a_j)=0\), and \(-D^2L=\sum_j\mu_j\delta_{a_j}\). Let \(B=[0,1]^2\times[0,6]\) and \(T=\{x,y,t\ge0:x+y+t/2\le1\}\). For every normalized profile,
\[
 T\subset K_L\subset B.
\]
Indeed \(L(0)\ge2\) from \(1=\int qL\le L(0)/2\); concavity gives \(L(q)\ge2(1-q)\), and \(L\le6\) by the hinge representation. The sectional-area-square expression for \(\nabla^2\Phi\) is monotone in \(K\) in the positive-semidefinite order. Thus on \(B\) take fixed constants
\[
 0<m I\preceq\nabla^2\Phi_T(p)\preceq\nabla^2\Phi_{K_L}(p)
 \preceq\nabla^2\Phi_B(p)\preceq H I.
\]
Here \(m>0\) and \(H<\infty\) exist by the companion's Hessian lemma and compactness. Take \(M=7^3\) for the absolute determinant bound on \(B^4\) by Hadamard, since edge lengths are at most \(\sqrt{38}<7\). Define
\[
 \Lambda=13+2H/m+433M/m,\qquad P_0=H(1+\Lambda)+3M.
 \tag{1}
\]
One bound is \(N=4\lfloor 15P_0\Lambda/m\rfloor+9\).

## 1. Quantitative derivative signs at the two ends of each inner gap

List all genuine interior breakpoints \(a_1<\cdots<a_n\); put \(a_0=0,a_{n+1}=1\) solely to index slopes. Write \(-\lambda_j\) for the slope on \((a_j,a_{j+1})\), so \(\lambda_j\ge0\) are nondecreasing and \(\mu_j=\lambda_j-\lambda_{j-1}>0\) at \(a_j\). Consider a gap \([a,b]=[a_j,a_{j+1}]\) with both endpoints **interior** knots; no endpoint moment identity at 0 or 1 is needed. The two support equalities give
\[
 \int_a^b q(\phi(q)-\bar C)\,dq=0,\qquad
 \int_a^b q(b-q)(\phi(q)-\bar C)\,dq=0. \tag{2}
\]
These follow by integrating \(G''=q(\phi-\bar C)\) once and twice, respectively. On the gap the graph path is affine and the point-potential Hessian gives
\[
 \phi''\ge m(1/2+\lambda_j^2)=:D_j
\]
since \(\alpha^2+(1-\alpha)^2\ge1/2\).

Let \(d=b-a\), \(t=(q-a)/d\). The density on \(t\in[0,1]\) proportional to \(q\) is \(1+\theta(2t-1)\) with \(\theta=d/(2a+d)\in[0,1]\). After \(t\mapsto1-t\), the same formula holds with negative \(\theta\); the bound thus applies uniformly even for a formal gap starting at \(a=0\). The two conditions (2) give zero covariance of \(t\) with \(f(t)=\phi(a+dt)-\bar C\). More generally if \(f''\ge d^2D_j\), then \(f(t)-f'(0)t-d^2D_j t^2/2\) is nondecreasing; its covariance with \(t\) is nonnegative, by the two-independent-copies covariance identity. Direct integration yields
\[
 \frac{\operatorname{Cov}(t^2,t)}{\operatorname{Var}(t)}
 =1+\frac{(2/5)\theta}{3-\theta^2}\ \ge\ 4/5
 \qquad(-1\le\theta\le1).
\]
Indeed the variance is \((3-\theta^2)/36\) and the covariance adds \(\theta/90\) to this variance. Apply the covariance inequality to \(f\) and to its reflection. It follows that
\[
 \phi'(a+)\le -(2/5)D_jd,\qquad \phi'(b-)\ge (2/5)D_jd.
\]
At every knot \(a_j\) with \(2\le j\le n-1\), the adjacent gaps exist on both sides and use only interior endpoints in (2). The jump formula gives
\[
 \beta(a_j)\mu_j=\phi'(a_j-)-\phi'(a_j+)
 \ \ge\ (m/5)(a_{j+1}-a_{j-1})>0. \tag{3}
\]
This is the only source of the required positive signs of \(\beta\) at the right endpoints in the steep-tail argument.

## 2. Bounded slope knots have a charging argument

Call a knot moderate when \(\lambda_j\le\Lambda\) (its **right** slope magnitude). These form a prefix, possibly empty. In four consecutive moderate knots take the span \(J\) of length \(\Delta>0\). As in the companion, perturb the masses at just these four positive atoms with a nonzero signed direction annihilating the \(1,a,a^3\) moments; its profile \(u\) is continuous, supported on \(J\), piecewise affine between the chosen knots, has zero volume, and both signs are admissible for small coefficients. Local optimality gives \(F''[u,u]\le0\). On the span, \(\beta\) is \(H(1+\Lambda)\)-Lipschitz because the gradient of \(\Phi\) is \(H\)-Lipschitz on \(B\) and the graph path has speed at most \(1+\Lambda\). If at any selected knot \(\beta>P_0\Delta\), then throughout \(J\), \(\beta>3M\Delta\). The diagonal \(4\int q\beta u^2\) would exceed \(12M\Delta\int q u^2\), which dominates the absolute pair term by \(\int_J q\,dq\le\Delta\). This contradicts the companion second variation inequality. Hence each selected knot satisfies \(\beta\le P_0\Delta\).

A longest of the three internal gaps has length at least \(\Delta/3\), and at least one of its endpoints is a middle knot of the block. This knot has both neighbors in the block. By (3) it has \(\beta(a_j)\mu_j\ge m\Delta/15\), and therefore \(\mu_j\ge m/(15P_0)\). Partition the moderate prefix into disjoint consecutive blocks of four, with at most three leftover knots. The charged atoms are distinct; their total mass is at most \(\Lambda\) by telescoping the slopes up to the last moderate knot. This gives at most \(4\lfloor15P_0\Lambda/m\rfloor+3\) moderate knots.

## 3. The steep tail has at most five knots

Call a nonmoderate knot steep when \(\lambda_{j-1}\ge\Lambda\) (its **left** slope magnitude). Among knots which are neither moderate nor steep, there can only be one with \(\lambda_{j-1}<\Lambda<\lambda_j\), by monotonicity. Suppose there are four steep knots with both adjacent interior knots, so (3) gives \(\beta>0\) at all four. Keep their order, and use the same moment-annihilating perturbation as in §2. Between the selected knots, \(\lambda=-L'\ge\Lambda\) almost everywhere. Also these spans lie in \(q>1/2\): the tangent bound \(L(1)\le L(q)-\lambda(1-q)\) and \(L(q)\le6\) force \(\lambda\le12\) on \(q\le1/2\) and \(\Lambda>12\). Almost everywhere on the spans, differentiating the point-potential mean gives
\[
 \beta'(q)\le H-m\lambda\le -m\Lambda/2.
\]
Here the horizontal direction has norm at most 1, and the vertical direction is \(-\lambda\) times a Hessian entry at least \(m\). The derivative integrates across the finitely many intermediate knots because \(\beta\) is absolutely continuous on these compact subintervals.

Consider one of the three intervals \(I=[l,b]\) between selected knots, of length \(d\), where \(u\) is affine. The right endpoint has \(\beta(b)>0\), so \(\beta(q)\ge (m\Lambda/2)(b-q)\) throughout. Let \(U,W\) be the endpoint values of \(u\) on \(I\). By the same elementary linear-element estimate as in the endpoint proof, with the weight \(1-t\) (swap the endpoint labels),
\[
 \int_I q\beta(q)u(q)^2\,dq
 \ \ge\ (m\Lambda d^2/4)\!\int_0^1(1-t)((1-t)U+tW)^2\,dt
 \ \ge\ m\Lambda d^2(U^2+W^2)/96.
\]
Also \((\int_I q|u|)^2\le d^2(U^2+W^2)/2\). Summing over the three intervals by Cauchy–Schwarz gives
\[
 \left(\int_J q|u|\right)^2
 \le \frac{144}{m\Lambda}\int_J q\beta u^2.
\]
The bound on the pair term is then strictly below the diagonal contribution, by \(\Lambda>432M/m\), contrary to local maximality. Thus there are at most three steep knots eligible for (3), and at most two other steep knots (the very first/last interior knots). Combining §2 with the at most five steep knots and one transition gives the stated \(N\).

## 4. Optional numerical choices for the absolute constants

Let \(\sigma\) be probability on the unit sphere; in the affine Blaschke–Petkantschin expression of the companion, \(c=8\pi\) by Eq. (12) in [Litvak–Zaporozhets](https://arxiv.org/abs/2007.06743): \(b_{3,2}=2\pi\), the multiplier is \(2!b_{3,2}=4\pi\), and the determinant is twice base area times height. The plane measure \(d\sigma(e)\,ds\) counts the invariant unoriented measure with this normalization (unit ball intersection has measure \(2\)); using the sphere and signed distance has no extra factor under probability \(\sigma\). A section of \(B\) has plane area at most \(49\pi\), since \(B\) lies in a radius 7 ball. Therefore \(H=16\pi(49\pi)^5\) is valid.

The tetrahedron \(T\) contains the radius \(1/4\) ball about \(o=(1/4,1/4,1/4)\). For \(p\in B\), \(|p-o|\le7\), so every normal in a belt of half-height \(\delta=1/56\) about the great circle perpendicular to \(p-o\) yields a section through \(p\) containing a plane disk of radius at least \(1/8\). If \(p=o\), choose any great circle. For a unit disk the squared-area weight of triples is at least \(\kappa=(\pi/1024)^3/64\): restrict the three points to radius \(1/32\) disks about \((-1/2,0),(1/2,0),(0,1/2)\). The determinant of the two edge vectors differs from \(1/2\) by at most \(33/256\), so their triangle area is at least \(1/8\). The weight in a disk of radius \(1/8\) is thus at least \(8^{-10}\kappa\). The minimum eigenvalue of \(\int_{\mathrm{belt}} ee^{\mathsf T}\,d\sigma\) is \(\delta^3/3\) (the two others are \(\delta/2-\delta^3/6\)). Hence \(m=16\pi\,8^{-10}\kappa\,\delta^3/3>0\) is valid. These bounds are not intended for practical numerical optimization.
