# Exact three-arc minimizers for all sufficiently large even \(k\)

**Theorem.** For all sufficiently large even integers \(k\), the answer to [Ou–Pan's constant \(k\)-width area question, 2010, p. 399](https://msp.org/pjm/2010/248-2/pjm-v248-n2-p08-p.pdf#page=8) is the three-arc body of the companion, uniquely up to isometry. At constant \(k\)-width \(\Lambda\) the minimum is
\[
 \Lambda^2\left[b-\sin b\,\sqrt{1-\tfrac14\sin^2 b}\right],
 \qquad b=\pi/k .
\]
In fact the competitor minimizes area under the broader antipodal bound \(\rho(\theta)+\rho(\theta+\pi)\le1\) and fixed perimeter \(\ell\), for every sufficiently small positive real \(\ell\); here (after scaling \(\Lambda=1\)) take \(b=\ell/2\). The odd angles and the \(k=2\) case are separate. No explicit cutoff or exact claim for the other finite even \(k\) is made.

We use only the cap asymptotic and its unique thin limit from the companion (not any finite even extremum). A minimum under the cap exists by the same compactness argument. Suppose \(\ell\downarrow0\) along a sequence with a minimizer not of the stated form. Align each diameter from \((0,0)\) to \((D,0)\), and let \(Q_\ell\) be the body after dividing the two coordinates by \(\ell,\ell^2\), respectively. After subsequence and optional reflection, the companion gives \(Q_\ell\to Q\), \(D/\ell\to1/2\), with upper graph of \(Q\) having the central slope interval \([-1/4,1/4]\) and its lower graph having the two outer quarters of \([-1/2,1/2]\). The corresponding slope distributions for \(Q_\ell\) converge weakly, as shown there.

## 1. Linear minimization and its multipliers

For each fixed minimizer let \(h\) be its unscaled support function. On the convex set of admissible curvature densities the first variation of area under a change \(\rho\mapsto\rho+\varepsilon\,\delta\rho\) is \(\int h\,\delta\rho\) (the symmetry of mixed area, or invert \(1+\partial_\theta^2\) on the zero-first-moment subspace). Thus the chosen \(\rho\) also minimizes the *linear* functional \(\int h\rho\) among those densities with total mass \(\ell\) and first moment \(\int u\rho=0\).

There is a multiplier \(\lambda\in\mathbb R\) for mass and \(c\in\mathbb R^2\) for that moment such that \(\rho\) minimizes \(\int(h(u)-\lambda-c\cdot u)\rho(u)\) subject merely to the antipodal cap and nonnegativity. To verify the multiplier condition, the finite-dimensional value function of the linear objective versus the three constraint values is convex (and attained on the weak-star compact cap class). The target \((\ell,0,0)\) is interior to its domain: the constant density \(\ell/(2\pi)\) has strict positivity and strict antipodal slack for \(0<\ell<\pi\), and adding a small real linear combination of \(1,\cos\theta,\sin\theta\) gives a neighborhood of the three target values. These functions give three independent moment increments. The finite convex value function has a supporting subgradient at this interior point, giving the asserted multipliers.

For almost every antipodal pair \(u,-u\), the mass cap is exactly a simplex of three choices (inactive, at \(u\), or at \(-u\)). Any optimum uses only choices with minimum cost among \(0,h(u)-\lambda-c\cdot u,h(-u)-\lambda+c\cdot u\). Indeed one can measurably choose a minimizing label at each point, and the integral of a positive discrepancy is incompatible with optimality. Strict unique choices therefore have \(\rho\) one or zero exactly as indicated.

## 2. Bounded and identified scaled dual variables

Parametrize upper normals \(u=(\ell s,1)/\sqrt{1+\ell^2s^2}\), and lower normals by \(-u\); the slope \(s\) is the negative rescaled derivative of the appropriate graph. Set \(A_\ell=c_x/\ell,\ B_\ell=c_y/\ell^2,\ C_\ell=\lambda/\ell^2\). Multiplying costs by \(\sqrt{1+\ell^2s^2}/\ell^2\) leaves signs/ties unchanged, and the two active costs become
\[
 q_\pm^\ell(s)=h_{Q_\ell}(\pm(s,1))\mp(A_\ell s+B_\ell)-C_\ell\sqrt{1+\ell^2s^2}.
 \tag{1}
\]
Choose fixed small slope intervals near \(-3/8,0,3/8\). The corresponding weak limiting slope measures have positive lower-label mass in the two outer intervals and positive upper-label mass in the middle interval, so each interval contains points where the appropriate inequality \(q_{\rm chosen}^\ell\le q_{\rm other}^\ell\) holds. The difference of the support functions in (1) is uniformly bounded there. At the two outer points \(A_\ell s+B_\ell\) is bounded above, and at the middle point it is bounded below. Subtracting the middle from both outer inequalities and using the separated intervals bounds \(A_\ell\) on both sides; then \(B_\ell\) is also bounded. At a middle active point \(q_+^\ell\le0\) bounds \(C_\ell\) below. If \(C_\ell\to+\infty\), on a fixed slope interval outside \([-1/2,1/2]\) both costs would be negative uniformly by these bounds. The cap would have to be saturated there, giving combined slope density \((1+\ell^2s^2)^{-3/2}\) in that interval by the companion's Jacobian, contradicting the zero limiting measure there. Thus all three scaled multipliers are bounded.

Take a limit \((A,B,C)\). Locally uniformly in \(s\) the costs converge. In each open interval of limiting occupation the limit cost of that label is at most zero and at most the opposing cost: a strict violation at any point would give an open interval where the label is not occupied before the limit, contradicting the positive limiting density. In the two open intervals outside \([-1/2,1/2]\) both limit costs are nonnegative, since a strictly negative cost would force saturation on an open interval. By continuity the lower-label cost is zero at \(s=\pm1/2\), and the labels tie at \(s=\pm1/4\). From the explicit graphs of \(Q\),
\[
 h_Q(-(\tfrac12,1))=0,\quad h_Q(-(-\tfrac12,1))=\tfrac14,\quad
 h_Q((\tfrac14,1))=\tfrac18,\quad h_Q(-(\tfrac14,1))=\tfrac1{32}.
\]
The two outer equations give \(A=1/4,\ B-C=-1/8\); the inner tie gives \(B=-1/64,\ C=7/64\). All subsequential multiplier limits are therefore this triple.

## 3. Simple switching and exact closure of the arcs

The limit costs are even functions of \(s\). In terms of \(z=|s|\), direct support maximization on the two parabolic graphs yields
\[
 q_+(s)=
 \begin{cases}
 z^2/2-1/16,&z\le1/4,\\
 z/4-3/32,&z\ge1/4,
 \end{cases}
 \quad
 q_-(s)=
 \begin{cases}
 -1/32,&z\le1/4,\\
 z(z-1/2)/2,&1/4\le z\le1/2,\\
 z/4-1/8,&z\ge1/2.
 \end{cases}
 \tag{2}
\]
In particular the unique optimal label is inactivity for \(z>1/2\), the lower label for \(1/4<z<1/2\), and the upper label for \(z<1/4\). At the two outer switches the competing upper cost is strictly positive and the lower cost has nonzero derivative. At the two inner ties both active costs are strictly negative and their difference has nonzero derivative.

All these switches persist uniquely, with no others. Indeed the limit shape \(Q\) is strictly convex, as is \(Q_\ell\) (an absolutely continuous normal measure excludes segments), and each of the support functions \(s\mapsto h_{Q_\ell}(\pm(s,1))\) converges in \(C^1\) on every compact \(s\)-interval: its derivative is the signed horizontal coordinate of the unique support point, and Hausdorff compactness and limit uniqueness give uniform convergence of those support points on any compact set of normals. Thus near each simple switch in (2), strict monotonicity and change of sign yield exactly one switch of the same kind for (1); away from those neighborhoods the winning label has a uniform strict margin on compact sets. For slopes outside a sufficiently large fixed compact interval, the diameter endpoints give the lower bounds \(h_{Q_\ell}(\pm(s,1))\ge\max(0,\pm(D/\ell)s)\). Since \(A_\ell\to1/4\) and \(D/\ell\to1/2\), both active costs in (1) are at least \(c_0|s|-C_0-|C_\ell|\sqrt{1+\ell^2s^2}>0\) there, for a sufficiently large fixed interval and all sufficiently small \(\ell\). This handles the whole projective circle; the exact horizontal normals have zero angular measure.

Consequently the projective angular active set is a single interval, with label pattern lower/upper/lower (traversed in either direction). It has angular length \(\ell\), since exactly one antipodal label is chosen at every active angle and the mass is \(\ell\). Rotate the midpoint of this active interval to zero and denote it \([-b,b]\), \(b=\ell/2\), in the corresponding angular lift. The middle subinterval \(I\) uses the opposite orientation from the two ends. Vector closure is exactly
\[
 2\int_I e^{it}dt=\int_{-b}^{b}e^{it}dt=2\sin b.
\]
Thus \(I=[-a,a]\) is centered (its angle midpoint must have the direction of the positive real resultant), and \(\sin a=\tfrac12\sin b\). This is exactly the density (1) of the companion, determining the body up to isometry by its surface-area measure. We have contradicted a noncongruent minimizing sequence as \(\ell\downarrow0\), proving the claim in the larger cap class. For even \(k\) with \(\ell=2\pi/k\), that same body has constant \(k\)-width, so the sharp cap minimum and the requested one coincide. Its area is given by the companion's three circular-cap calculation.
