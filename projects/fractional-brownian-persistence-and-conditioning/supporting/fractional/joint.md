# The height and time of the maximum

Use the notation of [the maximum-time proof](../../p4e-arcsine-laws.md#1-the-time-of-the-maximum), so $M$ is the time of the maximum. Let $S=\max B$ on $[0,1]$ and $S_n$ its grid counterpart. Put
$$
      U=S/M^H,\qquad V=(S-B(1))/(1-M)^H
$$
and similarly $U_n,V_n$ using $S_n,M_n/n$ on the event that the maximizing grid point is interior.

The conditional law $\nu_x$ of $(U,V)$ given $M=x$ has an exact spectral formula. For $0<x\le1/2$ set $r=\log((1-x)/x)$. Use the stationary two-sided state with outputs $Y_-,Y_+$ from [the bilateral proof](../../p4f-two-sided-survival.md), and define
$$
 \nu_x(F)=\frac{e^{ar}}{J(r)}\,
 \mathbf E_\mu\!\left[
    g(Z(0))\mathbf1_{\{Y_+\le0\ \text{on }[0,r]\}}\,
    F(-Y_-(0),-Y_+(r))\right],\qquad a=1-H .
$$
Here $Z$ denotes the state. For $1/2<x<1$ interchange the two arguments in $\nu_{1-x}$. These laws have strictly positive continuous densities $h_x$ on the open quadrant. The first marginal density $h_x^1$ gives the joint density of $M,S$,
$$
             f_{M,S}(x,m)=f_M(x)x^{-H}h_x^1(m/x^H),\qquad 0<x<1,\quad m>0 .
$$
This concerns the same pair as the perturbative calculation of [Delorme and Wiese, pp. 9–10](https://arxiv.org/abs/1603.00651). Retaining both variables also gives the joint law with the final height.

In fact if $x=k/n$, $l=\min(k,n-k)\to\infty$ then
$$
 \left\|\mathcal L((U_n,V_n)\mid M_n=k)-\nu_x\right\|_{\rm TV}
        = O(l^{-\delta})
$$
for some $\delta>0$ uniformly in $k,n$. The densities converge with a power saving locally uniformly on the open quadrant, also for the first marginal on the positive half-line.

**Proof.** For $k\le n/2$, the shift to increments about the maximizing grid point gives the two variables exactly as $-Y_-(0),-Y_+(r)$ after moving the cut at $\log k$ to zero in log time. Insert any measurable $|F|\le1$ of these two outputs into the multiplication of [the two estimates (5)](../../p4e-arcsine-laws.md). The first estimate still applies because the remaining conditional expectation with insertion, normalized by $e^{ar}$, is bounded in absolute value by the old test $e^{ar}v(\log k,r)$, bounded in $L^2$. The error in replacing that test with its continuous version **with the same insertion** is bounded pointwise by $e^{ar}(v(\log k,r)-L_r1)$, since continuous survival implies grid survival. The second estimate therefore applies unchanged. Divide by the result without insertion, using $\inf J>0$. The other half follows from reversal and sign symmetry, replacing $B(t)$ by $B(1-t)-B(1)$.

For $r>0$ the joint endpoint law on the surviving domain has strictly positive density there by the killed-kernel argument. Hence $\nu_x$ is equivalent to Lebesgue measure on the open quadrant, using the nondegenerate Gaussian output pair at each time. This also holds at $r=0$ directly by positivity of $g$ on the double survival domain. The common density $g$ is symmetric in the two outputs by uniqueness of the principal left eigenfunction and the state symmetry. Thus the formulas agree at the midpoint. The measures are weakly continuous for interior $x$ by path continuity and absence of an atom at zero for the maximum over a fixed interval. Riemann sums against tests compactly supported in the time variable now identify the conditional law because $S_n\to S$, $M_n/n\to M$ almost surely.

At $x\downarrow0$, $\nu_x$ converges in total variation at rate $O(x^d)$ for some $d>0$ to the product of the projections under $-Y_-$ and $-Y_+$ respectively of
$$
       \frac{g f_+\,d\mu}{\langle g,f_+\rangle},\qquad
       \frac{g_+\,d\mu}{\langle g_+,1\rangle}.
$$
Indeed $e^{ar}L_r-f_+\langle g_+,\cdot\rangle$ has Hilbert–Schmidt norm $O(e^{-dr})$ for $r\ge2$ by factoring off one unit transition in the operator-norm estimate. Integrate its kernel against $g$ at the starting state and the bounded test at both ends using Cauchy–Schwarz. This also proves weak continuity at both endpoints by symmetry, with limiting measures equivalent to Lebesgue measure on the quadrant. The second projection is the one-sided meander endpoint law by the single-output grid limit, or the same positive-side meander proof using this realization with sign reversed.

Finally the conditional grid laws and their marginals have positive log-concave densities on their open orthants by Prékopa's theorem applied to finite Gaussian vectors with linear constraints. These densities are uniformly bounded above and below on each compact interior box for $l$ sufficiently large. Indeed take small balls about the vertices of a larger interior box so the convex hull of any selection of one point per ball contains the given box. Their probabilities are bounded below uniformly by the total variation approximation and weak compactness of the family of limits including the endpoints, all of full support. Choose a point of density bounded below in each ball, then use log-concavity. The upper bound follows by integrating the geometric mean lower bound on the half-size box halfway between any test point and a fixed box with a positive lower bound. On a smaller box the logarithms are therefore uniformly Lipschitz by concavity. Subsequences give continuous positive versions for the limiting densities with these same bounds, jointly continuous in $x$ and the spatial variables by weak continuity. On interior boxes in dimension $j=1,2$ a uniform Lipschitz bound improves an $L^1$ error $\epsilon$ to a supremum error $O(\epsilon^{1/(j+1)})$ by averaging on balls of radius $\epsilon^{1/(j+1)}$. This gives the asserted rates.

## The bridge

For the fractional Brownian bridge from zero to any fixed $z$ the joint density of the maximizing time $x$ and maximum height $m$ is
$$
 \frac{f_M(x)}{\varphi(z)[x(1-x)]^H}
   h_x\left(\frac{m}{x^H},\frac{m-z}{(1-x)^H}\right),
          \qquad 0<x<1,\quad m>\max(0,z).
$$
Here $\varphi$ is the standard normal density. For $z=0$ compare the perturbative results of [Delorme and Wiese, pp. 12–13](https://arxiv.org/abs/1605.04132).

Indeed the formula follows for almost every $z$ by the Jacobian. For every fixed $z$ the maximum is almost surely attained in the interior, since on either short end interval the increments under the bridge are absolutely continuous relative to ordinary fractional Brownian motion by [the two-arm density](../../p4d-excursions.md#2-two-disjoint-end-segments). Uniqueness follows by projecting the Gaussian bridge onto a smooth Cameron–Martin function supported away from the endpoints and equal to one on a given closed interior interval and zero on another disjoint one. Such functions belong to the bridge space by the Fourier argument there and the vanishing endpoint. Conditional on the remaining path, the two interval maxima are unequal almost surely, and countably many pairs suffice. Coupling all bridges by adding the usual deterministic regression term to a common centered bridge now gives weak continuity in $z$ of the maximum and time. Test against continuous functions compactly supported inside the displayed region at a given $z$. The formula extends to that $z$ by the joint continuity already proved.

See the [bridge density analysis and prior-work screen](../../p4g-bridge-maximum.md) for the location of the maximum near the endpoints of the zero bridge. The joint formula above gives a spectral representation. It does not by itself estimate the density at the boundary of the quadrant. The comparison with the perturbative results is limited to the variables and stated conclusions. We found no matching spectral formula with the conditional grid estimate in the titles and texts checked, with the same search limitations as for [the arcsine laws](bilateral-prior.md).
