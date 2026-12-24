# Positive moment domains and fixed absolute losses: the two sampling models separate

This observation accompanies the boundary surface-loss papers, and does not claim the full positive mean-scale pressure. Let \(K\subset\mathbb R^d\), \(d\ge3\), be a full-dimensional polytope, with a sampling law \(\mu\) on its walls whose densities are bounded above and bounded away from zero. Let \(M=(\log n)^{d-2}\), \(X_n=n(V_{d-1}(K)-V_{d-1}(Q_n))\). For a nonempty compact convex \(P\subset K\), put \(U(P)=\mu(\partial K\setminus P)\), \(D(P)=V_{d-1}(K)-V_{d-1}(P)\). In the Poisson and fixed-size model, respectively define \(F(u)=u\) and \(F(u)=-\log(1-u)\), the latter with \(F(1)=+\infty\).

**Proposition.** For every \(0<s<V_{d-1}(K)\) there is the exact fixed-absolute-threshold formula
\[
  \lim_n n^{-1}\log\Pr(X_n>ns)
                   =-\inf_{P:D(P)>s}F(U(P)).                \tag{36}
\]
For \(\theta\ge0\), the positive exponential moment has exact macroscopic growth
\[
   \lim_n n^{-1}\log\mathbb E e^{\theta X_n}
     =\sup_{P\subset K}\{\theta D(P)-F(U(P))\}.              \tag{37}
\]
Define \(\Theta_F=\inf_{D(P)>0}F(U(P))/D(P)\). Then:
* For \(0\le\theta<\Theta_F\), \(\log\mathbb E e^{\theta X_n}=O_\theta(M)\).
* For \(\theta>\Theta_F\), the limit in (37) is strictly positive, so the positive log moment divided by \(M\) diverges.
* For **uniform surface sampling**, with \(A=\mathcal H^{d-1}(\partial K)\), \(\Theta_{\rm Pois}=2/A<\Theta_{\rm fixed}\). Thus the models agree for small positive arguments in \(d=3\) but have different domains of bounded positive mean-scale log moments (bounded limsup after division by $M$).

The assertion at the critical argument \(\theta=\Theta_F\) is not part of this proposition.

For the unit cube, the Poisson threshold is $1/3$, whereas $1/3<\Theta_{\rm fixed}\le\log 2$: the half-cube slab $[0,1/2]\times[0,1]^2$ keeps half the wall mass and loses exactly one unit of $V_2$.

### Proof

The [vacancy-grid estimate](random-polytope-wall-surface-tails.md) has \(e^{C_\epsilon M}\) possible inner vacant wall unions \(E\), with
\(\mu(E)\ge (1-\epsilon)U(Q_n)-C_\epsilon n^{-2}\) (reparameterize the grid mesh constant). For every realized \(D(Q_n)>s\), \(U(Q_n)\) is at least \(u_s=\inf\{U(P):D(P)>s\}\). If the Poisson hull is empty, the same statement follows by representing it with a singleton of equal \(V_{d-1}\) and \(U=1\). This gives an upper probability bound at each fixed \(s\) with cost \(F((1-\epsilon)u_s-O_\epsilon(n^{-2}))\), using the exact Poisson or iid probability of inner vacancy. For the lower bound choose \(P\) with \(D(P)>s\) and make all points lie in \(P\) on the walls. The hull lies in \(P\), so intrinsic-volume monotonicity gives the required strict event. Its probability is \(e^{-nF(U(P))}\). Sending \(\epsilon\downarrow0\) and approximating the infimum proves (36), as \(F\) is monotone continuous, including the extended endpoint. The infimum is finite when \(s<V_{d-1}(K)\), as a small compact patch of positive surface area inside any facet has \(D(P)>s\) and \(U(P)<1\).

For (37), the lower bound follows from the same fixed deterministic \(P\) event, including \(P=K\) giving zero. For the upper bound split the bounded range of \(X_n/n\) by a finite mesh of spacing \(\eta\). The interval near zero gives at most \(e^{C\theta\eta n}\). Every other interval is bounded using (36) at a threshold just below its lower endpoint, thereby giving log exponent at most
\(\theta s-\inf_{D(P)>s}F(U(P))+C\theta\eta\le \sup_P(\theta D(P)-F(U(P)))+C\theta\eta\).
Mesh and slack tend to zero. This argument does not assume continuity in \(s\) of the deterministic infimum.

For the stronger \(O(M)\) bound below threshold, \(D(P)\le F(U(P))/\Theta_F\) for all \(P\). The finite positive constant \(\Theta_F\) is bounded away from zero because \(2D(P)\le g_{\min}^{-1}U(P)\): in full dimension subtract the common old-wall area from both boundaries and use nonnegative replacement area; for dimension \(d-1\), \(V_{d-1}(P)=\mathcal H^{d-1}(P)\) already bounds the common wall area; in smaller dimension the common area vanishes. It is finite by a small positive-mass facet patch. Therefore at \(X_n>t\), the missed mass exceeds or equals \(F^{-1}(\Theta_F t/n)\). This latter \(F\)-argument stays in a fixed bounded range because \(t/n\le V_{d-1}(K)\). On this range the grid error preserves the needed slope: for any \(\zeta>0\), choose the mesh \(\epsilon\) small so
\[
    F\!\left(\max(0,(1-\epsilon)u-C_\epsilon n^{-2})\right)
           \ge(1-\zeta)F(u)-O_\epsilon(n^{-2})
\]
whenever \(F(u)\le\Theta_F V_{d-1}(K)\). This is immediate for \(F(u)=u\); for \(F(u)=-\log(1-u)\) use its bounded derivative on the prescribed compact \(u\)-range and \(F(u)\ge u\). A union bound yields \(\Pr(X_n>t)\le\exp(C_\epsilon M-(1-\zeta)\Theta_F t+O_\epsilon(1))\). Choose \(\zeta\) so the coefficient of \(t\) exceeds \(\theta\), and integrate. Above threshold a fixed \(P\) gives the strictly positive lower bound in (37).

Lastly let \(\mu\) be uniform. The preceding geometric bound is \(D(P)\le A U(P)/2\) and a singleton has equality with \(U(P)=1\), so \(\Theta_{\rm Pois}=2/A\). The small-\(U\) flux bound in §3 of the vacancy-grid paper applies also to nonsimple vertices with constant densities:
\[
    D(P)\le \rho U(P)+O(U(P)^{d/(d-1)}),\qquad \rho<A/2 .
\]
Strictness holds because at each vertex all its outward normals have strictly positive scalar product with the fixed vector from an interior point to that vertex; the convex hull of those normals stays a positive distance from zero, uniformly over the finite vertex set. For all sufficiently small \(U\), \(D(P)\le\rho' U\) with \(\rho'<A/2\). For \(U\) bounded away from zero, \(-\log(1-U)/U>1\) uniformly. These two ranges and the global \(D(P)\le A U/2\) give \(\Theta_{\rm fixed}>2/A\). \(\square\)

**Interpretation.** Catastrophically small Poisson samples affect positive moments at speed \(n\), unlike the fixed sample. This does not contradict exact local mean-scale pressure agreement or the agreement between the actual Poisson and iid negative pressures. Neither statement identifies the true negative pressure with the independent-edge ideal away from the neighborhood of zero. Even below each critical threshold no existence or formula is asserted here for the positive pressure away from the neighborhood already proved.
