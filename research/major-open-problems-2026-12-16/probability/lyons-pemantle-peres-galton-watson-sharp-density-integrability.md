# Sharp moment-to-density integrability for Galton–Watson conductance densities

Companion to [the Galton–Watson conductance theorem](lyons-pemantle-peres-galton-watson-conductance-density.md). Independently checked internally; not externally refereed. No separate problem or placement is claimed.

**Theorem.** For a nonconstant supercritical offspring law with finite moment of order \(r\in[1,3/2]\), conditional on survival, the conductance \(C\), resistance \(1/C\), and escape parameter \(X=C/(1+C)\) have \(L^{p_r}\) densities, where \(p_r=3/(3-2r)\) for \(r<3/2\) and \(p_{3/2}=\infty\). For each \(r<3/2\) there is one such offspring law, with no extinction, for which none of these three densities belongs to any \(L^p\) with \(p>p_r\), including \(p=\infty\). In particular the sharp finite-mean endpoint is \(L^3\), and the \(3/2\) moment threshold for general bounded densities cannot be lowered.

## Uniform upper result

Work on the surviving skeleton as in the main manuscript, so its offspring law \(N\ge1\) has finite moment of order \(r\) (the original offspring bounds its thinning, before conditioning) and \(p_1=\Pr(N=1)<1\). Retain the notation \(\mu=\mathcal L(X)\) and \(F_\ell(u)=u/[1+(\ell+1)u]\). The main theorem gives an \(L^2\) density for \(\mu\), which is supported on \([0,1]\) and is nondegenerate. Its characteristic function \(\phi\) is in \(L^2\) by Plancherel, tends to zero at infinity, and has \(|\phi(\xi)|<1\) for each nonzero \(\xi\), because a unit-modulus expectation would concentrate the absolutely continuous variable on one coset of a lattice. Near zero, \(|\phi(\xi)|\le e^{-c\xi^2}\) for small \(|\xi|\), for some \(c>0\): expand \(|\phi(\xi)|^2=\mathbb E\cos(\xi(X-X'))\) using an independent copy \(X'\) and positive variance. Outside this neighborhood the supremum of \(|\phi|\) is some \(q<1\). Thus for \(k\ge2\),
\[
 \int |\phi(\xi)|^k\,d\xi\le C k^{-1/2}+q^{\,k-2}\|\phi\|_2^2\le C' k^{-1/2}.
\]
Fourier inversion yields \(\|g_k\|_\infty\le C'' k^{-1/2}\) for the probability density \(g_k\) of \(\mu^{*k}\). Since \(\|g_k\|_1=1\), interpolation gives \(\|g_k\|_p\le C_p k^{-(1-1/p)/2}\) for \(1\le p\le\infty\).

The first-branch decomposition in the main proof expresses \(\mu\) as the sum of \((F_\ell)_\#\mu^{*k}\) with weights \(p_1^\ell p_k\) for \(\ell\ge0,\ k\ge2\). On \([0,k]\) its change-of-variable cost in \(L^p\) is at most \([1+(\ell+1)k]^{2(1-1/p)}\), since \(F_\ell'(u)=[1+(\ell+1)u]^{-2}\); the \(p=\infty\) case is the inverse derivative bound. Thus the \(L^p\) norm of each term's probability density is at most a constant times \((\ell+1)^{2(1-1/p)}k^{\tfrac32(1-1/p)}\). At \(p=p_r\) the exponent of \(k\) is exactly \(r\), so the weighted sum is finite by \(\sum k^r p_k<\infty\) and geometric summation over \(\ell\). The mixture therefore has an \(L^{p_r}\) density. The transformations \(x\mapsto x/(1-x)\) and \(x\mapsto(1-x)/x\) on \((0,1)\) have absolute derivative at least one, transferring that bound to \(C\) and \(1/C\).

## Sharpness

Fix \(1\le r<3/2\). For each integer \(j\ge2\) set \(k_j=2^{j^2}\) and give it mass \(p_{k_j}=c/(j^2k_j^r)\), with \(c>0\) small enough that the sum of these masses is strictly less than one. Split the remaining mass equally at \(1,2\). This law has finite moment of order \(r\) and mean greater than one; \(p_1>0\). Write \(a=\mathbb EX>0\), \(S_k=X_1+\cdots+X_k\). Given \(N=k\), the variable \(C\) is distributed as \(S_k\). By Chebyshev and \(0<X_i<1\), \(\Pr(|S_k-ka|\le2\sqrt k)\ge3/4\). For all sufficiently large \(k\), on this interval of positive arguments the maps \(u\mapsto u/(1+u)\) and \(u\mapsto1/u\) have absolute derivatives at most \(O_a(k^{-2})\). Therefore for \(k=k_j\), the laws of \(X\) and \(1/C\) each put mass at least \(3p_k/4\) in an interval of length \(O_a(k^{-3/2})\). The law of \(C\) also puts mass at least \(3p_1p_k/4\) in the same interval for \(X\), using its conditional law given \(N=1\).

If any one of these variables had a density \(h\) in \(L^p\) with \(p>p_r\), Hölder's inequality on its intervals would give a bound independent of \(j\) on
\[
  \frac{p_{k_j}}{(k_j^{-3/2})^{\,1-1/p}}
  =\frac{c}{j^2}\,k_j^{\,\tfrac32(1-1/p)-r}.
\]
The right side diverges for every \(p>p_r\), also for \(p=\infty\) with \(1/p=0\). This proves the claimed sharpness with one offspring law.
