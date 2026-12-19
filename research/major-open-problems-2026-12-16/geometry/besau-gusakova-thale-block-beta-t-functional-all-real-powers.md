# Expected T-functionals of block-beta polytopes: all powers and logarithmic phases

*Research draft. Independently checked; no external peer review.*

**Scope.** This answers [Besau–Gusakova–Thäle (2024), Open Problem 5.5, p. 35](https://arxiv.org/pdf/2411.19163#page=35), for their stated block-beta range \(\beta_i\ge0\), including arbitrary real powers. We retain the notation and reciprocal-slope computation of the [expected facet-count equivalent](besau-gusakova-thale-block-beta-facet-exact-constant.md). The single-ball, nonnegative-power case is classical: see the discussion of Affentranger and the exact formula of Kabluchko–Temesvari–Thäle in [the introduction of the T-functional paper](https://doi.org/10.1002/mana.202200495). The new part is the general product, in which the regimes may depend on nontrivial subsets of blocks. No fluctuation result or extension to \(\beta_i<0\) is asserted.

Let \(P_n\subset\prod_i B^{d_i}\) be the block-beta polytope, \(d=\sum d_i\ge2\), and set
\[
  T_{a,b}(P)=\sum_{F\in\mathcal F_{d-1}(P)}\operatorname{dist}(0,\operatorname{aff}F)^a
                                  \operatorname{vol}_{d-1}(F)^b .
\]
Then \(\mathbb E T_{a,b}(P_n)\) is infinite for every \(n\ge d+1\) if \(a\le-1\) or \(b\le-2\). Otherwise define, for every nonempty \(S\subseteq[m]\),
\[
\begin{gathered}
  q_i=(d_i+1)/2+\beta_i,\quad r_i=(d_i-1)/2,\quad c_i^*=(d_i+1)/2,\quad
  Q_S=\sum_{i\in S} q_i,\\
  D_S(b)=\frac{\sum_{i\in S} r_i-b(\sum_{i\in S}c_i^*-1)}{Q_S},
  \qquad D=\max_{\varnothing\ne S\subseteq[m]}D_S(b).
\end{gathered}
\]
Let \(L\) be the greatest length of a strictly inclusion-increasing chain of nonempty subsets attaining \(D\). There is an explicit \(0<C<\infty\), given below, for which
\[
                   \mathbb E T_{a,b}(P_n)\ \sim\ C n^{D}(\log n)^{L-1}.      \tag{1}
\]
In particular the powers are independent of \(a\) in its finite regime. In dimension one, facet size has zero-dimensional volume one, so only \(a\le-1\) causes divergence and otherwise the equivalent is 2.

These finite combinatorial definitions can also be evaluated directly. If \(b>0\), only singleton maximizers are possible and \(L=1\), with \(D=\max_i (1-b)r_i/q_i\). If \(b=0\), \(D=\max r_i/q_i\) and \(L\) is the multiplicity of that maximum. If \(-2<b<0\), put \(z_i=(r_i-b c_i^*)/q_i\). Then \(D\) is the unique root of \(\sum_i q_i(z_i-D)_+=-b\); every maximizing subset consists of all indices with \(z_i>D\) and an arbitrary subset of those with \(z_i=D\), so \(L-1=\#\{i:z_i=D\}\). Indeed \(Q_S(D_S-D)=\sum_{i\in S}q_i(z_i-D)+b\). The root has a nonempty strict upper set. For \(b>0\), the numerator is \(\sum_{i\in S}(1-b)r_i-b(|S|-1)\), which proves the strict singleton assertion. For example, for a product of \(d\) uniform intervals and \(-2<b<0\), the exponent is \(-b(1-1/d)\) with no logarithm, whereas at \(b=0\) the exponent is zero and the log power \(d-1\).

## 1. Integrability and the single coupled weight

Use the affine Blaschke–Petkantschin formula as in the facet-count proof. The section simplex now has weight \(\Delta^{b+1}\), where \(\Delta\) is its \((d-1)\)-volume, and there is a separate signed-height factor \(|s|^a\). On a bounded section and for \(b>-2\), the simplex integral with bounded point densities is uniformly finite. When \(b+1<0\), use the Gram–Schmidt identity
\[
    (d-1)!\Delta=\prod_{j=2}^{d}\operatorname{dist}(x_j,\operatorname{aff}\{x_1,\ldots,x_{j-1}\}).
\]
Integrate the last variable first and recurse: the integral of a fixed negative power greater than \(-1\) of distance to any proper affine subspace, on a ball of fixed radius in the section space, is uniformly bounded. Dependent partial tuples have Lebesgue measure zero. A slightly more negative power still greater than \(-1\) bounds an \(L^{1+\epsilon}\) norm, yielding uniform integrability later. A uniform positive lower bound on any section family containing a fixed-radius relative ball of positive density follows by placing the simplex vertices in small balls with a fixed strict nondegeneracy margin.

For \(b\le-2\), take sections through a fixed small interior region, with a height interval away from zero. Place the first \(d-1\) points in relative interior subballs so that their affine span cuts through the interior of a further subball. The final altitude variable then has a two-sided interval at zero; its weight \(t^{b+1}\) is nonintegrable. All density and cap factors can be bounded below on these choices, and Tonelli gives infinity. Similarly, take nondegenerate simplex tuples in interior subballs for \(|s|\) approaching zero, to obtain divergence when \(a\le-1\), for every \(b\). In the finite regime the integral with no binomial factor is bounded uniformly in orientation and is integrable in \(s\) against \(|s|^a\). For \(d=1\) the finite equivalent follows since each endpoint converges in probability to its support endpoint and the contribution from endpoints near zero is exponentially small by the same height integral.

Continue in the finite regime. Let \(h=\sum_i v_i-s\), \(t_i=h/v_i\), and use \(g_i=\min(t_i,1)\) for the block scaling (denoted \(b_i\) in the facet-count proof). Restrict to \(\min t_i\le1/2\): on the rest the cap contains a product of fixed-mass axial strips and the omitted contribution is exponentially small by the preceding integrability. This also ensures \(1/2\le s\le\sqrt m\). The cap coefficient \(\mathscr C(t)\) is unchanged. Let \(\mathscr F_b(t)\) be the old section integral with the simplex power \(\Delta^{b+1}\) instead of \(\Delta\), and with normal prefactor \(|\boldsymbol a(t)|^{-d-b-1}\) instead of \(|\boldsymbol a(t)|^{-d-1}\), using the vector \(\boldsymbol a(t)=(g_i/t_i)_i\) from that proof. By the same fixed-box section charts, dominated convergence when \(b+1\ge0\), and the just-proved uniform integrability otherwise, this coefficient is bounded above and below by positive constants and continuous including \(t_i=0,\infty\) whenever at least one active coordinate remains.

The \(d\) section integration measures and \(\Delta^{b+1}\) now give the section Jacobian to power \(d+b+1\). Cancellation with the reciprocal-slope volume element leaves the only coupling \(h^{-b}=(\sum_i t_i^{-2})^{b/2}\). Thus the analogue of Eq. (3) of the facet-count proof is exactly the same common prefactor \((d-1)!\binom nd\prod_i\omega_{d_i-1}\), and integrand
\[
 {\bf1}_{\min t_i\le1/2}\,s^a\,\mathscr F_b(t)\,h^{-b}
 \left(1-\mathscr C(t)\prod_i g_i^{q_i}\right)^{n-d}
 \prod_i t_i^{-d_i-1}g_i^{d q_i+(b+1)c_i^*}\,dt_i .                       \tag{2}
\]
No random-conditioning or approximation has been used in this change of variables.

## 2. Resolve the coupling by ordering logarithmic depths

Split into a nonempty active set \(A=\{i:t_i<1\}\) and an order \(\tau\) on it, with \(k=|A|\) and \(y_{\tau(1)}\ge\cdots\ge y_{\tau(k)}\ge0\), where \(y_i=-\log t_i\). Put \(S_j=\{\tau(1),\ldots,\tau(j)\}\), \(v_j=y_{\tau(j)}-y_{\tau(j+1)}\) with \(y_{\tau(k+1)}=0\), and \(x_j=e^{-Q_{S_j}v_j}\). The change from \(y\) to \(v\) has unit Jacobian. In \(y\)-variables, the \(i\)-th active univariate weight in (2) is \(\exp[-(d q_i-r_i+b c_i^*)y_i]\,dy_i\). Moreover
\[
 h^{-b}=e^{b y_{\tau(1)}}\rho(t)^b,\quad
 \rho(t)=\biggl(\sum_i (t_{\tau(1)}/t_i)^2\biggr)^{1/2}\in[1,\sqrt m].
\]
Since \(y_{\tau(1)}=\sum v_j\), this converts (2) exactly to the product weights
\[
 \prod_{j=1}^k Q_{S_j}^{-1} x_j^{\Lambda_j-1}\,dx_j,\qquad
 \Lambda_j=d-D_{S_j}(b),
\]
the independent inactive weights \(\prod_{i\notin A} t_i^{-d_i-1}\,dt_i\), the binomial factor with product \(\prod_j x_j\), and the bounded prefactor
\[
                   G(t)={\bf1}_{\min t_i\le1/2}\, s^a \rho(t)^b \mathscr F_b(t).
\]
Here every \(\Lambda_j>0\). Indeed if \(b>-2\), then \(Q_S(d-D_S)>dQ_S-3\sum c_i^*+|S|+2\) by using \(r_i=c_i^*-1\) and \(\sum c_i^*>1\) (the exceptional \(\sum c_i^*=1\) gives \(D_S=0\)); for \(d\ge3\) the displayed bound is positive. For \(d=2\) it is at least \(-\sum c_i^*+|S|+2>0\) since \(\sum c_i^*\le(2+|S|)/2\).

Let \(\Lambda_*=\min_j\Lambda_j\) in this chamber, \(I_*=\{j:\Lambda_j=\Lambda_*\}\), \(l=|I_*|\). Fix inactive \(t_i\) and the nonleading \(x_j\in(0,1)\). As all leading \(x_j\downarrow0\), each \(t_{\tau(i)}=\exp[-\sum_{j\ge i}v_j]\) has a definite limit and \(t_{\tau(1)}\to0\). Also \(t_{\tau(1)}/t_{\tau(i)}=\exp[-\sum_{j<i}v_j]\) has a definite limit; ratios to inactive indices go to zero. Consequently
\[
 s=\frac{\sum_i(t_{\tau(1)}/t_i)-t_{\tau(1)}}{\rho(t)}
\]
has a positive limit. All coefficients converge, including the cutoff (eventually one). Denote the limits by \(G_0>0\) and \(\mathscr C_0>0\). These limits do not depend on the relative speeds of the leading \(x_j\) tending to zero.

Now apply the same simplex-of-logarithms Laplace calculation as for the original facet count to the leading \(x_j\), with fixed nonleading product \(P=\prod_{j\notin I_*}x_j\). After extracting \(n^{-\Lambda_*}(\log n)^{l-1}\), its limiting factor is \(P^{-\Lambda_*}G_0\Gamma(\Lambda_*)\mathscr C_0^{-\Lambda_*}/(l-1)!\). Domination holds as before by \(P^{-\Lambda_*}\) times an integrable gamma bound and the uniform positive cap coefficient; the nonleading \(x_j\) then have integrable powers \(x_j^{\Lambda_j-\Lambda_*-1}\), while the inactive weights already integrate. Multiplying by the prefactor gives the exact positive chamber constant
\[
 \frac{\prod_i\omega_{d_i-1}}{d}\,
 \frac{\Gamma(\Lambda_*)}{(l-1)!\prod_{j=1}^k Q_{S_j}}
 \int_{[1,\infty)^{A^c}}\int_{(0,1)^{[k]\setminus I_*}}
 \frac{G_0}{\mathscr C_0^{\Lambda_*}}
 \prod_{j\notin I_*}x_j^{\Lambda_j-\Lambda_*-1}dx_j
 \prod_{i\notin A}t_i^{-d_i-1}dt_i .                                      \tag{3}
\]
There are only finitely many chambers. The best \(d-\Lambda_*\) across chambers is exactly \(D\), and the maximum \(l\) with that exponent is \(L\), since the prefixes in any chamber are a chain and any chain can be extended to prefixes of a permutation of its last set. Sum (3) over those winning chambers to obtain \(C\) in (1). In the Poissonized model (assign zero on samples not spanning the ambient dimension) the equivalent carries over by count concentration, using the expectation bound \(O((1+n)^d)\) from the integrable unweighted-in-cap form of (2) rather than any pointwise bound on a singular score.
