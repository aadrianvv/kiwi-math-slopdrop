# Varying deterministic grains: exact fixed-count coverage without Poissonization

**Scope and priority.** [Shepp, 2010, §III pp. 808–809](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Probability_problems_dobrushin.pdf#page=3) records the higher-dimensional convex-covering question after the simplex theorem. [Zhou 2026](https://arxiv.org/html/2609.02156v1) treats the homogeneous ball problem, and [Ernst–Wang, September 2026](https://ssrn.com/abstract=7419638) treats whole-torus homothetic convex grains. The latter's author abstract explicitly advertises an extension of the **necessary** condition to nonflattening varying shapes in the deterministic one-centre-per-grain model, and a necessary and sufficient marked **Poisson** criterion. This note proves sufficiency without nesting or any rank coupling, and gives two-sided compact-target probabilities. It uses the geometry and cellwise potential of the [Haar and nonuniform Poisson companions](kahane-zhou-compact-target-nonuniform-covering-capacity.md), but **replaces** their positive-association argument, which need not hold for a single prescribed grain. The all-compact Poisson comparison and the earlier fixed-count homothetic scopes are not counted again.

## 1. Statement

Let \(C_n\) be deterministic convex grains of diameter \(r_n\to0\), uniformly fat in the sense that \(B(0,\alpha r_n)\subset C_n\), and put \(v_n=|C_n|\). Shapes and orientations may change arbitrarily. Independently sample **one** centre \(X_n\) per grain from a Borel probability \(\eta_n\) on the flat torus, whose densities relative to Haar satisfy a common positive lower and finite upper bound; the densities may vary with \(n\). Fix any nonempty compact deterministic target \(F\). The theorem also holds with Euclidean **balls** and centre densities uniformly comparable to volume within a bounded domain having a common interior cone at every point of \(F\), including boundary targets, as in the nonuniform companion. The one-ball-per-index model in this second case can equally have varying centre densities under those bounds.

For any finite index set \(J\), or any infinite \(J\) with \(\sum_{n\in J}v_n^2<\infty\), assume its grains are sufficiently small in terms of the uniform bounds, and define
\[
 A_{n,x}=x-\operatorname{int}C_n,\qquad
 H_J(x,y)=\sum_{n\in J}\eta_n(A_{n,x}\cap A_{n,y}).
\]
Write \(\operatorname{Cap}_{H_J}(F)=(\inf_{\mu\in\mathcal P(F)}\iint e^{H_J(x,y)}d\mu(x)d\mu(y))^{-1}\). If \(P_J\) is the probability that some point of \(F\) remains uncovered by the union of the grains in \(J\), then, with constants depending only on the indicated uniform geometric and density bounds,
\[
 e^{-C\sum_{n\in J}v_n^2}\operatorname{Cap}_{H_J}(F)
 \ \le\ P_J\ \le\
 C e^{C\sum_{n\in J}v_n^2}\operatorname{Cap}_{H_J}(F).                       \tag{1}
\]
In particular, for all sequences above, \(F\) is almost surely covered infinitely often iff its capacity for the full overlap sum is zero. This last assertion needs no square-summability assumption and ignoring finitely many larger grains has no effect on it.

## 2. A direct replacement for one-step association

Use the labelled dyadic residual cells and the backwards one-particle recursion \(u_j\in[0,1]\) of [Zhou §§4–5](https://arxiv.org/html/2609.02156v1#S5). This recursion and the coercivity of the quadratic potential \(\varphi(s)=s+s^2/2\) in his Lemmas 5.2–5.3 only need the one-particle transition and its killing probability, not association. The population survival comparison (his Proposition 5.4) does need a replacement.

At a deletion step there is exactly one random translate, which acts on all cells. Fix the current live states. Let \(t_i=u_{j+1}(\text{unchanged state of cell }i)\), \(b_i=1-t_i\), and \(g_i(X)=1-u_{j+1}(\text{updated state of cell }i)\). Monotonicity of the one-particle function gives \(g_i(X)\ge b_i\), with equality if the new grain does not meet the cell. The packet construction uses cells whose diameter is at most a fixed small multiple of the grain diameter. The centre set of translates meeting one cell therefore has measure at most \(C v_n\), by the common upper density and \(v_n\asymp r_n^d\). Consequently
\[
 z_i=\mathbb E[g_i(X)-b_i]\in[0,Cv_n t_i].
\]
The bounds are conditional only on the past, from which the present centre is independent. Expand the random product and keep just its constant and linear terms:
\[
 \mathbb E\prod_i g_i(X)\ge \prod_i b_i+\sum_i z_i\prod_{\ell\ne i}b_\ell.
\]
Let \(L(s)=\prod_i(b_i+s z_i)\), and let \(T=\sum_i t_i\). With the uniform small-grain convention \(Cv_n\le1/2\), for \(0\le s\le1\) every factor is at most \(1-t_i/2\), and the quadratic remainder is bounded by
\[
 L(1)-L(0)-L'(0)\le \tfrac12\sup_s L''(s)
 \le C v_n^2 T^2 e^{-(T-2)/2}.
\]
Define \(V_j=1-\prod_i(1-u_j(\mathrm{state}_i))=1-L(1)\). Since \(V_j\ge1-e^{-T/2}\), the last error is at most \(C'v_n^2 V_j\), uniformly even for a large population (the ratio is bounded at zero and at infinity). We obtain
\[
 \mathbb E[V_{j+1}\mid\text{past}]\le (1+C'v_n^2)V_j .                      \tag{2}
\]
At deterministic refinement this is an equality with factor one, by the definition of the product recursion. At terminal time \(V\) is the survival indicator. Hence the actual survival probability is bounded by \(\exp(C\sum v_n^2)\) times the sum of the initial quadratic one-particle potentials. In particular no pointwise positive association for a single grain is assumed.

## 3. Quantitative finite and infinite comparison

Work on \(J\), reindexing after sorting by decreasing diameter; reordering independent labelled translates changes neither all-union nor limsup events. Set \(S_n=\sum_{m\le n}v_m/r_m\), \(\sigma_n=\min(r_n,1/S_n)\), and \(\ell_k=2^{-k}\) as before. Assign the **entire** \(n\)-th prescribed deletion to its packet \(\ell_k\le\sigma_n<2\ell_k\). Use closed dyadic cells of side \(\eta_0\ell_k\) for a sufficiently small fixed dyadic factor, and refine between packets. Every mark revealed through index \(n\) in this packet has diameter at least \(\ell_k\), and \(\ell_k S_n\le1\). Choose a representative \(\xi_Q\in Q\cap F\) for each relevant label, and put \(a_{x,n}=\sum_{m\le n}\eta_m(A_{m,x})\).

The erosion estimates of the nonuniform companion are uniform for every \(\eta_n\). The probability of a live cell before \(n\) is at most \(C e^{-a_{\xi_Q,n-1}}\): by independence it is at most the product of the probabilities that no prior grain entirely covers the cell, and eroding all prior grains loses total centre mass at most \(C\ell_k S_n\le C\). A new whole-cell killing probability is at least \(c v_n\). As in the Poisson proof, the cell potentials \(c_-\) and \(c_+\) satisfy \(c_+-c_-\ge c v_ne^{a_{\xi_Q,n-1}} c_-^2\) and \(c_-\le C e^{-a_{\xi_Q,n-1}}\), so the series resistance can be taken as \(c'v_ne^{a_{\xi_Q,n-1}}\). Refinement is still parallel. The deterministic unit-flow energy is therefore, up to fixed factors,
\[
 \sum_k\sum_Q W_{k,Q}\theta_{k,Q}^2,\qquad
 W_{k,Q}=\sum_{n\text{ in packet }k} v_n e^{a_{\xi_Q,n-1}}.                  \tag{3}
\]
The finite-tree minimum \(D\) of (3) bounds the sum of initial potentials by \(C/D\), including the vacuous case \(D=0\). By (2), a terminal survival probability \(P>0\) implies \(D\le C e^{C\sum v_n^2}/P\).

Here the two-point packet estimate can be used without fracturing a grain. For \(t=|x-y|>0\), let \(N_t\) be the number of diameters greater than \(t\), and \(m_n=(a_{x,n}+a_{y,n})/2\). The lower centre-measured symmetric difference in (1) of the nonuniform companion gives \(H_J(x,y)\le m_{N_t}-c t S_{N_t}\); the same estimate uses the final full index if fewer marks are revealed. Since \(e^{m_n}-e^{m_{n-1}}\le C v_n e^{m_{n-1}}\) by the upper one-point bound, and \(t/\sigma_n\le1+t S_{N_t}\) for \(n\le N_t\), telescoping proves
\[
 e^{H_J(x,y)}\le 1+C\sum_k e^{-c' t/\ell_k}
             \sum_{n\text{ in packet }k} v_n e^{(a_{x,n-1}+a_{y,n-1})/2}. \tag{4}
\]
The diagonal \(t=0\) follows directly by telescoping. As before, \(|a_{x,n-1}-a_{\xi_Q,n-1}|\le C\ell_kS_n\le C\) within each cell. The uniform exponential-grid row sum estimate applied to the weighted cell masses at each \(n\) compares the energy of the pushed-forward path measure to \(1+C\) times (3). For finite \(J\), choose a target point in every terminal labelled cell to form the pushforward of a minimizing flow. For infinite \(J\), if the survival probability \(P_J>0\), every finite initial group of packets has survival probability at least \(P_J\); take a diagonal limit of their flows with energies at most \(C e^{C\sum_{n\in J}v_n^2}/P_J\). The nested compact labelled intersections give the pushforward limit on \(F\), independent of possible duplicate boundary labels. In both cases this proves the upper inequality of (1). In particular all constants are uniform under finite truncation or deletion of an initial part, subject only to the same uniform bounds.

The normalized uncovered mass for any target probability has mean one, and its finite second moment is the integral of the product of the factors
\[
 \frac{1-p_n(x)-p_n(y)+u_n(x,y)}{(1-p_n(x))(1-p_n(y))},\quad
 p_n(x)=\eta_n(A_{n,x}),\quad u_n(x,y)=\eta_n(A_{n,x}\cap A_{n,y}).
\]
Their logarithms are at most \(u_n+C v_n^2\) by the uniform smallness and upper one-point bound. The second-moment inequality and compactness give the lower inequality of (1). Finite prefixes change \(H_J\) by a bounded amount; the countable tail and zero-one arguments give the full limsup criterion when \(\sum v_n^2<\infty\). If \(\sum v_n^2=\infty\), there are infinitely many \(v_n\ge n^{-\beta}\) for \(1/2<\beta<1\). Diameter ordering and fatness give \(v_i\ge c v_n\) for \(i\le n\). The dense-net argument of the nonuniform companion, using inballs or interior cones, gives almost-sure limsup coverage of \(F\). At the same indices its pair overlap estimate \(H(x,y)\ge c n v_n\) for \(|x-y|\le c_0 r_n\), together with at least \(c'v_n\) mass on these pairs for **every** target probability by an ambient grid, forces infinite energy and capacity zero.

## 4. The volume-only ambient criterion for varying Haar grains

When the centres are all Haar and \(F=\mathbb T^d\), the criterion specializes to the exact volume-only test
\[
 \int_0^1\exp\left[\sum_n v_n\left(1-(s/v_n)^{1/d}\right)_+\right]\,ds
 =\infty .                                                               \tag{5}
\]
For each finite truncation \(e^{H_J(x-y)}\) is positive definite: a covariogram is an autocorrelation, and the exponential power series preserves positive definiteness by products. Thus the corresponding quadratic energy is convex in the measure; average a probability over Haar translations to see that Haar minimizes it. Monotone convergence extends this to the infinite kernel. By the translated grain erosion lower bound and the directional slicing upper bound, \(H(z)\) is between \(\sum_n v_n(1-C|z|/r_n)_+\) and \(\sum_n v_n(1-|z|/r_n)_+\). Uniform fatness makes \(r_n\asymp v_n^{1/d}\). Fixed dilations of the radial variable do not change divergence at zero; radial integration and \(s=|z|^d\) give (5). For convex grains the condition \(\inf_n v_n/r_n^d>0\) is equivalent to uniform fatness after recentering (use the volume and smallest axis of a John ellipsoid). Thus the volume-only criterion applies to the standard nonflattening class, with completely arbitrary deterministic grain-to-grain changes of shape.
