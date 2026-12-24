# A Bayesian Laplacian predictor for arbitrary bounded true edge rates

Companion, 18 December 2026, to the unit-rate bounded-degree motif predictor (same research entry). We retain Aldous's one-time sampling model and the unnormalized Laplacian, but allow **arbitrary deterministic true rates** \(a_e\in[0,A]\), with a fixed finite \(A\), on a specified simple connected graph support of maximum degree at most fixed \(\Delta\). No positive lower bound on any rate or base gap is required. Take \(t=t_n\) with \(t/\log n\to c\in(0,\infty)\), independent counts \(N_e\sim\mathrm{Pois}(t a_e)\), and independent weights conditional on them \(W_e\sim\mathrm{Gamma}(N_e+1,\mathrm{rate}\ t+\beta)\) for fixed \(\beta\ge0\). The symbol \(a\) in \(L_a\) refers to the deterministic true rates, not to posterior means.

Use the radii \(R_n\) of the unit-rate proof and let \(\gamma_n=(\log n)^{-1/4}\). Give each edge the rounded label
\[
     h_e=\gamma_n\lfloor\sqrt{a_e}/\gamma_n\rfloor,\qquad
          0\le\sqrt{a_e}-h_e<\gamma_n .
\]
Now \(H\) is a rooted radius-\(R_n\) labeled ball type (only the rounded labels are used), and \(N_n(H)\) is the number of centers of that type. Put \(b_H=\log N_n(H)/t\). Define
\[
 A^{a}_n=\min_H\
       \min_{\substack{\|f\|_{\ell^2(H)}=1,\ f|_{\mathrm{level}\ R_n}=0\\
                  0\le w_e\le h_e^2,\ \sum_{e\in E(H)}(h_e-\sqrt{w_e})^2\le b_H}}
                     \sum_{xy\in E(H)}w_{xy}(f(x)-f(y))^2 .
\]
Then
\[
 \lambda_2(L_W)-\min\{\lambda_2(L_a),A^a_n\}\ \longrightarrow 0
     \quad\text{in probability and in }L^2.
 \tag{1}
\]
The same conditional posterior concentration and conditional mean conclusions hold. This covers arbitrary bounded-degree bounded-rate known supports, including cycles, irregularity, vanishing rates and no local convergence. It does not specify a coupling of posterior draws at different observation times or a relative error when the deterministic predictor vanishes. The model is the natural normalized reading of [Aldous, Bayesian graph Laplacian](https://www.stat.berkeley.edu/~aldous/Research/OP/gap_ion.html), as explained in the unit-rate note. [R574](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/analysis-probability-and-optimization/r574-aldous-bayesian-laplacian/PROOF.md) covers the earlier unit-rate high-girth case. The arbitrary bounded-rate extension here does not use an optimizer or a tree-profile calculation.

## 1. Uniform local probability estimates with labels

The exact Gaussian representation is
\[
            W_e=\frac{|\sqrt{t a_e}+Z_e|^2}{t+\beta},
 \tag{2}
\]
with independent standard circular complex Gaussians. This is the same moment-generating-function computation as in the unit-rate proof, replacing its Poisson mean \(t\) by \(t a_e\). In particular \(\sup_e|\mathbb EW_e-a_e|=O_{A,\beta}(1/t)\), \(\sup_e\operatorname{Var}(W_e)=O_{A,\beta}(1/t)\), and fixed moments are uniformly bounded for large \(t\).

As before each ball has at most \(m_n=C_\Delta(\Delta+1)^{R_n}=O_\Delta((\log n)^{1/10})\) vertices and edges. There are at most \(O_A(1+1/\gamma_n)\) possible edge labels, so the count of ball types is now at most
\(\exp[O(m_n^2+m_n\log(1+1/\gamma_n))]=\exp(o(t))\). Also \(\sqrt{m_n}\gamma_n=o(1)\). The disjoint-ball packing bound \(C_n=\exp(o(t))\) and uniform budget bound \(b_H\le\log n/t\) are unchanged.

For every fixed \(\eta>0\), with probability tending to one the **true**, unrounded downward deficit of every ball of type \(H\) obeys
\[
                 \sum_{e\in E(H)}(\sqrt{a_e}-\sqrt{W_e})_+^2
                               \le b_H+\eta.
 \tag{3}
\]
Indeed by (2) its square root is at most
\(\sqrt{m_n A}(1-\sqrt{t/(t+\beta)})+(\sum_{e\in H}|Z_e|^2/(t+\beta))^{1/2}\).
The first term is \(O_{A,\beta}(\sqrt{m_n}/t)=o(1)\), uniformly. The same Gamma Chernoff bound as before gives probability \(\le\exp(-t(b_H+\eta/2)+o(t))\) of violating (3). Sum over \(N_n(H)=\exp(tb_H)\) centers for each type and then the \(\exp(o(t))\) types.

Conversely choose a deterministic type with \(b_H>\eta\) and a pattern \(w'\) of rounded cost at most \(b_H-\eta\). Fix a labeled isomorphism from the abstract motif to each realizing ball. The desired Gaussian target in that ball is now \(v_e=\sqrt{w'_e}-\sqrt{a_e}\), which can vary between occurrences. Nevertheless
\[
 \|v\|_2\le \left(\sum_e(h_e-\sqrt{w'_e})^2\right)^{1/2}
                      +\sqrt{m_n}\gamma_n
             \le \sqrt{b_H-\eta}+\sqrt{m_n}\gamma_n .
\]
Uniformly for all selected balls, this yields \(\|v\|_2^2\le b_H-3\eta/4\) for all large \(n\), using the boundedness of \(b_H\). A sufficiently small fixed \(\delta>0\) then gives \(\|z\|_2^2\le b_H-\eta/2\) for all \(\|z-v\|_2\le\delta\). For a ball with \(m\) edges, integrating the density of \(Z/\sqrt t\) over that complex \(m\)-ball gives the uniform lower bound
\[
        (t\delta^2)^m(m!)^{-1}\exp[-t(b_H-\eta/2)]
                    =\exp[-t(b_H-\eta/2)+o(t)] .
\]
Here \(m\log(\max(m,t))=o(t)\) uniformly. On this event (2) gives
\(\|W-w'\|_\infty\le2\sqrt A\,\delta+\delta^2+O_{A,\beta,\delta}(1/t)\).
Take at least \(N_n(H)/C_n\) disjoint balls. Though their exact excitation probabilities can differ, the events are independent with the same lower bound; the sum of probabilities grows at least as \(\exp(t\eta/2-o(t))\). Thus a realization exists with high probability.

## 2. Upper bound, including localized base eigenvectors

For any deterministic unit base eigenvector \(f\perp{\bf1}\) at \(\lambda_2(L_a)\), the unweighted incidence sum \(\sum_e(\nabla_e f)^2\le2\Delta\), regardless of whether some \(a_e=0\). Equation (2) gives \(\mathbb E Q_W(f)=\lambda_2(L_a)+O(1/t)\) and \(\mathrm{Var}(Q_W(f))=O(1/t)\), since the sum of squared coefficients \((\nabla_e f)^2\) is at most \((2\Delta)^2\). This proves the baseline upper bound without a positive rate or delocalization assumption.

On each local type, write \(z_e=h_e-\sqrt{w_e}\) and \(w_e=(h_e-z_e)^2\). Shrinking the \(z\)'s from budget \(b'\) to \(b\le b'\) changes the weights by at most \(2\sqrt A(\sqrt{b'}-\sqrt b)\) in supremum norm, so the local form optimum changes by at most \(4\Delta\sqrt A(\sqrt{b'}-\sqrt b)\). When the minimizing type has \(b_H\le\eta\), compare to zero budget: the rounded rates \(h_e^2\) are within \(2\sqrt A\gamma_n\) of \(a_e\). In any actual ball, a unit Dirichlet test has unrounded base form at least \((1-m_n/n)\lambda_2(L_a)\), by centering its zero extension. Thus in this small-budget case the baseline upper bound suffices up to \(O(\sqrt\eta)+o(1)\).

When \(b_H>\eta\), shrink the optimizing deficits to budget \(b_H-\eta\); the energy cost is \(O(\sqrt\eta)\). Use the excitation just proved. The centered test on the realizing ball retains at least \(1-m_n/n\) of its squared norm, and changing the local weights has cost at most \(2\Delta\|W-w'\|_\infty\). Let \(\eta\downarrow0\) with \(\delta\) sufficiently small. These arguments bound the posterior gap from above by the right hand predictor of (1) plus \(o_{\mathbb P}(1)\).

## 3. Conservative clipping and the lower bound

Fix an absolute \(\epsilon>0\) and a cutoff radius \(R\) as in the unit-rate proof. Mark an edge bad when \(W_e<a_e-\epsilon\). If \(A=0\) the baseline upper bound proves (1), so assume \(A>0\). On a bad edge, for all large \(t\),
\[
 |\sqrt{a_e}+Z_e/\sqrt t|^2
       =(1+\beta/t)W_e
       < (1+\beta/t)(a_e-\epsilon)
       \le a_e-\epsilon/2.
\]
Therefore \(|Z_e|/\sqrt t\ge\sqrt{a_e}-\sqrt{a_e-\epsilon/2}\ge\epsilon/(4\sqrt A)\), and the independence plus a uniform exponential bound on badness apply exactly as before. Define \(\widetilde w_e=W_e\) on bad edges and \(\widetilde w_e=a_e\) otherwise. This form has \(0\le\widetilde w\le A\), and
\[
          L_W\succeq L_{\widetilde w}-\epsilon L_1 .
\]
The additive comparison is why weak or zero baseline rates do not cause a difficulty.

The bad-edge components using distance \(2R+2\) in the support graph have bounded size with high probability by the same independent connected-set count. The union \(U\) of their cutoff neighborhoods has \(o_{\mathbb P}(n)\) vertices. Use exactly the cosine/sine cutoffs \(\chi_i\) and identity (9) of the unit-rate note; the absolute partition error is now \(O(A\Delta/R^2)\). The bulk vector's energy is precisely \(Q_a(\chi_0 f)\), because \(\chi_0\) vanishes at both endpoints of each bad edge. For a real unit \(f\perp{\bf1}\) this is at least \(\lambda_2(L_a)(\|\chi_0 f\|^2-|U|/n)\).

Each component test fits in the interior of a radius-\(R_n\) ball for all sufficiently large \(n\). On that ball use the conservative further clipping \(w_e^-=\min(\widetilde w_e,h_e^2)\), which can only decrease its energy. Its rounded deficit is
\[
        h_e-\sqrt{w_e^-}=(h_e-\sqrt{\widetilde w_e})_+
                     \le(\sqrt{a_e}-\sqrt{W_e})_+ .
\]
On a good edge the left side is zero, and on a bad edge the inequality uses \(h_e\le\sqrt{a_e}\). Thus the clipped rounded cost satisfies the simultaneous true ball bound (3), \(b_H+\eta\), independent of how the component was selected. The component form is consequently at least
\((A_n^a-4\Delta\sqrt{A\eta})\|\chi_i f\|^2\)
by the budget modulus and clipping monotonicity. Sum all vectors, subtract the cutoff error, and pass to the actual weights at cost \(\le2\Delta\epsilon\). First let \(n\to\infty\), then \(\epsilon,\eta\downarrow0\) and \(R\to\infty\), to conclude the matching lower bound. Finally the base eigenvector upper test has uniformly bounded third moments, even when the base gap is zero, by Jensen and \(\sum_e(\nabla_e f)^2\le2\Delta\). This upgrades convergence to \(L^2\) and gives the conditional posterior conclusions as in the unit-rate proof.
