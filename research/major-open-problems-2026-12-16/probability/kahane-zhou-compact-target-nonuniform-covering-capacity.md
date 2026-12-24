# Higher-dimensional compact-target covering with nonuniform centres

This is a companion to the [Haar compact-target capacity theorem](kahane-zhou-compact-target-covering-capacity.md). It retains the spatially varying covering intensity inside each cell; replacing it by a global density minimum would not give the result below. [Fan–Karagulyan 2019](https://arxiv.org/abs/1910.08056) and [Anttila–Myllyoja 2026, Theorems 1.1 and 2.1](https://arxiv.org/html/2601.11470v1) obtain nonuniform covering results in dimension one, the latter for arbitrary centre measures. [Anttila–Myllyoja, discussion following Theorem 2.4](https://arxiv.org/html/2601.11470v1#S2) identify the higher-dimensional necessity obstruction to directly using their proof. [Zhou 2026](https://arxiv.org/html/2609.02156v1) treats the Haar full-torus ball problem. Here the exact asserted scope in \(d\ge2\) is the following two classes; no claim is made for singular centre measures.

## 1. Two classes and an exact capacity

Let \(F\) be any fixed nonempty compact target.

* On the flat torus, the centre law \(\eta=f\,dm\) has any Borel density satisfying \(0<f_-\le f\le f_+<\infty\) a.e. Marks are arbitrary uniformly fat small convex bodies as in the Haar companion.
* In Euclidean space, the centre law has a density between \(f_->0\) and \(f_+<\infty\) a.e. on a bounded measurable \(D\) and is zero off \(D\). Suppose \(F\subseteq\overline D\) and \(D\) contains, at every \(x\in F\), a solid interior cone at \(x\) of a common positive height and opening, with axis allowed to depend on \(x\). Marks here are Euclidean **balls** of sufficiently small diameter. In particular any compact convex body with nonempty interior is allowed as \(D\), including targets on its boundary: the convex hull of each \(x\) and a fixed inball supplies the common cone (and near the inball centre a full small ball is available).

In either case take Poisson centres and independent marks with intensity \(\eta(dx)\nu(dC)\), where the mark intensity is finite at diameters bounded away from zero. Let \(R\) be the uncovered set, \(A_x(C)=x-\operatorname{int}C\) the covering-centre set at \(x\), and define
\[
 H_\eta(x,y)=\int\eta\big(A_x(C)\cap A_y(C)\big)\,\nu(dC),\qquad
 \operatorname{Cap}_{H_\eta}(F)
 =\left[\inf_{\mu\in\mathcal P(F)}\iint e^{H_\eta(x,y)}d\mu(x)d\mu(y)\right]^{-1}.
\]
Then \(\operatorname{Cap}_{H_\eta}(F)\le\Pr(R\cap F\ne\varnothing)\le C\operatorname{Cap}_{H_\eta}(F)\), with \(C\) depending only on the indicated uniform geometric and density bounds. Arbitrarily-small-grain coverage of \(F\) is almost sure iff the capacity is zero. For one iid centre of law \(\eta\) per deterministic nested decreasing homothet in the first case, or per decreasing ball radius in the second, the same iff holds for limsup coverage, with the integral defining \(H_\eta\) replaced by a sum. Omitting finitely many larger grains has no effect on any limsup criterion.

## 2. The geometric inputs, including boundary balls

Write \(r=\operatorname{diam}C,\ v=|C|\), and let \(t\) denote the ambient distance between \(x,y\in F\). The proofs below use, uniformly in the marks,
\[
 \begin{split}
 c v\le\eta(A_x(C))\le C v,\qquad
 \eta(A_x(C)\mathbin\triangle A_y(C))\le C v\,t/r,\\
 \eta(A_x(C)\mathbin\triangle A_y(C))\ge c v\,t/r\quad(0<t<r).
 \end{split} \tag{1}
\]
There is no intersection of positive \(\eta\)-mass for \(t\ge r\). In addition, the set of centres eroded by a cell radius \(\rho\le c_0r\) has \(\eta\)-measure at least \(c v\), and its loss relative to \(\eta(A_x(C))\) is at most \(C\rho v/r\).

On the torus the translated grain volume bounds and the erosion statements follow from comparability of \(\eta\) and Haar and the fat inball as in the Haar companion. The symmetric difference has upper bound \(2t\) times the \((d-1)\)-volume of the projection of \(C\) perpendicular to the displacement, by slicing; that projection has volume \(O(r^{d-1})=O(v/r)\). The lower bound follows from the same slicing bound \(|C\cap(C+z)|\le v(1-t/r)_+\) used in the Haar case.

For balls in \(D\), the common interior cone gives the lower ball mass and lower mass after erosion; the ball shell bound and \(f_+\) give both upper losses as before. Here is the lower symmetric-difference bound even at boundary targets. Put \(R_0=r/2\), \(e=(y-x)/t\), and choose, inside the angular part of the uniform cone at \(x\), a subcap of universally positive area on which \(v'\cdot e-t/(2R_0)\) has a fixed sign and magnitude at least \(\delta>0\). Such \(\delta\) is uniform: on the closed half-sized angular cap, the oscillation of \(v'\mapsto v'\cdot e\) has a positive minimum over unit \(e\), by compactness, since no nonzero linear functional is constant on an open spherical cap for \(d\ge2\). Choose a sufficiently small neighborhood of one of two separated values, still within the full cap. On the spherical points \(x+R_0 v'\), the difference \(|x+R_0v'-y|^2-R_0^2\) therefore has magnitude at least \(2\delta R_0 t\) and constant sign. This sign persists through a radial interval of length \(c t\) inward if the sign is positive, outward if negative, since \(t\le2R_0\) and the radial derivative is \(O(R_0)\) there. The interval stays between \(R_0/2\) and \(2R_0\) and within the common cone height for small enough marks. The resulting inner or outer sector is in exactly one of the two balls and lies in \(D\), so its volume is at least \(c R_0^{d-1}t\). This proves the lower bound in (1). The argument is for balls at the boundary, not for general convex marks clipped by \(D\).

## 3. Weighted packets and the same tree comparison

Use the decreasing volume parameter \(s\), packets \(I_k\) at scale \(\ell_k\), and \(S(a)=\int_0^a ds/r(s)\) from the Haar companion. If \(\kappa_{r(s)}\) is the conditional shape law under the volume-weighted mark measure, let
\[
 a_x(s)=\int_0^s\!\int\frac{\eta(A_x(C))}{v(C)}\,\kappa_{r(v')}(dC)\,dv' .
\]
Thus \(c\le a_x'(s)\le C\), and (1) gives \(|a_x(s)-a_y(s)|\le C t S(s)\). At scale \(k\) choose a deterministic representative \(\xi_Q\in Q\cap F\) for each relevant labelled dyadic cell; its distance from every point of the cell is at most the cell diameter. The upper erosion loss accumulated up to any block in \(I_k\) is \(O(\ell_k S(s))=O(1)\). A live cell has probability at most \(C e^{-a_{\xi_Q}(s)}\) after mass \(s\) has been revealed; the probability of killing a whole cell in a block of volume mass \(b\le1\) is at least \(c b\). Here the small dyadic factor in cell side is chosen to satisfy the erosion condition uniformly. The cellwise reciprocal estimate of the Haar companion now assigns a resistance at least
\[
 c b e^{a_{\xi_Q}(s)}\quad\text{for a block starting at }s,\qquad
 c'W_{k,Q},\quad W_{k,Q}=\int_{I_k}e^{a_{\xi_Q}(s)}\,ds,\quad\text{for the packet},
\]
because \(a'_{\xi_Q}\le C\) makes the integral over a block of length at most one comparable to \(b e^{a_{\xi_Q}(s)}\). Thus if \(P=\Pr(R\cap F\ne\varnothing)>0\), the same finite-network then compact-flow argument yields a probability law on nested labelled paths, with masses \(\theta_{k,Q}\) and
\[
 \sum_k\sum_Q W_{k,Q}\theta_{k,Q}^2\le C/P. \tag{2}
\]
None of the positive-association argument changes: each new marked Poisson cloud is independent of the past under the new intensity and still associated by insertion.

For the energy comparison put \(m_{xy}(s)=(a_x(s)+a_y(s))/2\), with derivative between \(c\) and \(C\). Let \(s_t\) be the mass of marks of diameter larger than \(t>0\). By (1) and the symmetric-difference identity,
\[
 H_\eta(x,y)\le m_{xy}(s_t)-c t S(s_t).
\]
Since \(e^{m_{xy}(s_t)}-1=\int_0^{s_t} m_{xy}'(s)e^{m_{xy}(s)}ds\), and \(t/\sigma(s)\le1+t S(s_t)\) for \(s<s_t\), the packet estimate becomes
\[
 e^{H_\eta(x,y)}
 \le 1+C\sum_k e^{-c' t/\ell_k}\int_{I_k}e^{(a_x(s)+a_y(s))/2}\,ds. \tag{3}
\]
It also holds for \(t=0\) directly by integrating the bounded derivative. For \(x\in Q\) and \(s\in I_k\), (1) and \(\ell_k S(s)\le1\) make \(a_x(s)-a_{\xi_Q}(s)\) uniformly bounded. Apply the same exponential-grid row sum bound as in the Haar theorem at each \(s\), now to the cell masses \(\theta_{k,Q}\exp(a_{\xi_Q}(s)/2)\). Integration over each packet compares the energy of the pushed-forward path law to \(1+C\sum W_{k,Q}\theta_{k,Q}^2\). With (2), its energy is at most \(C/P\), proving the upper probability bound. This weighted Schur comparison uses the full nonuniform overlap kernel.

## 4. Lower bound and fixed counts

For any target probability \(\mu\), the mass
\[
 \int e^{a_x(s)}{\bf1}\{x\text{ not yet covered through }s\}\,d\mu(x)
\]
has mean one and second moment given exactly by the energy with the overlaps truncated at \(s\), by the inhomogeneous two-point Poisson void formula. This proves the lower probability bound by the second-moment inequality and compactness as before. Deleting any positive-diameter prefix changes \(H_\eta\) by a bounded amount; the arbitrarily-small-grain statement follows by the same countable tail and zero-one arguments.

For fixed counts the positive-capacity half uses the one-centre factors with \(p_n(x)=\eta(A_x(C_n))\) and \(u_n(x,y)=\eta(A_x(C_n)\cap A_y(C_n))\). Normalize the uncovered mass pointwise by \(\prod_n(1-p_n(x))^{-1}\) over the revealed indices. The two-point factor
\[
 \frac{1-p_n(x)-p_n(y)+u_n(x,y)}{(1-p_n(x))(1-p_n(y))}
\]
has logarithm at most \(u_n(x,y)+O(v_n^2)\), uniformly once \(C v_n\) is small, because \(p_n(\cdot),u_n\le C v_n\). If \(\sum v_n^{4/3}<\infty\) the error is bounded, so the second moment yields positive probability of failure and the limsup event is zero-one. Capacity zero transfers from the retained Poisson model by the same sparse reserve and increasing-rank coupling, sampling the iid centre sequence from \(\eta\). Nested shape inclusion at each matched centre is the only shape requirement for this coupling.

If \(\sum v_n^{4/3}=\infty\), use the same summable net argument at the indices \(v_n\ge n^{-\beta}\), \(3/4<\beta<1\), now taking net points in \(F\). Each point has a centre neighborhood of size at least \(c v_n\) guaranteeing coverage of the net cell by an earlier grain, using the inball and the uniform centre mass in the first case or the interior cone in the second. Hence limsup coverage of \(F\) holds. Also for \(t\le c_0 r_n\), (1) and the lower one-point bound give \(u_i(x,y)\ge c v_i\) for all \(i\le n\), choosing \(c_0\) small. Every target probability puts at least \(c'v_n\) pair mass on such distances by a bounded ambient grid and Cauchy–Schwarz. This makes its energy at least \(c'v_n e^{c n v_n}\) along those indices, and therefore infinite. Both halves of the iff hold also in this case.
