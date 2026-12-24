# A finite-particle obstruction to Wu’s empirical Markov equation

Research draft, 18 December 2026; independently checked within the project, not externally refereed. [Wu (2019), Problem 2, printed p. 316](https://pubsonline.informs.org/doi/pdf/10.1287/stsy.2019.0049#page=2) asks for a Markovian SDE for the empirical fluctuation field before passing to the limit. The distinction between such an equation for the **actual finite-particle process** and a Markov equation for its **limit** matters: a bounded smooth interaction already makes the actual current-empirical closure impossible at every size. Here is a classification in that example for arbitrary compactly supported interaction-matrix priors. It also gives explicit sufficient memory variables for a Markov lift.

## 1. Exact statement

Fix \(n\ge2\), \(q_i(t)=\tanh U_i(t)\), and a real \(n\times n\) matrix \(P\) drawn once, independently of the Brownian noises, from a compactly supported prior \(\nu\). Observe
\[
 dU_i=dW_i,\qquad dY_i=(Pq)_i\,dt+dV_i,\qquad
 U_i(0)=Y_i(0)=0,\qquad M_t=\frac1n\sum_{i=1}^n\delta_{(U_i(t),Y_i(t))}.
 \tag{1}
\]
All Brownian coordinates are independent before observing the drift. Let \(\bar\nu\) be the prior obtained by conjugating the matrix by an independent uniform permutation matrix.

**Theorem.** The process \(M\) is Markov, even allowing time dependence in its putative transitions, if and only if \(\bar\nu\) is a point mass. Equivalently, \(P\) is deterministic and commutes with every permutation matrix. If this fails, at every positive time strictly before the observation horizon the conditional infinitesimal drift of one fixed bounded smooth empirical test is not a function of \(t,M_t\).

In Wu's model (4) take \(P=D^{-1}A\), with the symmetric Erdős–Rényi graph, self loops, and actual degree normalization; the interaction is \(b((u,y),(u',y'))=(0,\tanh u')\). For every \(n\ge2\) and every \(p_n\in(0,1)\), the support contains at least two matrices and \(M\) is not Markov. The result also applies to the unlabeled empirical process of any fixed graph whose normalized interaction matrix does not commute with all permutations, even if this graph is known. Subtracting the deterministic mean-field flow and applying any nonzero deterministic normalization is invertible at each time, so does not change the finite-process conclusion. In this paragraph \(M_t\) is the time-\(t\) marginal empirical measure, not the single completed empirical path measure.

## 2. The history posterior survives forgetting labels

We can replace \(\nu\) by \(\bar\nu\) throughout, because simultaneously relabeling all particles and noises does not change any unordered trajectory observation. Hence assume the prior is invariant under conjugation. Work first under a reference law with all \(U,Y\) independent standard Brownian motions. Put
\[
 S_{ij}=\int_0^t q_j(s)\,dY_i(s),\qquad C=\int_0^t q(s)q(s)^\top\,ds.
\]
The conditional-graph path likelihood relative to this reference is
\[
 L_P=\exp\{\langle P,S\rangle_{\mathrm F}-\tfrac12\operatorname{tr}(PCP^\top)\}.
 \tag{2}
\]
This is just Gaussian drift likelihood conditional on the first-coordinate paths, or bounded-drift Girsanov. The actual annealed path law on any finite interval is equivalent to reference; given the labeled history, the matrix posterior is the prior tilted by (2), divided by its integral. The finitely many label permutations transport the score and covariance by conjugation, so the posterior is likewise equivariant, with measurable versions simultaneously outside a common null set. The stochastic integrals can be taken as Borel path functionals by step approximations and an almost-sure subsequence.

The reference planar coordinate paths never meet after time zero: for each pair their difference is a scaled planar Brownian motion, which does not hit a point when started away from it. Applying this fact after any positive rational start time proves the assertion from the common zero start, and equivalence transfers it to (1). On \((0,t]\), a noncolliding ordered path is determined by its unordered empirical history up to **one** permutation: for each two lifts the assignment agrees locally in time by continuity and separation, hence is constant on this connected interval. For measurability, the noncolliding set is Borel, by taking minima of pair distances on the countably many intervals \([t/k,t]\). Restrict to paths lexicographically labeled at time \(t\). The history map on this Borel set is now Borel and injective into the Polish space of continuous empirical paths, and has a Borel inverse on its image by the Borel injection theorem. Thus any symmetric predictive quantity from the labeled history is measurable with respect to the unordered history.

## 3. Why the history dependence is strictly nonzero

Given \(U_{[0,t]},Y(t)\) under the reference law, the score \(S\) is a Gaussian matrix whose rows are independent Brownian-bridge integrals plus deterministic shifts. Their common covariance is the Gram matrix of \(q_j-\frac1t\int_0^t q_j(s)\,ds\) in \(L^2[0,t]\). It is positive definite almost surely: if a linear combination of the centered functions vanished, the same linear combination of \(q_j\)'s would be constant by continuity, and the constant is zero at time zero. The vectors \(q(s_1),\ldots,q(s_n)\) at any fixed strictly increasing positive times \(s_i\le t\) span \(\mathbb R^n\) almost surely. Indeed, before applying coordinatewise \(\tanh\) their joint Gaussian law has a density, and applying the smooth diffeomorphism onto the open cube still gives a density; the determinant-zero set has Lebesgue measure zero. Consequently the conditional score has full support in \(\mathbb R^{n\times n}\). The same is true after tilting to the actual annealed law, because the mixture likelihood is a finite positive function of \(S,C\).

Use the symmetric test \(F(X)=n^{-1}\sum_i \tanh U_i\,\tanh Y_i\) for \(X=((U_i,Y_i))_{i=1}^n\). Its generator for fixed \(P\) is
\[
 L^{\mathrm{gen}}_P F(X)=\tfrac12\Delta F(X)+a(P,X),\qquad
 a(P,X)=n^{-1}\sum_i q_i\,r_i\,(Pq)_i,\qquad r_i=\operatorname{sech}^2 Y_i.
 \tag{3}
\]
Suppose that two distinct matrices \(P_1,P_2\) are in the prior support. For \(\Delta P=P_1-P_2\), \(\sum_i r_i q_i(\Delta Pq)_i\) is a nonzero polynomial in \((r,q)\): the coefficient of \(r_i\) for a nonzero row is the nonzero polynomial \(q_i(\Delta Pq)_i\). The possible values include the open set \((0,1)^n\times(-1,1)^n\); hence there is a nonempty open endpoint event on which \(a(P_1,X)\ne a(P_2,X)\). This event has positive probability under the reference Gaussian endpoint law and therefore under the actual law. On it the same functional is nonconstant under the prior, by continuity in \(P\) and the definition of support, and also under every tilt (2).

Now fix one such endpoint and a first-coordinate history with positive definite score covariance. Write \(a(P,X)=\langle P,K\rangle_{\mathrm F}\) with \(K_{ij}=n^{-1}q_ir_iq_j\) determined by the endpoint. The posterior mean of \(a(P,X)\) is a continuous function of \(S\). Varying \(S\) along \(S+uK\) differentiates this mean to the strictly positive posterior variance of \(a(P,X)\), by (2) and compact support. Thus it is **not constant** as a function of \(S\). Full conditional Gaussian support (and equivalent tilted support) implies that the random posterior mean cannot be measurable with respect to \(U_{[0,t]},Y(t)\). In particular it is not measurable with respect to just \(M_t\).

Finally let \(\mathcal H_t=\sigma(M_s:0\le s\le t)\). By the equivariant posterior and noncolliding history lifting, the labeled-history posterior average of (3) is \(\mathcal H_t\)-measurable, so is also its conditional expectation given \(\mathcal H_t\). By Itô's formula and bounded continuity of (3), this is the \(L^1\) limit, as \(h\downarrow0\), of
\[
 h^{-1}\,\mathbb E[F(X_{t+h})-F(X_t)\mid\mathcal H_t].
\]
In a time-inhomogeneous Markov process all these quotients would be \(\sigma(M_t)\)-measurable; so would their \(L^1\) limit. The Laplacian term in (3) is already an empirical observable. The nonmeasurability of the posterior drift gives the contradiction.

If instead \(\bar\nu\) is a point mass, its matrix commutes with permutations. The labeled diffusion semigroup preserves symmetric functions, because the initial-value diffusion law relabels equivariantly from every deterministic labeled state. Therefore its permutation quotient \(M\) is Markov. Finally, a mixture of conjugates can be a point mass only if the original matrix is already deterministic and every conjugate equals it, proving the stated equivalence.

## 4. A closed augmented equation, and what this does not rule out

The observation filtration still has a finite-dimensional Markov lift. Write \(\mathsf P(S,C)\) for the posterior mean matrix using (2). Then the labeled observation law has the closed innovation equation
\[
 dU_i=dW_i,\qquad dY_i=(\mathsf P(S,C)q)_i\,dt+d\widehat V_i,\qquad
 dS_{ij}=q_j\,dY_i,\qquad dC_{jk}=q_jq_k\,dt .
\]
The jointly observed martingale noise after subtracting projected drift has identity bracket and is Brownian. The posterior mean is smooth in \(S,C\), with bounded first derivatives by compact support and the covariance differentiation formula, so the augmented coefficients are bounded Lipschitz. This lift uses history variables; it is not an equation closed in \(M_t\). A Markov process reproducing only the one-time marginals of \(M_t\) would not contradict the theorem either.

The distinction from a limiting fluctuation equation is essential. [Coppini–Luçon–Poquet (2023)](https://doi.org/10.1214/23-EJP1038) obtain fluctuation equations for a different ER normalization and include additional edge fields; [Shkolnikov–Yeung (2026), Theorem 2.4 and Example 2.6(b)](https://arxiv.org/pdf/2607.07598#page=9) prove a limiting fluctuation theorem that includes a degree-normalized ER regime. The [sharp-threshold companion](../s0738-wu-erdos-renyi-fluctuation-threshold/PROOF.md) credits that result and separates its scope from the actual ER sharpness example. The present theorem concerns exact finite-particle state and path laws; it does not rule out a Markovian limiting SPDE, asymptotic closure, or an equation retaining more state.
