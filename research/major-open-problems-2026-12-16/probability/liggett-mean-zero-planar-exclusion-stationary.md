# Stationary measures of centered finite-range exclusion in the plane

## Statement and exact source

Let \(p\) be a finitely supported jump law on \(\mathbb Z^2\) with \(\sum_z zp(z)=0\), whose support generates \(\mathbb Z^2\). For the continuous-time simple exclusion process with rate \(p(y-x)\) from an occupied \(x\) to a vacant \(y\), **every stationary law is exchangeable**, and conversely every exchangeable law is stationary. In particular the stationary laws are exactly mixtures of the homogeneous Bernoulli product laws. Neither symmetry of the rates nor translation invariance of the stationary law is assumed.

This answers the planar finite-range case of [Liggett's 2012 open-problem list, Exclusion Problem 3](https://www.math.ucla.edu/~tml/open.pdf#page=3), which asks for exchangeability in all dimensions under mean zero. Liggett credits the one-dimensional theorem and the symmetric case in every dimension. [Bramson–Liggett (2005), Sections 5–6](https://arxiv.org/pdf/math/0602098#page=15) study the higher-dimensional problem with directional homogeneity, in particular their zero-projected-drift case; the result here does not impose directional homogeneity. The unrestricted higher-dimensional and planar infinite-range cases are not asserted. A targeted priority search did not locate an earlier general centered finite-range planar classification; that is not a novelty certificate.

## 1. Finite-support centering as local Eulerian generators

Ignore a possible atom at zero, which has no effect. Write \(z_1,\ldots,z_k\) for the nonzero increments. The compact polytope
\[
 \left\{a\in\mathbb R_{\ge0}^k:\sum_i a_i=1,\quad \sum_i a_i z_i=0\right\}
\]
has rational vertices. Thus the normalized rate vector is a finite convex combination of rational normalized vectors, and before normalization the rates are a nonnegative combination of nonnegative integer vectors \(m^{(j)}\) with \(\sum_i m^{(j)}_i z_i=0\). For each such integer vector list its increments with their multiplicities, in any fixed order, to obtain a closed directed lattice walk. Take its directed edges with multiplicities as a finite Eulerian edge multiset \(c\), and weight all its translates by the corresponding constant. Summing the exclusion clocks on these translates recovers exactly the rates \(p\): each increment in a walk contributes that clock once at every possible initial vertex. Repeated vertices and edges of the walk cause no problem.

For one local multiset \(c\) let \(V(c)\) be its vertex support, and let \(Q_c(\sigma,\tau)\) be the local transition rate between distinct occupancy patterns on \(V(c)\), before the positive walk weight. The local pattern chain itself is Eulerian: at any pattern the sum of outgoing rates minus incoming rates equals
\(\sum_{x\to y\in c}(\sigma_x-\sigma_y)=0\),
since the underlying directed multiset is Eulerian. This holds on the full pattern space; in each particle-number sector it gives uniform invariance. In particular the iid fair Bernoulli law is stationary for the full process. Explicitly it annihilates the generator on every cylinder function because each local cycle preserves the local uniform distribution conditional on its exterior. The same reasoning applies to every homogeneous Bernoulli product law.

## 2. Local entropy dissipation and flux through a cut

For a finite set \(T\supseteq V(c)\) and a law \(\mu\), define
\[
 D_c(T)=\sum_{\zeta\in\{0,1\}^{T\setminus V(c)}}\sum_{\sigma,\tau}
 Q_c(\sigma,\tau)
 \left(\sqrt{\mu_T(\zeta,\sigma)}-\sqrt{\mu_T(\zeta,\tau)}\right)^2 .
 \tag{1}
\]
It is monotone in \(T\) by the Cauchy–Schwarz inequality for Hellinger affinity on each fiber of a projection. For each of the finitely many multiset types, \(D_c(T)\) is bounded above independently of \(T\) and the translate: use \((\sqrt a-\sqrt b)^2\le a+b\) and the bounded local out- and in-rates.

Fix a stationary law \(\mu\) and first suppose all its finite marginals are strictly positive. This can be arranged by replacing \(\mu\) with its convex mixture with the stationary fair iid law. On a finite set \(S\), apply stationarity to the cylinder test \(f_S(\eta)=\log\mu_S(\eta|_S)\). For \(c\) entirely contained in \(S\) the contribution to \(\mathbb E_\mu L f_S\) from the unweighted local generator is at most \(-D_c(S)\): on each outside pattern the contribution is \(\sum_{\sigma,\tau} Q_c(\sigma,\tau)a_\sigma\log(a_\tau/a_\sigma)\), and
\[
 a_\sigma\log(a_\tau/a_\sigma)
 \le 2\sqrt{a_\sigma a_\tau}-2a_\sigma.
\]
After summing, equality of the in- and out-sums of \(Q_c\) gives the negative of (1). A multiset disjoint from \(S\) contributes zero.

Now let \(c\) cross the cut of \(S\), let \(T=S\cup V(c)\), and condition on each pattern \(\zeta\) on \(S\setminus V(c)\). Put \(a_\sigma=\Pr(\eta|_{V(c)}=\sigma\mid\zeta)\) and \(b_\sigma=\Pr(\eta|_{V(c)\cap S}=\sigma|_{V(c)\cap S}\mid\zeta)\); in particular \(1\ge b_\sigma\ge a_\sigma>0\). The conditional contribution is
\[
 \sum_{\sigma,\tau}Q_c(\sigma,\tau)a_\sigma
        \log\frac{b_\tau}{b_\sigma}
 =\sum_{\sigma,\tau}Q_c(\sigma,\tau)(a_\sigma-a_\tau)\log b_\tau .
 \tag{2}
\]
The equality uses balance of the local pattern chain, not reversibility. Since \(\log b_\tau\le0\), its positive terms can occur only for \(a_\sigma<a_\tau\). In that case
\[
 (a_\tau-a_\sigma)\log(1/b_\tau)
 \le 2|\sqrt{a_\tau}-\sqrt{a_\sigma}|\sqrt{a_\tau}\log(1/a_\tau)
 \le C|\sqrt{a_\tau}-\sqrt{a_\sigma}|.
\]
The constant is absolute. Cauchy–Schwarz over the finitely many local pattern transitions gives the conditional bound \(C_c [\sum_{\sigma,\tau}Q_c(\sigma,\tau)(\sqrt{a_\tau}-\sqrt{a_\sigma})^2]^{1/2}\), with \(C_c\) depending only on the finite multiset type. Averaging over \(\zeta\) and applying Jensen gives a contribution at most \(C_c \sqrt{D_c(T)}\). The inequality after combining all the contributions is continuous in the finitely many relevant \(\mu_T\) via (1); hence it extends by the stationary convex mixture to any stationary \(\mu\), including zeros in its finite marginals.

## 3. Planar recurrence forces zero production

Let \(B_R=[-R,R]^2\cap\mathbb Z^2\). Let \(w_c>0\) be the corresponding type weight and
\[
 D(R)=\sum_{V(c)\subset B_R} w_c D_c(B_R)
\]
over all translated multiset types with their multiplicities. This is nondecreasing, and \(D(R)\le C(1+R)^2\). Fix an integer \(L\ge1\) at least the maximum sup-norm diameter of a multiset. Every multiset that crosses \(B_R\) is contained in \(B_{R+L}\) and is not contained in \(B_{R-L}\); their number is \(O(1+R)\) since each has a vertex in a fixed-width boundary band. In fact multisets contained in \(B_R\) have nonnegative production, so no sign loss is incurred by ignoring extra multisets in the difference \(D(R+L)-D(R-L)\). With (2), stationarity, and projection monotonicity,
\[
 \begin{split}
 D(R)&\le\sum_{c\ {\rm crossing}\ B_R} w_c C_c\sqrt{D_c(B_R\cup V(c))},\\
 D(R)^2&\le C(1+R)\,[D(R+L)-D(R-L)]. \tag{3}
 \end{split}
\]
For the second line, the weighted sum of the squared constants over crossing multisets is \(O(1+R)\). Every crossing Hellinger term projected up to \(B_{R+L}\) is a term of that difference, because contributions from multisets already in \(B_{R-L}\) can only increase.

If \(D(R_0)>0\), set \(A_j=D(R_0+2Lj)\) and apply (3) at \(R_0+(2j+1)L\), using monotonicity in the middle. With an adjusted constant,
\[
 A_{j+1}\ge A_j\left(1+\frac{A_j}{C(1+j)}\right).
\]
Replacing \(A_j\) in the factor by \(A_0>0\) shows \(A_j\to\infty\) by divergence of the harmonic series. Then choose a fixed \(M>3C\) and \(j_0\) so \(A_j\ge M\) for \(j\ge j_0\). Iteration now gives \(A_j\ge c(1+j)^{M/C}\), by the product asymptotic for \(1+(M/C)/(1+j)\), contradicting \(A_j=O((1+j)^2)\). Thus all the local production vanishes. The one-dimensional finite-range adaptation is immediate and is not needed for novelty.

Let a directed supported edge and any finite set of additional observed sites be given. It belongs to a translated multiset of positive weight. Enlarge the observed set to a box containing that multiset. For any two box patterns differing by an allowed jump across the edge, (1) being zero makes their probabilities equal. The same equality gives invariance under the endpoint swap, including the reversed pair of patterns, even if the reverse jump has zero original rate. For equal occupations the swap is trivial. Hence \(\mu\) is invariant under the transposition of the endpoints of every supported edge. The underlying undirected graph is connected, so its edge transpositions generate all finite permutations (conjugate along finite paths). This proves exchangeability. The de Finetti representation gives the claimed characterization and its converse follows from stationarity of the homogeneous Bernoulli laws.
