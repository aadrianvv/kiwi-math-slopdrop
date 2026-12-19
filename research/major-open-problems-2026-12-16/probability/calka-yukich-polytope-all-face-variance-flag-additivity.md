# Flag-additive covariance for the full face vector and volume of arbitrary polytopes

[Calka's Oberwolfach report (2015), printed p. 3197](https://publications.mfo.de/bitstream/handle/mfo/3503/OWR_2015_56.pdf?isAllowed=y&sequence=1#page=19) explicitly leaves open whether the variance is asymptotically additive over the flags of a general polytope. [Calka–Yukich, Remark (vi), printed p. 5](https://arxiv.org/pdf/1601.08025#page=6) list the two flag-region obstacles for \(f_j\) and volume. Their Theorems 1.3–1.4 give exact variance constants in simple polytopes; [Bárány–Reitzner](https://arxiv.org/pdf/1010.3582#page=2) give marginal Poisson CLTs for general polytopes, not the exact constants. The [facet-and-volume flag proof](calka-yukich-polytope-variance-flag-additivity.md) handles those two statistics via direct covariance of cap-window scores. Here an add-one variance representation gives **every face dimension and volume**, including joint covariance: one need not localize the entire incident star of an arbitrary face.

Let \(P\) be any fixed full-dimensional polytope in \(\mathbb R^d,\ d\ge2\), let \(F(P)\) count its maximal proper flags, and let \(P_n\) be the hull of either \(n\) uniform iid points or a mean-\(n\) uniform Poisson sample in \(P\). Put \(Z_n=n(|P|-|P_n|)/|P|\). There is a universal positive-semidefinite matrix \(\Gamma_d\) such that, in either model,
\[
 \frac{\operatorname{Cov}\big((f_j(P_n))_{j=0}^{d-1},Z_n\big)}
                        {(\log n)^{d-1}}
                 \ \longrightarrow\ F(P)\Gamma_d .                \tag{1}
\]
Here \(\operatorname{Cov}\) means the whole covariance matrix of the vector. The diagonal is \(1/d!\) times the constants \(F_{j,d},V_d\) in Calka–Yukich's Theorems 1.3–1.4. In particular every diagonal entry is positive. We do not assert positive definiteness: the face numbers of simplicial polytopes have deterministic relations. The proof gives an orthant integral for the matrix, and works with the actual fixed-count covariance, not a Poisson approximation assumed at that scale.

## 1. Add-one changes, cap labels and uniform moment bounds

We use two elementary geometric lemmas from the [facet-and-volume flag proof, §§1, 3](calka-yukich-polytope-variance-flag-additivity.md). Recall their content. At a cap, start at a minimizing vertex \(v\) and greedily choose a vertex-difference basis in increasing order of the linear cap costs. In depth coordinates \(b_i=2^{-j_i}\), \(0\le j_1\le\cdots\le j_d\), every cap and its section lie in an outer box \(U_b\) of side scales \(b_i\) in that basis. A deterministic inner box of mass at least \(c\prod b_i\) lies strictly in the cap. There are finitely many basis choices at each \(b\). Even for different bases or centers,
\[
       \mu(U_b\cap U_c)\le C\prod_i\min(b_i,c_i),\qquad
                                  \mu=|P|^{-1}dx|_P.                \tag{2}
\]
This follows by enclosing the translated boxes in ellipsoids and comparing ordered eigenvalues of the sum of their inverse-shape matrices. If \(b_1\) and all ratios \(b_{i+1}/b_i\) are sufficiently small, the greedy spans are a maximal flag \(\mathcal F\). The canonical basis \(E=(e_i)\) of the flag joins \(v\) to one vertex in each successive \(F_i\setminus F_{i-1}\), with \(F_d=P\). Its canonical depths are comparable to the greedy depths. In this basis every vertex of rank \(i\) (last nonzero coordinate \(i\)) has positive \(i\)-th coordinate, because \(F_{i-1}\) is a supporting facet of \(F_i\). Hence if positive cap costs in this basis increase with sufficiently large successive ratios, the canonical basis puts the cap at that same greedy flag, and the canonical coordinate cap bounds hold as well. These lemmas use only finitely many vertex coordinates of the fixed \(P\).

Let \(W_n\) be any fixed real linear combination of the entries in (1), with the coefficient \(n/|P|\) in \(Z_n\) kept fixed even for configurations with one less or one more point. At a full-dimensional simplicial sample hull in general position let \(D_xW_n\) denote its change on inserting \(x\). The old facets strictly visible from \(x\) determine all these changes. Their ridges incident to exactly one visible facet are the horizon, and the new facets cone these ridges to \(x\). An old \(j\)-face is lost exactly when it lies in the visible complex and in no horizon ridge. Indeed if it is incident to both a visible and an invisible facet, the graph of incident facets connected across ridges containing that face is connected: it is the vertex graph of its polar dual face. Therefore such a face lies in a ridge separating the two kinds. Conversely a retained invisible facet retains all its faces, and any face of a new facet not containing \(x\) is already a face of a horizon ridge. New \(j\)-faces are precisely the faces containing \(x\) from cones over the horizon (include \(x\) itself for \(j=0\)); if there is no visible facet, there is no change. Volume change is the sum of the pyramids from \(x\) to the visible old facets, with the sign reversed for \(Z_n\), since their interiors partition the added region. These rules prove the bound
\[
 |D_xW_n|\le \sum_b G_b(x),
\]
where \(G_b(x)\) may be taken as \(C(1+z_b)\) times the number of visible old facets at depth \(b\), over the finitely many basis choices, and \(z_b=n\prod b_i\). Indeed the visible complex contains at most a dimensional constant times that many faces or new cones, and each scaled pyramid volume is at most \(C z_b\) from the outer box (which also contains \(x\)). Hull deficiency at Poisson size less than \(d+1\) can be included as an additional derivative term of exponentially small integrated second moment, using the polynomial bound on all scores. Henceforth estimates omit that negligible term.

In each basis-specific summand of \(G_b(x)\), the point \(x\) must lie in \(U_b\) and the sample must avoid the inner detector. Given emptiness, candidate counts are bounded by \(C(1+N_{U_b})^d\), where \(N_{U_b}\) is the local point count. For every fixed \(p\ge2\), in the Poisson model or for \(n-1\) independent observations,
\[
  \big(\mathbb E |G_{b,\mathrm{basis}}(x)|^p\big)^{1/p}
              \le C_p {\bf1}_{x\in U_b}(1+z_b)^{d+1}e^{-c_p z_b}.  \tag{3}
\]
For fixed count, expand the integer moment into factorial powers of the points outside the detector; all indices not used in that moment avoid the detector. This proves the claimed exponential without conditioning on a possibly large fixed-count detector mass.

Useful integrated consequences follow directly. By (2) and Cauchy–Schwarz, the \(\int n\,d\mu(x)\) pairing of the bounds in (3) at \(b,c\) is at most
\[
 C\,\psi(z_b)\psi(z_c)2^{-\sum_i|j_i-j'_i|/2},
       \qquad \psi(z)=z^{1/2}(1+z)^{d+1}e^{-cz}.                    \tag{4}
\]
Sum in \(j'\) and then in total depth \(\sum j_i\) about \(\log_2 n\). The sum is \(O((1+\log n)^{d-1})\); \(z_b<T^{-1}\) or \(z_b>T\) loses a power of \(T\) in the normalized \(\limsup\), and bounded \(j_1\) or any bounded adjacent gap loses one log power. This uses the \(O((1+s)^{d-1})\) unit-strip count at total log depth \(s\), or \(O((1+s)^{d-2})\) after fixing a bounded coordinate/gap. Also, by integrating the sum of the \(L^2\) bounds (3) first in \(x\), using \(\mu(U_b)\le C z_b/n\),
\[
             \int \sqrt{\mathbb E|D_xW_n|^2}\,d\mu(x)
                         = O((1+\log n)^{d-1}/n).                 \tag{5}
\]

## 2. Anchor flags and negligibility of the complement

Take small fixed \(a_*,g_*>0\) and a flag \(\mathcal F\) with canonical \(E=(e_i)\) at \(v\). Its anchor charts are points \(x=v+E a\) such that
\[
 0<a_1<a_*,\qquad 0<a_{i+1}<g_*a_i,\qquad
 L^{-1}\le z_x:=n D_{\mathcal F}\prod_i a_i\le L,\qquad
 D_{\mathcal F}=|\det E|/|P|.
\]
For \(a_*\) small these entire sets are in \(P\): all coordinates are positive with sum less than one, so they lie in the simplex on \(v,v+e_i\). The flag anchor regions are disjoint if the constants are sufficiently small. Different vertices are separated by \(a_*\). At a common vertex and first differing span \(i\), choose a covector annihilating the second \(i\)-span but not the first. It kills both common \((i-1)\)-spans, so its value in the first chart has magnitude \(\ge c a_i\) by strict hierarchy, whereas its second-chart value is \(O(a'_{i+1})\). Reversing the roles gives \(a'_i\le C a_{i+1}\). The two inequalities are incompatible for \(g_*\) small, uniformly over the finite flags.

Let \(B_{n,L}\) be the complement of the union of these regions. We claim, in either input law for the base configuration of (3),
\[
 \limsup_{n\to\infty}
       \frac{\int_{B_{n,L}}\mathbb E|D_xW_n|^2 n\,d\mu(x)}
                         {(\log n)^{d-1}}\le C L^{-\eta}             \tag{6}
\]
for some \(\eta>0\). Here is a deterministic collar argument that also controls the joint derivatives. Put \(\varepsilon=L^{-1/(4d)}\) and first consider only labels with \(L^{-1/4}\le z_b\le L^{1/2}\), \(b_1\) sufficiently small, and \(b_{i+1}/b_i\le c\varepsilon g_*\) for all \(i\). Other labels are negligible up to a power of \(L\) by (4), the bounded-gap exclusion being \(o((\log n)^{d-1})\) for each fixed \(L\). For these good labels the canonical coordinates \(\xi_i\) of a point in \(P\cap U_b\) have \(|\xi_i|\le C b_i\), because the change of basis respecting the flag is upper triangular and \(b_i\) are decreasing. In fact \(\xi_i\ge-C b_{i+1}\) (take \(b_{d+1}=0\)): there is an incident facet containing \(F_{i-1}\) but not \(F_i\), whose functional has first positive coefficient at \(i\), giving this bound from the later coordinate bounds. If every \(\xi_i\ge\varepsilon b_i\), the point lies in the canonical anchor region: the ratios and first scale follow from the good-label bounds with appropriately small constants, and \(z_x\) is between \(c\varepsilon^d z_b\) and \(Cz_b\), hence in \([L^{-1},L]\) for large \(L\). Thus the complement in a good window has \(\mu\)-mass at most \(C\varepsilon\prod b_i\), the mass of its coordinate collars.

For a pair of labels with the first good, bound the intersection with \(B_{n,L}\) by the minimum of this collar bound and (2). The geometric mean of those two bounds gives, in place of (4), an extra \(C\sqrt{\varepsilon}\) and half the relative exponential decay, with single \(z_b,z_c\) powers \(3/4,1/4\) in place of \(1/2,1/2\). Both powers are positive, so the same summation is valid. For the other pairs use the bad-label tail estimate for the first label, with the second summed freely. Cauchy–Schwarz in (3) then proves (6).

## 3. Orthant local law for the add-one change

Fix a flag and an anchor \(x=v+Ea\). Rescale by \(H_i=\xi_i/a_i\), so \(x\) becomes \(\mathbf 1\). When \(a_1\to0\), \(a_{i+1}/a_i\to0\), and \(z_x=z\) stays in \([L^{-1},L]\), the rescaled body tends locally in Lebesgue indicator \(L^1\) to \(\mathbb R_+^d\). Indeed an incident facet inequality in these coordinates has first positive coefficient at some \(i\); divide by \(a_i\) to get \(H_i\ge0\) in the limit. Every such index occurs, and nonincident facet inequalities hold automatically on bounded windows. This is the same geometric flag limit as in the direct facet proof. A rescaled bounded region has probability \(z/n\) times its volume intersected with this scaled body. Thus on every fixed window the Poisson process tends to homogeneous intensity \(z\) in the orthant. The corresponding independent binomial observations, with number of observations divided by \(n\) tending to \(t\), tend on these windows to intensity \(tz\), by their Poisson count limit and the conditional location law.

**Localizing the change rather than a full star.** For \(R\ge2\) and small fixed \(\delta>0\), require old points in each of \(d+1\) boxes in the \(H\)-chart. The first box has every \(H_i\in[R,(1+\delta)R]\). For each \(i\) a further box has \(H_i\in[R,2R]\) and the other coordinates in \([\delta,2\delta]\). For fixed \(R\) these boxes are in the rescaled \(P\) for all sufficiently strict scales; their \(\sum a_i H_i<1\) makes this explicit. They have minimum volume \(cR\). Under either input law (and for each of the full configurations in a coupling with a shared past), the probability of failure is at most \(C e^{-c z R}\), uniformly as \(n\to\infty\).

If an old facet is visible from \(\mathbf 1\), express its empty side as \(q\cdot H<A\) with \(\|q\|_1=1\), \(A>\sum q_i=S\). All witness points satisfy \(q\cdot H\ge A>S\). From the first box obtain \(S\ge-2\delta\). From the \(i\)-th axial box obtain \(q_i H_i\ge S-2\delta\), hence \(q_i\ge-4\delta/R\). Sum the negative parts in \(\|q\|_1=1\) to get \(S\ge 1-8d\delta/R\ge 3/4\) for small \(\delta\), so every \(q_i\ge 1/(4R)\). Also \(A\le (1+\delta)R\) by the first witness. Thus in the orthant all visible caps and sections lie in a bounded window. In the actual polytope the original canonical costs \(q_i/a_i\) increase with arbitrarily large ratios as the hierarchy sharpens, uniformly for these \(q_i\) at fixed \(R\). They therefore select exactly this flag by §1, and its canonical cap bound gives all \(|H_i|\le C R^2\) for the entire cap and section, even far from the local origin. Consequently the collection of visible facets, and hence the exact change in every score by §1, is computed in a deterministic bounded window on the witness event. One may enumerate the local tuples and require their planes to have \(q_i\ge1/(4R)\), \(S<A\le(1+\delta)R\), ensuring there are no spurious exterior-supported candidates. These tests are continuous at a generic configuration: coincidences and points on a tested plane have probability zero, and the coefficient or height equalities are null by the conditional graph-plane coefficient density. For volume the new weight is \(z\) times the corresponding pyramid volume in this chart.

For completeness the unrestricted add-one changes have uniform higher moment bounds at all compact-depth anchors, so that one can remove the finite-window witness cutoff. The symmetric \(E\)-box about \(x\) with half lengths \(\delta_1 a_i\), for fixed small \(\delta_1>0\), lies in \(P\) by positivity and sum less than one of all its canonical coordinates. A cap containing \(x\), in particular every visible cap, contains at least half the volume of this box. The box overlap estimate (2), now for scales \(a_i\) and \(b_i\), forces \(\prod_i\min(a_i,b_i)\ge c\prod_i a_i\) for any eligible cap label; hence \(b_i\ge c a_i\) for every \(i\). Comparing products gives \(b_i/a_i\le C z_b/z_x\). For \(z_x\in[L^{-1},L]\), only \(O((1+\log^+ Z)^d)\) labels can then contribute with \(z_b\le Z\), uniformly in \(n,x\), and \(z_b\) is bounded away from zero. Dyadically sum the \(L^p\) bounds (3) over these possibilities. The exponential in \(z_b\) gives the desired uniform moments for every fixed \(p\). The same bound transfers to the limiting unrestricted changes: for each fixed \(R\) the bounded-window rule agrees with the actual change on witness success, and the rules agree for different successful window radii since they verify the same global visible facets. As \(R\to\infty\) the failure probability tends to zero, defining an orthant add-one variable with the same moment bounds by convergence/Fatou. This proves convergence of pairwise products in expectation for coupled base configurations sharing any specified fraction of their old sample. In this assertion the shared and independent parts converge on the deterministic windows separately; a union bound applies to their two marginal witness events.

## 4. Poisson and fixed-count variance identities

For Poisson input give observations independent uniform times in \([0,1]\). The [Last–Penrose martingale representation, Theorem 1.1](https://arxiv.org/pdf/1001.3972#page=3) and its predictable-integral isometry give exactly
\[
 \operatorname{Var}W_n
   = n\int_0^1\int_P
     \mathbb E[D_x W_n(\Pi_t+\Pi_{1-t}^{(1)})
               D_x W_n(\Pi_t+\Pi_{1-t}^{(2)})]\,d\mu(x)\,dt.        \tag{7}
\]
Here the past \(\Pi_t\) has intensity \(nt\mu\) and the two independent futures have intensity \(n(1-t)\mu\), independent also of the past. The product is the conditional-mean square after conditioning on the past, and is bounded by the second derivative moment in (6). Polynomial bounds ensure square integrability. This is why cross-flag correlations do not enter a separate double-anchor integral.

There is an exact fixed-count counterpart. For \(i=1,\ldots,n\), let \(\mathcal A_i\) consist of the first \(i-1\) observations and an independent iid future of \(n-i\) observations, and let \(\mathcal A_i'\) use the same past and another independent future. Write \(m_i(x)=\mathbb E[D_xW_n(\mathcal A_i)\mid\text{past}]\). The \(i\)-th martingale increment for revealing the observations is \(m_i(X_i)-\int m_i(x)d\mu(x)\), by subtracting the conditional mean of the same future with \(X_i\) omitted. Orthogonal increments give
\[
 \operatorname{Var}W_n
 =\sum_{i=1}^n\int_P\mathbb E[D_xW_n(\mathcal A_i)
                           D_xW_n(\mathcal A_i')]\,d\mu(x)
     -\sum_{i=1}^n\mathbb E\left(\int m_i(x)\,d\mu(x)\right)^2.      \tag{8}
\]
By (5) and Minkowski, the last nonnegative term is \(O((1+\log n)^{2d-2}/n)\), negligible. The first term is the same integral as (7) with a step parameter \(t\) selecting \(i=\lfloor nt\rfloor+1\) almost everywhere. All tail and local limit bounds proved above apply to it uniformly in this step parameter. This proves the equivalence of the two models at the variance scale directly, not by comparing limiting normal laws.

## 5. Integrating the flag chart and identification

By (6) either variance identity can be restricted to the disjoint anchor regions, with normalized error tending to zero as \(L\to\infty\). In a fixed flag chart put \(s_i=-\log a_i\). The Jacobian of the uniform law gives \(n\,d\mu(x)=z\prod_i da_i/a_i\), with \(z=n D_{\mathcal F}\prod a_i\). At fixed \(z\), the requirements on \(a_1\) and the successive ratios are constant lower bounds on \(s_1\) and its successive gaps. Translate by their cumulative lower bounds and take the slice at \(\sum_i s_i=\log(nD_{\mathcal F}/z)\). The positive ordered simplex contributes density asymptotic to \((\log n)^{d-1}/[d!(d-1)!]\) per \(dz/z\), with the \(d!\) from ordering. The factor \(z\) in \(n\,d\mu(x)\) turns this to \(dz\). For bounded \(z\) the slices are uniformly bounded on the normalized scale, and the part with any bounded initial depth or gap loses one log power. Thus the strict-hierarchy local limits of §3 apply on asymptotically every part of each slice. Bounded higher moments provide domination for \(z\in[L^{-1},L]\) and \(t\in[0,1]\); in (8) the shared and future local counts converge with the same limiting fractions as in (7).

For a given linear combination of the face and scaled volume coordinates, the normalized contribution for each flag therefore tends to
\[
 \frac{1}{d!(d-1)!}\int_{L^{-1}}^L\int_0^1
         \mathbb E\!\left[\mathcal D_z(\Pi_{zt}+\Pi_{z(1-t)}^{(1)})
                         \mathcal D_z(\Pi_{zt}+\Pi_{z(1-t)}^{(2)})\right]\,dt\,dz .
\]
The three processes are independent homogeneous processes on the orthant, except that the displayed past is shared; \(\mathcal D_z\) is the add-one change at \(\mathbf1\) specified by the visible-facet rule, with weight \(z\) for the missing-volume change. The integrand is nonnegative, being a conditional-mean square. The global bound (4) and omitted-anchor bound (6) make the limits finite and remove the compact \(z\)-cutoff. The integral is universal, including its prefactor; \(D_{\mathcal F}\) has vanished. This proves each variance-of-a-linear-combination limit and hence the matrix limit (1) by polarization. In the simple cube there are \(d!\) flags at each vertex; applying Calka–Yukich to this example identifies all diagonal constants, with spatial intensity \(n/|P|\) giving the stated normalization for volume. No additivity assumption for lower-face incident stars or full-polytope covariance is used.
