# Universal conditional averaging on all locally compact groups

**Theorem.** Let \(G\) be a second-countable locally compact Hausdorff group; it need not be abelian, compact, amenable, or unimodular. A Borel probability \(\mu\) satisfies
\[
 {\mathbb E}[Y_e\mid M_\mu]=M_\mu,\qquad M_\mu=\int_G Y_x\,\mu(dx),
\tag{1}
\]
for every jointly measurable real field with left-translation-stationary finite-dimensional distributions and \({\mathbb E}|Y_e|<\infty\), if and only if there are a compact subgroup \(K\le G\) and a continuous homomorphism \(b:\mathbb R\to N_G(K)/K\) such that
\[
 \mu=\int_0^\infty e^{-t}\,\delta_{g_t}*m_K\,dt,
 \qquad g_tK=b(t).
\tag{2}
\]
Here \(m_K\) is normalized Haar, \(N_G(K)\) is the normalizer, and each coset measure in (2) is independent of its representative. Equivalently sample a mean-one exponential time on one deterministic quotient flow and Haar-average on its coset. A trivial flow gives ordinary compact-subgroup Haar averaging.

**Exact prior.** [Pemantle–Peres–Pitman–Yor, *Where Did the Brownian Particle Go?*, EJP 6 (2001), Proposition 3.8, pp. 11–12](https://www2.math.upenn.edu/~pemantle/papers/pitman.pdf#page=11) prove the positive-real-line characterization conditional on a density or lattice-law hypothesis. Their Corollary 3.7 credits the exponential averaging identity to Pitman and Yor. Their second-moment Puri–Rubin reduction is not used here, and we claim nothing about that weaker equation alone. The companion compact and LCA proofs need only quadratic and cubic tests and use distinct finite-dimensional arguments; this proof is a general operator reduction from dilute Poisson tests. Targeted searches did not identify an existing universal locally compact group classification. This is a proposed proof, not externally refereed.


**Further prior-art comparison.** [Lau–Radhakrishna Rao, *Integrated Cauchy Functional Equation and Characterizations of the Exponential Law*, §4.4, p. 88](https://www.math.cuhk.edu.hk/~kslau/publication/Integrated%20Cauchy%20Functional%20Equation%20and%20Characterizations%20.pdf#page=17) already treats the exact weaker Puri–Rubin equation in both lattice and nonlattice cases without the original regularity assumptions. Combining their classification with the second-moment reduction and exclusion of nondegenerate discrete candidates in Pemantle–Peres–Pitman–Yor yields the unconditional positive-real-line special case. We do not count that scalar specialization as a new theorem. The distinct result here is the classification on groups, with an independent proof.

## 1. Dilute shot noise turns (1) into a deterministic test

Let \(\ell\) be left Haar measure, and let \(L_x f(z)=f(x^{-1}z)\) and \(Tf=\int L_xf\,\mu(dx)\). This is a positive contraction on \(L^2(\ell)\), \(L^1(\ell)\), and \(L^\infty(\ell)\), and commutes with all right shifts \(R_y f(z)=f(zy)\). Left shifts are unitary on this Haar space; right shifts are unitary up to a scalar, and no unimodularity is needed.

For bounded real \(f\) of compact support and Poisson random measure \(\Pi_\epsilon\) with intensity \(\epsilon\ell\), take \(Y_x=\int f(x^{-1}z)\Pi_\epsilon(dz)\). It is jointly measurable, left-stationary by left invariance of the Poisson intensity, and integrable. Fubini gives \(M=\int Tf(z)\Pi_\epsilon(dz)\) and \({\mathbb E}|M|\le\epsilon\|f\|_1\). For any bounded continuous \(H\), (1) and the [Mecke formula, e.g. Last–Penrose Theorem 4.1](https://www.math.kit.edu/stoch/~last/seite/lectures_on_the_poisson_process/media/lastpenrose2017.pdf#page=39) give
\[
 0=\epsilon\int_G (f-Tf)(z)\,{\mathbb E}H(M+Tf(z))\,\ell(dz).
\]
Here the signed integrand is absolutely integrable, by the boundedness of \(H\) and the \(L^1\) contraction. Divide by \(\epsilon\) and send \(\epsilon\downarrow0\); \(M\to0\) in probability, so bounded continuity and dominated convergence give
\[
 \int_G (f-Tf)H(Tf)\,d\ell=0.
\tag{3}
\]
For bounded compactly supported \(f\) this also holds for any Lipschitz \(H\) with \(H(0)=0\), by clipping \(H\) outside the bounded range of \(Tf\). Approximation of arbitrary real \(f\in L^2\) in \(L^2\), and Lipschitz continuity on that space, then prove (3) for all such \(f,H\).

Taking \(H(u)=u\) and polarizing over the reals then complexifying gives \(T+T^*=2T^*T\). Thus \(V=2T-I\) is an isometry. This does not assert that \(V\) is unitary. It does show \(\ker T=\ker T^*\): an \(x\) with \(V^*x=-x\) has \(\|V^*x\|=\|x\|\), so \(x\) lies in the range of \(V\) (whose projection is \(VV^*\)) and \(Vx=-x\). The reverse implication follows by applying \(V^*\). Write \(\mathcal H=(\ker T)^\perp=\overline{\operatorname{Ran}T}\) and \(P\) for its orthogonal projection. Both \(T,T^*\) preserve \(\mathcal H\), \(TP=PT=T\), and \(P\) commutes with right shifts since each invertible \(R_y\) is a scalar multiple of a unitary and preserves \(\ker T\).

In (3) replace \(f\) by \(f+h\) for real \(h\in\ker T\) and subtract. Thus \(H(Tf)\) belongs to \(\mathcal H\) for every such \(H\), and by closure \(H(u)\in\mathcal H\) for every real \(u\in\mathcal H\). In particular the positive part and truncation to \([0,1]\) preserve the real subspace. The nearest-point property of the orthogonal projection implies \(P\) is positive and \(0\le Pf\le1\) whenever \(f\in L^2\) and \(0\le f\le1\): clipping \(Pf\) would strictly improve the distance to \(f\) if it violated the corresponding bound on a positive-measure set. Call such a linear operator sub-Markov. For complex functions, positivity and taking real parts in countably many directions give \(|Pf|\le P|f|\), hence the \(L^\infty\) contraction on \(L^2\cap L^\infty\).

## 2. Positive right-equivariant operators are convolution

Here is a useful elementary fact for this setting. If \(Q\) is a bounded sub-Markov \(L^2(\ell)\) operator commuting with all right shifts, it is convolution \(Qf=\int L_x f\,\nu(dx)\) for a unique positive measure of mass at most one. For \(f\in C_c(G)\),
\[
 \|R_y Qf-Qf\|_\infty\le\|R_y f-f\|_\infty\longrightarrow0\qquad(y\to e).
\]
Smooth a bounded representative of \(Qf\) by averaging \(R_yQf\) against a continuous compactly supported nonnegative density in \(y\) of mass one, with support shrinking to \(e\). The smoothed functions are continuous: rewriting \(\int \rho(y)Qf(zy)\,d\ell(y)\) as \(\int\rho(z^{-1}u)Qf(u)\,d\ell(u)\) reduces this to \(L^1\) continuity of translations of \(\rho\). They converge in essential supremum by the displayed estimate and Fubini. For continuous functions Haar has full support, so their pairwise essential sup norms equal their ordinary sup norms; the limit is a continuous representative. Evaluation at \(e\) now gives a positive functional of norm at most one on \(C_c(G)\). The Riesz representation theorem (using inversion on its representing measure) gives \((Qf)(e)=\int f(x^{-1})\nu(dx)\), and commutation with right shifts gives this convolution at every \(z\). Density gives it on \(L^2\), and evaluation proves uniqueness.

In particular \(P=L(\nu)\) and \(\nu*\nu=\nu\). It is nonzero because \(T\ne0\) (take a compactly supported nonnegative \(f\) of nonzero integral, for which \(\int Tf=\int f\)), so the mass identity makes \(\nu\) a probability. For clarity, directly classify this idempotent: choose nonnegative \(f\in C_c(G)\) with \(g=\nu*f\not\equiv0\). Then \(g\in C_0(G)\) (truncate the measure on compacts), and \(\nu*g=g\). At a point \(z_0\) where \(g\) achieves its positive maximum, \(g(x^{-1}z_0)=\max g\) for every \(x\in\operatorname{supp}\nu\). The support is consequently compact. The support of a convolution is the closure of the product of supports, so \(K=\operatorname{supp}\nu\) is a compact subsemigroup. Every compact subsemigroup of a group is a subgroup: for \(x\in K\) compare two far-separated powers from one convergent subsequence to get positive powers \(x^{d_j}\to e\), \(d_j\to\infty\), and hence \(x^{d_j-1}\to x^{-1}\). On \(K\), repeat the same maximum argument for \(g=\nu*f\) with any real \(f\in C(K)\): \(g\) is constant because \(\operatorname{supp}\nu=K\). Thus \(\nu\) is Haar (the inverse measure is right invariant). We have proved \(P=L(m_K)\).

## 3. From the reciprocal resolvent to a coset flow

On \(\mathcal H\) define \(D=T^{-1}-I\) on the dense domain \(T\mathcal H\), where \(T\) is injective. By (3) with \(H(u)=u\) this is skew-symmetric. In particular for any \(\lambda>0\) the inverse
\[
 R_\lambda=(I+\lambda D)^{-1}
 =T[\lambda I+(1-\lambda)T]^{-1}
\tag{4}
\]
exists on \(\mathcal H\) and is an \(L^2\) contraction. The bracket is \(((1+\lambda)I+(1-\lambda)V)/2\), invertible by a norm-convergent Neumann series. If \(u=Tf\) on the domain, then (3) says \(\langle Du,H(u)\rangle=0\) for its real \(u\). With \(H(u)=u_-\) (the nonnegative negative part), \(u+\lambda Du=v\ge0\) implies \(-\|u_-\|_2^2=\langle v,u_-\rangle\ge0\). If \(v\le1\), test \(H(u)=(u-1)_+\) to obtain \(0=\langle v-u,(u-1)_+\rangle\le-\|(u-1)_+\|_2^2\). Thus \(R_\lambda P\) is sub-Markov.

One may now use contraction semigroup theory; explicitly the bounded approximants \(D_\lambda=(I-R_\lambda)/\lambda\) have contraction semigroups
\[
 S_t^\lambda=e^{-t/\lambda}\sum_{j\ge0}\frac{(t/\lambda)^j}{j!}R_\lambda^j
 \quad\text{on }\mathcal H.
\]
Their extensions \(S_t^\lambda P\) are sub-Markov. For a domain vector \(u\), \(D_\lambda u=R_\lambda Du\to Du\), using \(\|R_\lambda\|\le1\) and \(R_\lambda u-u=-\lambda R_\lambda Du\) on the dense domain. All approximants commute; differentiating the product of their semigroups on a split time interval gives
\(\|S_t^\lambda u-S_t^\delta u\|_2\le t\|(D_\lambda-D_\delta)u\|_2\).
Thus these semigroups converge strongly, uniformly on bounded time intervals, first on the domain then on all \(\mathcal H\), to a strongly continuous contraction semigroup \(S_t\). It commutes with \(T\) and preserves the domain, with \(D S_t u=S_t Du\). Integrating the differential equation for \(S_t^\lambda u\) and passing to the limit shows \((S_tu)'=-D S_tu\) on the domain. Skew-symmetry gives constant squared norm, so \(S_t\) is an isometry on all \(\mathcal H\).

The operators \(Q_t=S_tP\) on \(L^2(\ell)\) are sub-Markov (by strong limits), commute with right shifts, and satisfy
\[
 Q_sQ_t=Q_{s+t},\qquad Q_t^*Q_t=P,\qquad P Q_t=Q_tP=Q_t .
\]
Write \(Q_t=L(\nu_t)\) by §2. The isometry relation gives \(\check\nu_t*\nu_t=m_K\), so \(\nu_t\) has mass one, and invariance under \(P=L(m_K)\) means \(m_K*\nu_t=\nu_t*m_K=\nu_t\). For any two points \(x,y\) of \(\operatorname{supp}\nu_t\), the convolution support identity gives \(x^{-1}y\in K\). Hence \(\nu_t\) lies in one coset \(g_t K\) and by right invariance is exactly \(\delta_{g_t}*m_K\). The left invariance gives \(g_t^{-1}Kg_t\subseteq K\). Convolution of two such coset measures, using the latter inclusion, is the measure on the product coset; thus \(g_{s+t}K=g_sg_tK\).

Strong continuity implies weak continuity of \(\nu_t\). To see that the matrix coefficients suffice, given \(\kappa\in C_c(G)\) put \(f(z)=\kappa(z^{-1})\) and take \(h\in C_c(G)\) nonnegative of integral one supported near \(e\). The coefficient \(x\mapsto\langle L_x f,h\rangle\) is \(x\mapsto\int\kappa(z^{-1}x)h(z)\,d\ell(z)\), uniformly approximating \(\kappa\). Thus one first gets vague continuity, and all measures are probabilities so continuity is weak. Pushing forward to \(G/K\) shows that \(t\mapsto g_tK\) is continuous.

We must still show equality in \(g_t^{-1}Kg_t\subseteq K\); it is not assumed that the isometries are onto. Fix \(t>0\). By continuity at zero and openness of \(G\to G/K\), for the times \(t/n\) one can choose coset representatives \(h_n\to e\). The conjugations \(c_n(k)=h_n^{-1}kh_n\) map \(K\) into itself and converge uniformly there to the identity. For each fixed irreducible unitary representation \(\rho\) of \(K\), \(\rho\circ c_n\) is equivalent to \(\rho\) for large \(n\): the Haar-averaged intertwiner \(\int_K \rho(c_n(k))\rho(k)^{-1}m_K(dk)\) tends to the identity in norm and is invertible. Iterating the intertwining gives \(\rho\circ c_n^n\) equivalent to \(\rho\). Since \(g_tK=h_n^nK\), conjugation by \(g_t\) differs from \(c_n^n\) by an inner conjugation of \(K\), so the same holds for \(k\mapsto g_t^{-1}kg_t\). All finite-dimensional irreducible matrix coefficients therefore give the same means for the pushforward \(m_K\) as for \(m_K\) itself. Peter–Weyl uniqueness makes these measures equal, so their supports agree. This proves \(g_t^{-1}Kg_t=K\). The quotient flow for nonnegative times thus takes values in \(N_G(K)/K\); its topology is the subspace topology from \(G/K\) by openness of the quotient, and it extends continuously to negative times by inversion.

Finally for \(u=Tf\), \(f\in\mathcal H\), differentiate \(e^{-t}S_tu\) on the domain to get derivative \(-e^{-t}S_t f\). Integration yields \(Tf=\int_0^\infty e^{-t} S_t f\,dt\). On full \(L^2\) use \(TP=T\), and uniqueness of convolution measures gives (2).

## 4. Sufficiency and jointly measurable averaging

Choose a Borel section of \(N_G(K)\to N_G(K)/K\), with the identity coset represented by \(e\). For completeness a second-countable locally compact group admits a compatible complete metric; choose nested open basis balls of diameters tending to zero with closure in the previous ball and meeting the given closed coset, taking the first valid index each time. The tests for meeting are Borel by openness of the quotient map and the limit is a Borel representative. The subgroup \(N_G(K)\) is closed. Define
\[
 Z_t=\int_K Y_{g_t k}\,m_K(dk), \qquad t\in\mathbb R .
\]
This is measurable and integrable, and is stationary because left translation by a representative \(g_h\) pushes the coset Haar at \(b(t)\) to that at \(b(h+t)\). The law transfer for such stochastic integrals, jointly with point values and further deterministic averaging, follows from finite-dimensional stationarity: independently sample from their deterministic averaging measures and use the conditional strong law, followed by the limit. No path regularity is required. Integrals can be set to zero on their measurable failure sets, null at each deterministic time by Fubini. Equation (2) gives \(M_\mu=\int_0^\infty e^{-t}Z_t\,dt\) almost surely. Left \(K\)-invariance of \(\mu\) gives \({\mathbb E}[Y_e\,q(M_\mu)]={\mathbb E}[Z_0\,q(M_\mu)]\) for every bounded Borel \(q\), by the same law transfer and Haar averaging.

Put \(A_t=e^t\int_t^\infty e^{-u}Z_u\,du\). Fubini gives locally absolutely continuous paths, with \(A_t'=A_t-Z_t\) a.e., and the joint law of \((A_t,Z_t)\) is stationary. For a smooth antiderivative \(F\) with compactly supported smooth derivative, take expectations in the fundamental theorem of calculus for \(F(A_t)\) on \([0,1]\); the result is \({\mathbb E}[F'(A_0)(A_0-Z_0)]=0\). Such tests identify the finite signed measure and show \({\mathbb E}[Z_0\mid A_0]=A_0=M_\mu\). The preceding Haar step proves (1).