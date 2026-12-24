# A Polish ultra-Feller realization of the Aldous–Towsner limit

Research draft, December 18, 2026.

**Theorem.** Every Towsner pseudofinite reversible Markov semigroup has a twin-free realization on a complete separable metrizable space \(X\), with full-support stationary probability \(m\). It has a nonnegative, symmetric transition density \(k(t,x,y)\), jointly continuous on \((0,\infty)\times X^2\), satisfying the Markov and Chapman–Kolmogorov identities at every \(x,y\). For every \(t>0\) its rows vary continuously in total variation, jointly in \((t,x)\). With \(P_0(x,\cdot)=\delta_x\), for every bounded continuous \(f\) the function \((t,x)\mapsto P_tf(x)\) is continuous also at time zero. In particular the semigroup is Feller in the bounded-continuous, stochastically continuous Polish-space sense, and maps bounded measurable functions to continuous functions at positive times. The entire sampled density array, **including its diagonal**, is unchanged. When the original realization is already twin-free and standard Borel, the state representations are measurably isomorphic modulo null sets.

This answers the topology/Feller question on [Aldous’s April 2018 slides, p.5](https://www.stat.berkeley.edu/~aldous/Research/OP/talk_towsner_2018.pdf#page=5), in the natural state-space convention of [Towsner, *Limits of Sequences of Markov Chains*, EJP 2015, Definition 2.6 and §7](https://arxiv.org/pdf/1404.3815). In the slides, \([0,1]\) is a convenient measured representation, not a topological prescription: a limit can have intrinsic atoms or duplicated rows. We explain why a literal version keeping artificial twin labels is false. The trace normalization at time one is not used in the proof. We do not assert compactness of the final Polish topology or strong norm continuity on all of \(C_b(X)\). Nor do we need to modify the existing finite-sequence convergence theorem.

Resolvent coordinates and removing branching points are classical Ray–Knight ideas; see [Knight 1965](https://doi.org/10.1215/ijm/1256068154), [Knight 1984, §§0–1](https://www.numdam.org/item/SPS_1984__18__56_0.pdf), and [Li, *Ray–Knight compactification of birth and death processes*, 2024, introduction and §5](https://www.sciencedirect.com/science/article/pii/S0304414924001625). Continuity of a compactified resolvent does not by itself give the asserted positive-time jointly continuous heat kernel or the absence of branching. The proof here builds a concrete countable family directly from the given spectral data; the additional diagonal-potential control proves positive-time continuity before taking a conull \(G_\delta\) nonbranching set. A targeted search for the exact Aldous–Towsner topology problem found the measured result and these antecedents, not an equivalent Feller realization result.

## 1. Zero-time projection and elementary excessive coordinates

For the original measured kernel on \((\Omega,\mu)\), let \(P_t\) be its action on \(L^2(\mu)\). Towsner's Lemmas 2.7–2.12 yield real orthonormal \(\phi_j\) and \(\lambda_j\ge0\) with
\[
 P_t f=\sum_j e^{-t\lambda_j}\phi_j\langle f,\phi_j\rangle,\qquad
 \sum_j e^{-2t\lambda_j}<\infty \quad(t>0),
 \tag{1}
\]
with \(\phi_0=1\). This is also the elementary simultaneous spectral theorem for the commuting compact positive operators \(P_t=P_{t/2}^2\). The nonzero eigenvalues are \(e^{-t\lambda_j}\), the common zero space can be ignored, and the rates in an infinite sequence are ordered so that \(\lambda_j\to\infty\).

Write \(\mathscr H=\overline{\operatorname{span}}\{\phi_j\}\) and \(E=\lim_{t\downarrow0}P_t\) strongly on \(L^2\), the orthogonal projection onto \(\mathscr H\). It preserves positivity, the constant 1 and the integral. If \(f\in\mathscr H\) is real, \(E|f|\ge |Ef|=|f|\), with equal integrals, so \(|f|\in\mathscr H\). Consequently the range is closed under real lattice operations. The sets whose indicators lie in \(\mathscr H\) form a sigma-field \(\mathcal G\): completeness in \(L^2\) gives closure under countable unions, and complements and intersections follow from the unit and lattice operations. Every \(\{f>a\}\), \(f\in\mathscr H\) real, lies in \(\mathcal G\) by approximating its indicator with \(\min(1,N(f-a)_+)\). It follows that \(\mathscr H=L^2(\mathcal G,\mu)\); modulo null sets \(\mathcal G=\sigma(\phi_j:j\ge0)\) by \(L^2\) approximation by finite linear combinations and an a.e. convergent subsequence. Thus (1) is strongly continuous at zero on the information actually distinguished by the heat rows.

Define \(Rh=\int_0^\infty e^{-u}P_u h\,du\) for \(h\ge0\) in \(L^1(\mu)\). This integral is in \(L^1\), using preservation and contractivity on \(L^1\); time measurability for \(u>0\) follows by approximating \(h\) in \(L^1\) by \(L^2\) functions. The same approximation shows \(Rh\) is \(\mathcal G\)-measurable. It is finite a.e. and \(e^{-t}P_t Rh\le Rh\) for every fixed \(t>0\), as follows by shifting the integral's lower limit from \(0\) to \(t\).

For \(s=1,1/2,1/3,\ldots\) put
\[
 D_s=\sum_j e^{-2s\lambda_j}\phi_j^2,\qquad V_s=R D_{s/2}.
\]
Both are nonnegative integrable. The spectral row norm has the key pointwise **potential bound**
\[
       D_s\le (1-e^{-s/2})^{-1} V_s
       \quad\text{a.e.} \tag{2}
\]
Indeed, for a fixed \(0<u<s/2\), Jensen and \(P_u\phi_j=e^{-u\lambda_j}\phi_j\) give \(P_uD_{s/2}\ge D_{s/2+u}\ge D_s\), first for partial sums and then by monotone convergence. Integration against \(e^{-u}\,du\) on that interval proves (2), or simply integrate the inequality in the positive cone of \(L^1\).

Use the following countable family \(\mathcal F\) of \([0,1]\)-valued \(\mathcal G\)-measurable functions:
\[
 \theta(R\phi_j^+),\quad \theta(R\phi_j^-),\quad
 \theta(V_s), \qquad \theta(v)=\frac{v}{1+v},
 \tag{3}
\]
together with the rational caps \(g\wedge a\) of each listed function, \(a\in[0,1]\cap\mathbb Q\). Every coordinate \(g\) satisfies \(e^{-t}P_tg\le g\) a.e. for each fixed \(t>0\). For (3) use Jensen for the increasing concave \(\theta\) and \(\theta(c v)\le c\theta(v)\) for \(c\ge1\). For caps use \(P_t(g\wedge a)\le \min(P_tg,a)\). All coordinates in (3) are strictly less than one a.e. They also recover
\[
  \phi_j=(1+\lambda_j)(R\phi_j^+-R\phi_j^-)
  \quad\text{a.e.}, \tag{4}
\]
by (1) on \(L^2\).

## 2. A Polish set of finite heat rows

Map a point of the original space to the values of the countable coordinates \(\mathcal F\), and let \(K\subset[0,1]^{\mathcal F}\) be the compact metric support of the pushed-forward measure \(m\). Denote coordinates again by \(g\). On \(K\) their cap identities persist by continuity and full support. Remove the points where any uncapped coordinate in (3) is \(1\). The remaining set \(Y\) is a conull \(G_\delta\) of \(K\), and has full support in its relative topology. Invert \(\theta\) on \(Y\); (4) defines continuous real functions \(\phi_j\) there, orthonormal with respect to \(m\). The finite-sum inequalities from (2) pass from a dense conull set of original coordinate points to all of \(Y\), so \(D_s(x)\le (1-e^{-s/2})^{-1}V_s(x)\) there.

For \(t>0\) let \(\Phi_t(x)=(e^{-t\lambda_j}\phi_j(x))_j\). These are \(\ell^2\) vectors, jointly norm-continuous in \((t,x)\in(0,\infty)\times Y\). To see this, locally fix one \(s=1/k\) with \(t\ge2s\). The square norm of the tail beyond \(J\) is at most \(e^{-2s\lambda_{J+1}}D_s(x)\); \(D_s\) is locally bounded by the continuous finite potential \(V_s\). The finite coordinates already have joint continuity. In finite rank there is no tail.

Define, for every \(t>0\) and \(x,y\in Y\),
\[
       k(t,x,y)=\langle\Phi_{t/2}(x),\Phi_{t/2}(y)\rangle.
       \tag{5}
\]
It is jointly continuous and agrees \(\mu^2\)-a.e. after pullback with the original density by (1). In particular \(k\ge0\) everywhere by full support and continuity. The \(L^2(m)\) row and its coefficients are exactly \(\Phi_t(x)\), since the series in (5) also converges in \(L^2\) in the second variable and agrees pointwise. Row integrals are one by the constant coefficient from (1) and (4). Orthonormality computes \(\int k(s,x,z)k(t,z,y)\,dm(z)=k(s+t,x,y)\) for all \(x,y\), with the integral of the row product justified by Cauchy–Schwarz in \(L^2\). Symmetry gives stationarity. The \(L^2\) continuity of rows implies \(L^1\) and total-variation continuity. In particular, \(P_t f(x)=\int k(t,x,y)f(y)\,dm(y)\) is jointly continuous for \(t>0\) for every bounded measurable \(f\) on \(Y\).

The diagonal is not lost when replacing the measured version: for every fixed \(t\) the original diagonal Chapman–Kolmogorov identity and symmetry give \(\hat p_t(\omega,\omega)=\|\hat p_{t/2}(\omega,\cdot)\|_2^2\) a.e., exactly (5) pulled back on the diagonal. Hence independent stationary samples give the original joint array laws at arbitrary finite sets of indices and times, including equal indices, and on taking their continuous version the same array of time functions. The essential sigma-field of the new space pulls back to \(\mathcal G\) by (3)–(4), so this neither splits twin states nor loses any information detected by the chain. In a standard Borel, twin-free original realization the countable separating coordinates give an inverse on a conull Borel image by the standard injective-image theorem.

## 3. Remove only nonregular states

On \(Y\), the functions \(g\in\mathcal F\) still satisfy \(e^{-t}P_tg\le g\) at **every** \(x\), first a.e. for each \(t\) by pullback, then by full support and continuity. The Markov property implies \(e^{-t}P_tg(x)\) is nonincreasing in \(t>0\). Set
\[
 X=\bigcap_{g\in\mathcal F}\bigcap_{\ell\ge1}
      \ \bigcup_{q\in\mathbb Q_{>0}}
 \bigl\{ x\in Y:g(x)-e^{-q}P_qg(x)<1/\ell\bigr\}.
 \tag{6}
\]
This is \(G_\delta\) in \(Y\), hence in \(K\). It is conull: strong \(L^2\) convergence \(P_tg\to g\) on \(\mathcal G\), together with the monotone pointwise limit, proves the defining equality a.e. Because all positive-time rows are absolutely continuous with respect to \(m\), restricting to \(X\) preserves the Markov identities everywhere. The measure retains full support and \(X\) is Polish. If an explicit complete metric is wanted, write \(X=\cap_b U_b\) with \(U_b\) open in \(K\) and add to any bounded product metric \(d_K\) the series of \(2^{-b}\) times the truncated differences of \(1/\operatorname{dist}_{d_K}(\,\cdot\,,K\setminus U_b)\), omitting empty complements. A Cauchy sequence has a \(K\)-limit and finite limits in each reciprocal coordinate, so stays in \(X\); this metric induces the relative topology.

At \(x\in X\), (6) is precisely \(e^{-t}P_tg(x)\uparrow g(x)\) as \(t\downarrow0\). In fact, if \(x_i\to x\) in \(X\) and \(t_i\downarrow0\), the nonnegative defects at \((t_i,x_i)\) are eventually bounded by the defects at \((\delta,x_i)\) for every fixed \(\delta>0\). By continuity at fixed \(\delta\) and then \(\delta\downarrow0\), this proves \(P_{t_i}g(x_i)\to g(x)\) for every coordinate. The same holds for the rational caps of the original coordinates, hence also for cap at \(a=g(x)\) by uniform approximation in \(a\). The identity
\[
    |g(y)-a|=g(y)+a-2(g(y)\wedge a)
\]
then gives convergence to zero of \(P_{t_i}|g-g(x)|(x_i)\). The capped coordinates themselves are continuous functions of the original ones. A neighborhood of \(x\) contains one defined by finitely many original coordinates, so Markov's inequality gives \(P_{t_i}(x_i,\cdot)\Rightarrow\delta_x\). This holds for any sequence of positive \(t_i\to0\), since only eventual \(t_i\le\delta\) was used. For \(t_i=0\) use \(\delta_{x_i}\Rightarrow\delta_x\). This proves the asserted joint Feller property; the positive-time total-variation claim is stronger than the usual strong Feller property. Finally, if two points in \(X\) have the same positive-time laws at every time, then their weak limits at zero are the same Dirac measure, so the two points coincide. Thus the realization is twin-free at every point, not merely almost everywhere.

## 4. Two limitations of the displayed metric in the question

The untruncated integral in the slides need not be finite even for a smooth state space. On a flat torus of dimension \(d\ge2\), use heat flow, and rescale time by a constant if desired to normalize the trace at time one. For \(x\ne y\), the square of the \(L^2\) difference of time-\(t\) rows is \(2(k(2t,0,0)-k(2t,x,y))\), of order \(t^{-d/2}\) as \(t\downarrow0\), by the periodized Euclidean Gaussian. Multiplication by \(e^{-t}\) does not remove the divergence. The theorem is a construction of a topology, not a claim about that formula.

Conversely, if artificial twins on the original measured space are required to remain distinct and the full measurable structure retained, a stochastically continuous realization is impossible when \(E\ne I\). Indeed, bounded continuous functions on a Polish probability space are \(L^2\)-dense, and stochastic continuity plus bounded convergence would give \(P_t\to I\) on this dense class and thus on all \(L^2\) by contraction. An example is a symmetric two-state ergodic chain represented on two half-intervals, whose within-half label is freshly uniform at every positive time. It has \(G(t)=1+e^{-t\lambda}\); to make the conventional \(G(1)=2\) while preserving the phenomenon take instead three equally weighted intervals and three-state uniform reset chain with \(\lambda=\log 2\), so \(G(t)=1+2e^{-t\lambda}\). The entire measured array on the interval is exactly that of the finite chain, and the obstruction is precisely removed by the twin quotient already used in Towsner’s uniqueness result.
