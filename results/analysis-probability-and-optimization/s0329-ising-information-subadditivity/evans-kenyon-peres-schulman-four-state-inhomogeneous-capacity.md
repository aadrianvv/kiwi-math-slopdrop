# An exact mutual-information bound for heterogeneous four-state Potts trees

**Research draft, 19 December 2026.** This addresses the explicit quantitative gap in [Evans–Kenyon–Peres–Schulman (2000), §9, “Multicolored trees and the Potts model,” printed p. 430](https://projecteuclid.org/journals/annals-of-applied-probability/volume-10/issue-2/Broadcasting-on-trees-and-the-Ising-model/10.1214/aoap/1019487349.pdf#page=21), in the four-state ferromagnetic case only. Their §5, equation (21), already introduces differing edge qualities and their natural electrical weights for binary broadcasting; their general-multicolor discussion credits the linear lower estimate and asks for useful upper control. [OpenAI, *A Capacity Criterion for Four-State Potts Reconstruction on Trees*, Theorem 1.1 (October 2026)](https://github.com/openai/math/blob/main/preprints/A-Capacity-Criterion-for-Four-State-Potts-Reconstruction-on-Trees-October-5-2026/four-state-capacity.pdf), already gives the homogeneous bounded-degree infinite-depth positivity criterion and supplies the starting local-loss expansion and capacity method. We use the universal pair moment-saving theorem of its [companion, Proposition 3.2](https://github.com/openai/math/blob/main/preprints/The-Reconstruction-Threshold-for-the-Ferromagnetic-Four-State-Potts-Model-October-5-2026/four-state-potts.pdf). Christopher D. Long, [*Heterogeneous Potts capacity*](https://github.com/long-mathematics/openai-math-extensions/blob/main/output/pdf/heterogeneous-potts-capacity.pdf), 11 October 2026, already established the heterogeneous criterion with parameters bounded away from one, quadratic information comparison, and terminal-noise robustness. The [contemporaneous audit](https://github.com/long-mathematics/openai-math-extensions/blob/main/audits/2026-10-11-initial-audit.md) leaves the unrestricted weighted arbitrary-tree converse open. The distinct extension below supplies that converse and two-sided finite-cut bounds allowing arbitrarily near-noiseless edges; it does not claim novelty for the prior bounded-contraction comparison or necessity. In particular it does not claim novelty for the earlier homogeneous threshold, or any result for three states, five or more states, or negative parameters.

## 1. Statement

Root a locally finite tree at \(o\). The root spin is uniform on \([4]\); each edge \(e\) transmits by \(P_{\lambda_e}(j\mid i)=\lambda_e{\bf1}_{i=j}+(1-\lambda_e)/4\), independently conditional on parent spins, with arbitrary \(\lambda_e\in[0,1]\). Edges with \(\lambda_e=0\) and their separated descendant subtrees may be deleted: at the first zero edge its child spin is fresh uniform, so that subtree gives no information about the root or any retained spins. Work in the surviving rooted tree. Put
\[
 R_v=\prod_{e\in[o,v]}\lambda_e^{-2},\qquad R_o=1,\qquad
 b_{vw}=1-\lambda_{vw}^4.
\]
There are no restrictions on how fast the \(\lambda_e\)'s may approach 0 or 1.

For a finite antichain \(F\), take the finite tree spanned by its retained vertices and \(o\), and consider nonnegative flows \(\theta\) from \(o\) to \(F\), with conservation except at terminals. Write \(M=|\theta|\) for the total mass and \(X_v=R_v\theta(v)\), where \(\theta(v)\) is the incoming flow, and \(X_o=M\). Define the capped capacity
\[
 {\cal C}(F)=\sup\left\{M:\ M^2+\sup_{\xi:o\to F}
       \sum_{(v,w)\in\xi}b_{vw}X_w^2\le1\right\}. \tag{1}
\]
It is zero for empty \(F\). For \(F=\{o\}\), use the empty path with no edge terms, so \({\cal C}(F)=1\). The infinite-tree version \({\cal C}(\partial T)\) uses flows to infinity and all infinite rays. This is the \(L^3\) path potential with edge resistance \(\sqrt{R_w^2-R_v^2}\), together with a unit edge common to all routes (the cap in (1)). Indeed \(b_{vw}R_w^2=R_w^2-R_v^2\). Inserting any finite string with the same product channel leaves its total potential on each traversing flow exactly unchanged.

**Theorem.** There are absolute \(c,C>0\) such that, for every tree and every finite antichain \(F\),
\[
 c\,{\cal C}(F)\ \le\ I(S_o;S_F)\ \le\ C\,{\cal C}(F). \tag{2}
\]
For noiseless observations on a general finite set, its rootmost antichain screens the remaining observed descendants exactly, so use that antichain's capacity in (2). In particular the root is reconstructible from depth levels precisely when \({\cal C}(\partial T)>0\). The constants are independent of all degrees and edge parameters. A fixed additional \(P_t\) noise at every observed spin, \(0<t\le1\), preserves the two-sided bound and the reconstruction criterion, with the lower constant allowed to depend on \(t\). For a non-antichain observation set, the upper bound follows by revealing all its noiseless spins, the lower by retaining only its noisy rootmost antichain; the noisy rootmost spins do not themselves screen the remaining observations.

## 2. Posterior estimates without any channel-smoothing assumption

For a uniform four-state experiment write \(p\) for its posterior, \(x=Lp\), where \(L\) is the three nonconstant rows of the four-by-four Hadamard matrix (index its columns by \(\mathbb Z_2^2\)). Put \(m=\mathbb E|x|^2=4\mathbb E\sum_i(p_i-1/4)^2\) and \(h=|\mathbb E x_1x_2x_3|\). The data-processing monotone statistic \(m\) lies in \([0,3]\); \(I\) lies between \(m/8\) and \(m\), by Pinsker and the relative entropy versus chi-square bound. A \(P_t\) step scales \(m,h\) by \(t^2,t^3\), respectively. We rely on the cited companion Proposition 3.2 and its pair deficit estimate: there is a class of symmetric posterior laws containing the no-information and full-revelation experiments, closed under \(P_t\), \(0\le t\le1\), and conditionally independent product \(\star\), in which, writing \(a=m(\mu),b=m(\nu)\),
\[
 m(\mu\star\nu)\le a+b-c_0ab(a+b) \tag{3}
\]
for a fixed \(c_0>0\). This is its stronger pair estimate followed by Jensen on the squared quadratic statistic. All finite experiments below belong to that class, by induction.

We also need the reverse loss bounds, valid for arbitrary permutation-symmetric posterior laws:
\[
 m(\mu\star\nu)\ge a+b-C[h(\mu)b+a h(\nu)],\qquad
 h(\mu\star\nu)\le h(\mu)+h(\nu)+Cab. \tag{4}
\]
Here \(C\) is absolute even with no positive lower bound on posterior coordinates. To see the key point, take \(x,y\) independent under the two separate observation marginals. With \(s=x\cdot y\), the joint observation law is tilted by \(Z=1+s\) and the product posterior's Hadamard coordinates equal \(N/Z\), where
\(N_i=x_i+y_i+x_jy_k+x_ky_j\) for \(\{i,j,k\}=\{1,2,3\}\). On the zero-tilt event \(Z=0\) all \(N_i=0\); interpret the joint integrands there as zero. In the quadratic formula \(m(\mu\star\nu)=\mathbb E|N|^2/Z\), the expansion with \(1/Z=1-s+s^2/Z\) leaves a nonnegative remainder. With \(\alpha=\mathbb E x_1x_2x_3,\ \beta=\mathbb E y_1y_2y_3\), the polynomial part is
\(a+b-4(\alpha b+a\beta)-6\alpha\beta\), precisely the algebra of [OpenAI capacity preprint, Lemma 4.1]. In particular the mixed degree-\((2,2)\) terms cancel because \(\mathbb E|N-x-y|^2=2ab/3=2\mathbb E s^2\); sign and coordinate permutation symmetries leave the displayed triple terms. Since \(h(\mu)\le a\), \(h(\nu)\le b\), this proves the first inequality.

In the cubic formula \(\tau(\mu\star\nu)=\mathbb E[N_1N_2N_3/Z^2]\) for the signed third moment, replace \(Z^{-2}\) by \(1-2s\). The exact remainder multiplier is \(s^2(3+2s)/Z^2\). Crucially, \(|N_i|\le Z\) because \(N/Z\) is a vector of posterior mean characters of absolute value at most one. Thus the remainder integrand in absolute value is at most \(s^2(3+2s)Z\le36s^2\); the bound also holds at \(Z=0\). In the remaining polynomial \(N_1N_2N_3(1-2s)\), pure terms are just the two cubic moments, monomials of degree one in either vector average to zero, and all other mixed monomials have absolute expectation at most \(ab\) (use \(|x_i|,|y_i|\le1\), then bound any monomial of degree at least two by a squared Euclidean norm). This proves (4). In particular all losses remain uniformly controlled even when adjacent spins agree surely.

## 3. Information upper bound: a subadditive transform

Take \(0<K\le c_0/3\), and put \(y(m)=m+Km^3\). For any pair in (3),
\[
 y(m(\mu\star\nu))\le a+b-c_0ab(a+b)+K(a+b)^3\le y(a)+y(b).
\]
The cancellation uses \((a+b)^3-a^3-b^3=3ab(a+b)\). Successively combine all children; no degree bound enters. Let \(m_v\) be the statistic of the cut observations below \(v\). Put \(\delta=K/(1+9K)^3\), \(z_v=\sqrt{2\delta}\,y(m_v)\), and \(r_{vw}=\lambda_{vw}^2\). For internal vertices, channel scaling and \(y(m)\le(1+9K)m\) give
\[
 z_v\ \le\sum_w\frac{r_{vw}z_w}{\sqrt{1+b_{vw} z_w^2}}. \tag{5}
\]
Indeed \(y(rm)=r[y(m)-K(1-r^2)m^3]\le r y(m)(1-\delta(1-r^2)y(m)^2)\), and \(1-u\le(1+2u)^{-1/2}\).

Choose \(d_{vw}\) between zero and \(r_{vw}/\sqrt{1+b_{vw}z_w^2}\) so that \(z_v=\sum_wd_{vw}z_w\), by a common rescaling at each internal vertex. Set \(\ell_o=1\), \(\ell_w=\ell_vd_{vw}\), \(\theta(w)=\ell_w z_w\). This is a cut flow of mass \(z_o\). For \(g_v=R_v\ell_v\), (5) gives \(g_w^2(1+b_{vw}z_w^2)\le g_v^2\). Thus along every observation path
\(\sum b_{vw}(R_w\theta(w))^2\le1\) by telescoping. Since \(z_o\) is absolutely bounded, a fixed absolute rescaling makes (1) hold. Consequently \({\cal C}(F)\ge c m_o\), proving the upper half of (2). The argument would also work with limiting information labels and flows to infinity.

## 4. Information lower bound: pay only for actual splitting and attenuation

Start with any admissible positive-mass cut flow in (1). Multiply it by \(0<\epsilon\le1\); below, \(\theta,M,X\) refer to the scaled flow. At an internal positive-flow vertex put \(p_{vw}=\theta(w)/\theta(v)\) and \(B_v=1-\sum_w p_{vw}^2\). At all vertices
\(X_v=\sum_w\lambda_{vw}^2X_w\) when the sum is applicable. On any positive-flow path, \(X_w^2-X_v^2\le b_{vw}X_w^2\) since \(\lambda_{vw}^2 X_w=p_{vw}X_v\). By (1),
\[
 X_v\le\epsilon,\qquad
 M^2+\sum_{(v,w)\in\xi}b_{vw}X_w^2\le\epsilon^2. \tag{6}
\]
Observe each terminal spin \(v\) after independent additional noise \(P_{\sqrt{X_v/3}}\), using \(P_0\) if its flow is zero. Its resulting information is \(\widehat m_v=X_v\), \(\widehat h_v=(X_v/3)^{3/2}\). For all ancestors, \(\widehat m_v\le X_v\) by (3). These are degraded observations allowed in computing a lower bound. If a fixed original \(P_t\) is already present, choose \(\epsilon\le3t^2\) and use only the residual noise, since \(P_{t'}P_t=P_{t't}\).

For an internal vertex, write \(a_w=\lambda_{vw}^2\widehat m_w\le p_{vw}X_v\), \(h'_w=\lambda_{vw}^3\widehat h_w\), and \(D_v=\sum_w a_w-\widehat m_v\ge0\). Applying (4) successively and retaining which child generated the term gives
\[
 \widehat h_v\le\sum_w h'_w+C X_v^2 B_v,\qquad
 D_v\le C X_v\sum_w(1-p_{vw})h'_w+C X_v^3 B_v. \tag{7}
\]
In detail each new cubic error is bounded by \(C a_w\sum_{u<w}a_u\); their sum is at most \(C X_v^2 B_v/2\). For \(D_v\) the terms propagated from an original third moment \(h'_w\) are multiplied by \(\sum_{u\ne w}a_u\le X_v(1-p_{vw})\) (one contribution for every other child). Earlier newly created cubic errors contribute at most \(C X_v\sum_{u<w}a_u a_w\) with the sum over all unordered child pairs. The zero-flow case contributes zero throughout. The coefficient on every propagated third moment in the first part of (7) is exactly one after its \(\lambda_{vw}^3\) channel factor.

Choose a terminal with probabilities \(\theta(v)/M\) and follow its ancestors \(V_0,\dots,V_k\). Use \(X_i=X_{V_i}\), \(\lambda_i=\lambda_{V_{i-1}V_i}\) for \(i\ge1\), \(p_i=p_{V_iV_{i+1}}\) for \(i<k\), and \(\Lambda_{ij}=\prod_{i<l\le j}\lambda_l\). The root statistic telescopes to
\(\widehat m_o=M-\sum_{v\ {\rm internal}}R_v^{-1}D_v\).
Inserting the iteration of the first estimate in (7) into the second and using
\[
 R_v^{-1}\left(\prod_{e\in[v,u]}\lambda_e\right)^3X_u
   = \left(\prod_{e\in[v,u]}\lambda_e\right)\theta(u)
\]
bounds the scaled deficit \(\sum_v R_v^{-1}D_v/M\) by an absolute constant times
\[
 \mathbb E^\theta\!\left[\sum_{i<k} X_i^2 B_{V_i}
        +\sum_{j<k} A_j X_j B_{V_j}+ A_k X_k^{1/2}\right],
 \qquad
 A_j=\sum_{i<j}\Lambda_{ij} X_i(1-p_i). \tag{8}
\]
Indeed an internal third-moment source at \(u=V_j\) has weight \(X_j^2 B_u\), so one factor \(X_j\) combines into \(\theta(u)\); the terminal source has weight at most \(X_k^{3/2}\). This derivation also holds for nonconstant terminal depths because the path terminates on first entering the antichain.

It remains to bound (8) without a uniform decay rate for \(\Lambda_{ij}\). For every realized flow path, first
\[
 \sum_{i<k} X_i^2(1-p_i)\le\sum_{i<k} X_i^2(1-p_i^2)
 = X_0^2-X_k^2+\sum_{j=1}^k(1-\lambda_j^4)X_j^2
 \le\epsilon^2. \tag{9}
\]
Second, \(\Lambda_{ij} X_i(1-p_i)=\Lambda_{ij}X_i-\Lambda_{i+1,j}\lambda_{i+1}^3X_{i+1}\) telescopes to
\[
 A_j=\Lambda_{0j}X_0-X_j+
       \sum_{i=1}^{j}\Lambda_{ij}(1-\lambda_i^3)X_i. \tag{10}
\]
Let \(w_i=1-\lambda_i\). Then \(\sum_{i=1}^j w_i\Lambda_{ij}=1-\Lambda_{0j}\), and \(\sum_{j=i}^k w_j\Lambda_{ij}\le2\) (use \(\Lambda_{ij}\le\Lambda_{i,j-1}\) for \(j>i\)). Thus \(0\le A_j\le4\epsilon\) by (6). Also \(U_j=A_jX_j\) satisfies \(U_0=0\) and
\[
 U_i(1-p_i)=U_i-U_{i+1}+w_{i+1}U_{i+1}
                    +p_iX_i^2(1-p_i).
\]
This follows from \(A_{i+1}=\lambda_{i+1}(A_i+X_i(1-p_i))\) and \(X_{i+1}=p_iX_i/\lambda_{i+1}^2\). The Schur sums just computed and \(2X_iX_j\le X_i^2+X_j^2\) give directly from (10)
\[
 \sum_{j=1}^k w_j U_j
 \le X_0\sum_{j=1}^k w_j\Lambda_{0j} X_j
    +3\sum_{1\le i\le j\le k} w_i w_j\Lambda_{ij}X_iX_j
 \le \epsilon^2+C\sum_j w_jX_j^2\le C'\epsilon^2. \tag{11}
\]
Here \(\sum_j w_j\Lambda_{0j}\le1\) and \(w_j\le1-\lambda_j^4\). Combining (9) with the telescoping identity for \(U_i\) proves \(\sum_{i<k} A_iX_i(1-p_i)\le C''\epsilon^2\). Conditionally on the prefix up to \(V_i\) at an internal vertex, the next child is chosen with probabilities \(p_{V_iw}\), so
\(\mathbb E^\theta[1-p_i\mid V_0,\dots,V_i]=B_{V_i}\); \(X_i,A_i\) and being internal are prefix-measurable. Thus the expectation of the first two sums in (8) is \(O(\epsilon^2)\), while the last term is bounded pathwise by \(4\epsilon^{3/2}\).

Taking one sufficiently small absolute \(\epsilon>0\) consequently gives \(\widehat m_o\ge M/2\). Comparing degraded with undegraded observations and restoring the original flow mass proves \(m_o\ge c{\cal C}(F)\). This and the entropy comparison prove (2).

## 5. Infinite depth and the near-noiseless scope

On a locally finite tree, the cut capacities at successive depth levels decrease to \({\cal C}(\partial T)\). One inequality follows by restricting any infinite flow. For the other, take approximate optimizers, extend by zero after the cut, and diagonalize edgewise, using the root mass bound and finite branching. Conservation passes at every fixed vertex. Every finite initial segment of an infinite ray is part of the corresponding level path for all sufficiently large cut depths, so the limiting flow satisfies the same path inequality by nonnegative monotone summation. The limit has the limiting mass. With positive but near-one parameters no lower bound on cumulative attenuation is needed. Level reconstruction is equivalent to a positive limiting \(m\): expected total variation tends to zero if and only if \(m\) does, since the finite-state measures are uniformly bounded. Edges deleted at \(\lambda=0\) leave all statements unchanged; if all surviving channels on a ray are deterministic, the zero-resistance ray with unit mass is admitted.

For a nontrivial distinction from replacing the homogeneous resistance by \(R_v\) alone, choose \(1/2<\alpha<1\). On the compressed spherical tree let the size of generation \(j\) be \(N_j=2^{j+\lfloor\alpha\log_2(j+1)\rfloor}\) (branching 2 or 4), and give each generation edge correlation \(1/\sqrt2\). Now split every stage-\(j\) edge into \(j^2\) links, each of correlation \(2^{-1/(2j^2)}\). These individual qualities tend to one. Equal flow has \(X_v\asymp j^{-\alpha}\) throughout that string, and the true path cost is comparable to \(\sum j^{-2\alpha}<\infty\), by exact subdivision invariance. The unweighted potential \(\sum X_v^2\) is infinite in supremum for every positive flow: average along a uniformly branching ray and use Jensen on the \(N_j\) edges per intermediate level, giving a lower bound proportional to \(\sum j^{2-2\alpha}\). Thus the vanishing attenuation prefactor is essential, not a renormalization depending only on the alphabet. The original paper’s \(L^3\) criterion for constant \(0<\lambda<1\) is recovered because the prefactor is then a fixed strictly positive number.
