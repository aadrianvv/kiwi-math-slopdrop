# Exact distance laws for one-dimensional Poisson stable matching

Let a rate-one Poisson process on \(\mathbb R\) have independent colors. Only pairs of different colors are compatible. The stable matching is the distance-greedy matching, and \(X\) denotes the distance of a Palm point to its partner, with \(X=\infty\) if it is unmatched. For total rate \(\lambda\ne1\), replace \(t\) by \(\lambda t\) below.

**Theorem.** With two color probabilities \(p_1,p_2\in(0,1)\), write \(c=2\sqrt{p_1p_2}\), \(v=(\sqrt{p_1},\sqrt{p_2})^{\mathsf T}\), \(J=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\), and
\[
 B(t)=\frac14\int_0^t\frac{e^{-(1-c)u}-e^{-(1+c)u}}{u}\,du .
\]
Then the exact conditional tail at every \(t\ge0\) is
\[
 \mathbb P_i^*(X>t)=\frac{(e^{-B(t)J}v)_i^2}{p_i}. \tag{1}
\]
In particular when \(p_1>p_2\), putting \(D(t)=B(\infty)-B(t)\) gives
\[
 \mathbb P_2^*(X>t)=\frac{p_1-p_2}{p_2}\sinh^2D(t),\qquad
 \mathbb P_1^*(X>t)=\frac{p_1-p_2}{p_1}\cosh^2D(t). \tag{2}
\]
Thus the minority tail and the majority excess over its unmatched atom have their exact equivalents obtained by replacing \(\sinh^2D(t)\) by \(e^{-2(1-c)t}/[16(1-c)^2t^2]\). The unmatched atom itself agrees with the elementary intensity balance, rather than being a new identification.

More generally, for **every** integer \(k\ge2\) with \(k\) equally likely colors, every color has the same exact tail
\[
 \mathbb P_i^*(X>t)
   =\exp\left[-\frac{k-1}{k}\int_0^t\frac{1-e^{-2u}}{u}\,du\right]
   \sim e^{-\gamma(k-1)/k}(2t)^{-(k-1)/k}, \tag{3}
\]
where \(\gamma\) is Euler's constant. In the classical equal-rate red-blue convention with **each** color of rate one, this is \(e^{-\gamma/2}/(2\sqrt t)\) at \(k=2\), including the constant.

**Primary comparison.** [Holroyd–Pemantle–Peres–Schramm (2009), Theorems 2 and 6](https://www.numdam.org/item/AIHPB_2009__45_1_266_0.pdf#page=4) give the critical infinite \(1/2\)-moment and \(O(t^{-1/2})\) for the standard one-dimensional two-color model, not the exact law or amplitude. [Holroyd–Janson–Wästlund (2022), Theorem 4 and discussion](https://arxiv.org/pdf/2012.07129) treat broader cost-minimal matchings and the same stable specialization, with power bounds rather than these equivalents. [Holroyd–Martin–Peres (2020), §1.1 and Theorem 2](https://arxiv.org/pdf/1708.04519#page=4) explicitly discuss the symmetric multicolor matching model, already noting existence of perfect matching at equal probabilities by symmetry/ergodicity. Their high-dimensional/PWIT analysis and asymmetric problem in which a color can match itself are different: the asymmetric case is not settled here. [Faggionato–Roberto–Toninelli (2014), Theorem 2.6, Remark 2.7 and Lemma 7.2](https://doi.org/10.1214/12-AAP917) give renewal and scalar arctanh linearization for hierarchical one-dimensional double/triple coalescence, including pure triple mergers. This is a close uncolored precedent, not a proof of the colored matrix cutoff equations below. Targeted primary searches through 18 December 2026 did not locate the stated colored laws; this is not a certification of novelty.

## 1. Cutoff barriers and the half-line and gap kernels

At a cutoff \(t\), process compatible edges in increasing length through \(t\), accepting an edge exactly when both endpoints are still unmatched. The original Poisson gaps larger than \(t\) cut the input into finite components almost surely, also on a half-line and with finitely many added points. Thus this construction is finite in each component, has no ties almost surely, and is consistent as \(t\) increases. In the limit it is stable: a blocking pair at distance \(u\) would have been matched at its turn. Conversely every stable matching agrees on edges of length \(\le t\) by the greedy induction on each finite component (all other potential partners for unused points are longer). Finite intervals use the same algorithm.

A point still unmatched immediately before or at a cutoff is a **barrier**: no already selected edge straddles it. Indeed, at least one endpoint of a compatible edge is compatible with the middle point; the shorter edge to this middle point would already have been accepted since its two endpoints were both then free. This argument applies to a set of any finitely many prescribed surviving points. More precisely, to test that all these points survive, one may run the cutoff matching in the intervening gaps and the two exterior intervals, with the prescribed points included as endpoints. If they survive in every piece, their union is the global cutoff result: a candidate outside a single piece crosses one of the boundaries; at least one of its compatible links to that boundary is shorter, and the corresponding endpoint must already have been matched at shorter distance in its own piece. To check the latter assertion when the link spans several prescribed boundaries, take a compatible crossed boundary if one is adjacent to its endpoint's piece; if neither endpoint is compatible with its respective adjacent boundary, the two distinct-colored endpoints have adjacent boundaries of their own colors. Then along the list of crossed boundaries there are consecutive differently colored boundaries at distance strictly smaller than the candidate edge; these cannot both survive an applicable cutoff. This also proves the converse: once the prescribed points survive globally, every accepted edge lies in one piece, whose sorted-edge rules are identical.

For a half-line with an added point of color \(i\) at the endpoint, let \(H_i(t)\) be its survival probability. By the barrier with a single point and the two independent Poisson halves,
\[
                  \mathbb P_i^*(X>t)=H_i(t)^2 . \tag{4}
\]
For the finite interval \([0,x]\) with both endpoints added, let \(F_{ij}(t,x)\) be the probability that they survive cutoff \(t\), with **all interior points already matched**, conditional on endpoint colors \(i,j\). Write \(G_{ij}(t,x)=\sqrt{p_i p_j}\,F_{ij}(t,x)\). Reflection makes \(G(t,x)\) symmetric. Define \(W_{ij}(u)=F_{ij}(u^-,u)\) as the probability just before the endpoint edge of length \(u\) would be considered, and
\[
 K_{ij}(u)=\mathbf 1_{\{i\ne j\}}\sqrt{p_i p_j}\,W_{ij}(u),\qquad h_i(t)=\sqrt{p_i}\,H_i(t).
\]
An edge from the half-line root of color \(i\) to a point at \(u\) of color \(j\ne i\) is selected if and only if the interior clears before \(u\), both endpoints survive in \([0,u]\) until just before this step, and the second endpoint also survives the separate exterior half-line. In necessity an interior survivor would give a shorter compatible edge to one of the two endpoints. Sufficiency follows by the barrier factorization. The Poisson insertion formula counts this single possible root match, and gives
\[
                        h(t)=v-\int_0^t K(u)h(u)\,du . \tag{5}
\]

## 2. Exact interval balance and linearization

Let \(G_s(t)=\int_0^\infty e^{-s x}G(t,x)\,dx\), \(s>0\). Initially \(G_s(0)=vv^{\mathsf T}/(1+s)\) since the no-interior-point probability is \(e^{-x}\). The exact integral evolution is
\[
 G_s(t)=G_s(0)+
      \int_0^t e^{-s u}\big(G_s(u)K(u)G_s(u)-K(u)\big)\,du . \tag{6}
\]
Here is a direct derivation avoiding a formal generator. For each fixed interval, the event defining \(F_{ij}\) can be gained only at the last interior match and, once gained, lost only when the two compatible endpoints match each other at distance \(x\). The loss weight integrated over \(x\le t\) is \(\int_0^t e^{-s u}K(u)\,du\), since the event just before loss is \(W_{ij}(x)\). For a gain at length \(u\), insert the ordered pair of last interior points at \(y,y+u\) by the two-point Poisson insertion formula. Immediately before \(u\), the four designated points must be exactly the survivors. The independent pieces have gap probabilities \(F_{ia}(u,y),W_{ab}(u),F_{bj}(u,x-u-y)\), with \(a\ne b\). The time cutoff boundary in the outer gaps is immaterial for Lebesgue-a.e. \(y,x\), and there is no equal competing edge at this step almost surely (deterministically tied forced-point distances lie on sets of integration measure zero). By the barrier test this is also sufficient, and that selected interior edge is unique. Integrate \(0<y<x-u\), use \(x=u+y+(x-u-y)\) and then integrate in \(x\); the two outer Laplace factors, the middle kernel, and \(e^{-s u}\) give the gain in (6). All gain and loss integrals over finite cutoff times are finite by \(F_{ij}\le1\); Tonelli and absolute continuity apply.

For completeness, \(G_s(t)\) always has operator norm strictly less than one. At any finite \(t\) the surviving process has points arbitrarily far to both sides: the independent runs of two original gaps \(>t\) give infinitely many isolated vertices. Under the Palm law of a color \(i\) point, integrate over the next survivor on its right. The probability density for it to be color \(j\) at \(x\), and for the original Palm point to survive, is \(p_j H_i(t)F_{ij}(t,x)H_j(t)\) by the three-piece test and Poisson insertion. Its integral summed over \(j\) is \(H_i(t)^2\). Thus the integral \(G_0(t)\) without the Laplace factor is finite entrywise and satisfies \(G_0(t)h(t)=h(t)\), with every \(h_i(t)>0\) (no points in the first length \(t\) suffices). For \(s>0\) each weighted row satisfies \((G_s(t)h(t))_i<h_i(t)\) since the supporting gaps have positive length. Similarity by the positive diagonal \(h\) gives spectral radius \(<1\); the matrix is symmetric.

Set \(U_s(t)=(I-G_s(t))(I+G_s(t))^{-1}\). Differentiating (6) almost everywhere gives the exact linear equation
\[
 U_s'(t)=e^{-s t}(K(t)U_s(t)+U_s(t)K(t)),\qquad
 U_s(0)=I-\frac{2}{s+2}vv^{\mathsf T}. \tag{7}
\]
For example, the identity uses
\((I+G)K(I-G)+(I-G)K(I+G)=2(K-GKG)\).
Also \(G_s(t)\) becomes diagonal as \(t\to\infty\): off-diagonal compatible gaps have \(x>t\), bounded in transform by \(e^{-s t}/s\), and same-color endpoint survival with interior cleared is an increasing event in \(t\). The diagonal limits are finite and nonnegative, so \(U_s(\infty)\) is diagonal as well.

## 3. Two colors, and equal probabilities with any number of colors

With two colors \(K(t)=b(t)J\), where \(b(t)=K_{12}(t)\), and all these matrices commute. Write \(A_s(t)=\int_0^t e^{-s u}b(u)\,du\). Then
\[
 U_s(t)=e^{A_s(t)J}U_s(0)e^{A_s(t)J}.
\]
The off-diagonal entry at infinity is zero, while the initial trace and off-diagonal entry are \(2(s+1)/(s+2)\) and \(-2\sqrt{p_1p_2}/(s+2)\). Using \(e^{AJ}=I\cosh A+J\sinh A\) gives
\[
 \tanh(2A_s(\infty))=\frac{2\sqrt{p_1p_2}}{s+1},
 \qquad A_s(\infty)=\frac14\log\frac{s+1+c}{s+1-c}.
\]
Laplace uniqueness and the elementary identity
\(\int_0^\infty (e^{-a u}-e^{-b u})\,du/u=\log(b/a)\) for \(0<a\le b\) give
\[
                         b(u)=\frac{e^{-(1-c)u}-e^{-(1+c)u}}{4u} .
\]
Equation (5) now gives \(h(t)=e^{-B(t)J}v\), proving (1). For \(p_1>p_2\), the integral to infinity has \(\tanh B(\infty)=\sqrt{p_2/p_1}\), so \(h(\infty)=(\sqrt{p_1-p_2},0)^{\mathsf T}\). Hence \(h(t)=e^{D(t)J}h(\infty)\), giving (2) and the exponential equivalents by direct integration at the lower endpoint of the tail integral.

With \(k\) equally likely colors, put \(R=\mathbf1\mathbf1^{\mathsf T}-I\). By color symmetry \(K(t)=b(t)R\). The two eigenspaces are the all-ones line and its orthogonal complement, where \(R\) has eigenvalues \(k-1\) and \(-1\), and \(U_s(0)\) has eigenvalues \(s/(s+2)\) and \(1\). Thus the eigenvalues of \(U_s(t)\) are
\[
             \frac{s}{s+2} e^{2(k-1) A_s(t)},\qquad e^{-2A_s(t)} .
\]
The diagonal terminal matrix is scalar by symmetry, so the two expressions agree at infinity. It follows that \(A_s(\infty)=(2k)^{-1}\log((s+2)/s)\) and
\(b(u)=(1-e^{-2u})/(2ku)\). Equation (5) now gives (3), since \(v=\mathbf1/\sqrt{k}\) and
\(\int_0^z(1-e^{-u})\,du/u=\log z+\gamma+o(1)\).

The same formulas also determine the finite-cutoff adjacent-survivor gap kernel: its \((i,j)\) Laplace transform is \(h_j(t)\,(G_s(t))_{ij}/h_i(t)\) under the Palm law of a surviving color \(i\) point, as already used in §2. This is a local cutoff identity, not an assertion about the asymmetric model or arbitrary unequal multicolor probabilities.
