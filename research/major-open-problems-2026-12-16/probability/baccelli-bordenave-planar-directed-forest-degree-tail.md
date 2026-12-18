# Sharp degree tails in the planar directed Poisson spanning forest

Research proof, 18 December 2026. For the planar unit-rate Poisson directed spanning forest, direct each point to its nearest point strictly above it. Under the Palm law with a point at the origin, let \(D\) be the number of children of the origin. Then
\[
 \boxed{\ \lim_{k\to\infty}-k^{-2}\log P^0(D\ge k)=\frac34\log 2.\ } \tag{1}
\]
In the stationary graph let \(M(L)\) be the maximum in-degree of its vertices in \([-L/2,L/2]^2\), with the forest still formed in the whole plane. Almost surely
\[
 \frac{M(L)}{\sqrt{\log(L^2)}}\ \longrightarrow\ \frac{2}{\sqrt{3\log2}}.
 \tag{2}
\]
The out-degree adds one, so the same extreme law applies to total degree. Rescaling shows that the Palm law is independent of the positive constant Poisson intensity.

This concerns [Bordenave, *Analyse Stochastique des Réseaux Spatiaux*, thesis (2006), §2.7.3, p. 91](https://www.di.ens.fr/~baccelli/Evaluation/Bordenave.pdf), where the degree distribution is identified as unknown and the DSF is proposed as the first case, and [Baccelli–Bordenave, *The radial spanning tree of a Poisson point process*, Ann. Appl. Probab. 17 (2007), §2.3 and Lemma 1](https://doi.org/10.1214/105051606000000826), which establish the mean/unbounded support properties in their respective models. Our result determines the exact logarithmic tail, not all the individual degree probabilities. The radial model is not used in this proof.

## 1. The same-side doubling constraint

Write a child as \((u,-v)\), \(v>0\). Its exclusion set is the open half-disc of radius \(\sqrt{u^2+v^2}\) centered there and lying above its own horizontal line. The root lies on its boundary. If a deeper child \(i\) and a shallower child \(j\) have horizontal coordinates of the same sign, put \(s_i=|u_i|,\ s_j=|u_j|\). Child \(j\) is an admissible parent candidate of \(i\), so its distance to \(i\) is at least the distance from \(i\) to the origin. Equivalently
\[
 s_j(s_j-2s_i)\ \ge\ v_j(2v_i-v_j)\ \ge\ v_j^2>0.
 \tag{3}
\]
Thus \(s_j>2s_i\); in particular \(v_j<s_j\). Order the \(m\) children in one horizontal half-plane by decreasing depths. For any configuration with all radii at most \(R\), the \(i\)-th horizontal coordinate satisfies \(s_i\le R\,2^{-(m-i)}\). If \(m\ge2\), then all depths except the first are at most \(v_2\le s_2\le R2^{-(m-2)}\). We get the volume bound in this ordered group
\[
 R^{2m}2^{-E(m)},\qquad
 E(0)=E(1)=0,\quad
 E(m)=\frac{m(m-1)}2+(m-1)(m-2)\quad(m\ge2).
 \tag{4}
\]
This is a rectangular enclosure, so it counts even configurations not satisfying all the cross-constraints. The vertical restriction common to the \(m-1\) later children is crucial: lateral separation alone would miss a factor three in the exponent.

## 2. Upper probability bound

Apply the Poisson factorial moment formula to \(E^0\binom Dk\), an upper bound for \(P^0(D\ge k)\). For each inserted configuration to give \(k\) children it must satisfy both the pair restrictions and the absence of any other Poisson point in the union of the \(k\) exclusion half-discs. If the maximal child radius is \(R\), the union has area at least \(c_0R^2\), \(c_0=\pi/2\). Conditional on prescribing \(m\) children on the left and \(k-m\) on the right, impose the indicated descending-depth ordering in each group: the factor from assigning labels to sides and orders is \(\binom{k}{m}m!(k-m)!\), canceling the unordered factorial denominator. Therefore (4) gives
\[
 \begin{split}
 P^0(D\ge k)&\le
 \sum_{m=0}^k 2^{-E(m)-E(k-m)}
             \int_0^\infty 2c_0 r^{2k+1}e^{-c_0 r^2}\,dr\\
 &= c_0^{-k}k!\sum_{m=0}^k 2^{-E(m)-E(k-m)} .
 \end{split}
\]
In the first line use \(e^{-c_0R^2}=\int_R^\infty2c_0r e^{-c_0r^2}\,dr\) and Tonelli on the positional volumes. As \(E(m)\ge \frac32m^2-O(m)\) and \(m^2+(k-m)^2\ge k^2/2\), this proves the upper \(\log P^0(D\ge k)\le-(3/4)\log 2\, k^2+O(k\log k)\).

## 3. Lower configurations, including a random root

Fix \(q>2\). Split the \(k\) children as evenly as possible between the two horizontal sides, with sizes \(m_\pm\), and fix a constant \(R>0\). On either side the nominal absolute horizontal coordinates are \(s_i=R q^{i-m_\pm}\), \(1\le i\le m_\pm\). Set \(s_*=\min s_i=R q^{1-\max m_\pm}\). Around each nominal horizontal coordinate take an interval of width \(c_1s_i\), with \(c_1>0\) fixed sufficiently small that all successive absolute lateral ratios are at least \(2+\epsilon_q\) for some \(\epsilon_q>0\). Choose their depth coordinates in \(m_\pm\) disjoint ordered subintervals of \((0,\eta s_*)\) whose lengths are \(\eta s_*/(2m_\pm)\), listed in strictly decreasing depth order. Choose \(\eta>0\) sufficiently small as a function of \(q,c_1\).

Any chosen point in each box is compatible. On the same side, the margin \(s_j(s_j-2s_i)\) for a shallower point has a fixed positive lower bound times \(s_*^2\), while \(v_j(2v_i-v_j)\le2\eta^2s_*^2\). On opposite sides the two displacements have negative scalar product, so their squared separation exceeds either squared radius, irrespective of the depth order. All candidate points and their exclusion discs are in a single fixed square independent of \(k\). Demand one Poisson point in each box and none elsewhere in that square. Under the Palm law the root is inserted at zero. For the ordinary stationary process we may instead require exactly one extra point in a root rectangle of side lengths comparable to \(s_*\) centered horizontally at zero with its vertical coordinate in \([0,c_2s_*]\). Choose \(c_2>0\) sufficiently small. The root is above all the children, their relative depths are increased by the same amount, all lateral ratios still exceed \(2+\epsilon_q/2\), and all these strict compatibility margins persist. Enlarge the fixed square once if necessary. These events guarantee at least \(k\) children regardless of the Poisson configuration outside the square.

The Poisson probability is \(e^{-\mathrm{area}(\text{square})}\) times the product of the box areas (including the optional root box). In its logarithm the horizontal widths contribute
\[
 -(\log q)\tfrac12\sum_\pm m_\pm(m_\pm-1)+O(k),
\]
and the vertical widths contribute \(k(1-\max m_\pm)\log q+O(k\log k)\). The additional root box costs only \(O(k)\) logarithm. Hence in both versions the log-probability is at least \(-(3/4)(\log q)k^2-O_q(k\log k)\). Sending \(q\downarrow2\) proves (1).

To prove (2), put \(C=(3/4)\log 2\). The expected number of window vertices with \(D\ge k\) is \(L^2P^0(D\ge k)\), by Mecke. Use (1) with \(k=\lceil(1+\epsilon)\sqrt{\log(L^2)/C}\rceil\); the upper failure probabilities are summable over \(L=2^j\). For the lower bound pack a constant times \(L^2\) disjoint fixed-size squares into the window and use the local ordinary-Poisson root events independently with \(k=\lfloor(1-\epsilon)\sqrt{\log(L^2)/C}\rfloor\). Choose \(q>2\) close enough to 2 that \((1-\epsilon)^2(\log q)/(\log 2)<1\). The probability of no successful square is then at most \(\exp[-L^{c_\epsilon}]\) for large dyadic \(L\). Borel–Cantelli, monotonicity between dyadic side lengths and a countable sequence \(\epsilon\downarrow0\) give the almost sure statement.

## 4. Prior scope

Direct searches for degree tails, factorial moments and maximum degree of the Poisson DSF did not locate (1)–(2). The 2007 work states that the degree of a DSF vertex is not bounded and that the radial-tree supremum is unbounded, not its tail. Recent DSF articles center on connectivity, coalescence and the Brownian web/dimension transition, separate from this local rare-degree calculation. This is a targeted priority check rather than an exhaustive certification.
