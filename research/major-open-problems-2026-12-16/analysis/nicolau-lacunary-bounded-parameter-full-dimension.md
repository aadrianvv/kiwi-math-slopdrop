# Bounded lacunary sums on a full-dimensional set of bases at every fixed point

Research draft, 18 December 2026.

Let \(\Phi:\mathbb R/\mathbb Z\to\mathbb R^d\) be Lipschitz, with \(0\) in the relative interior of the convex hull of its image. For every \(x\ne0\) and \(A_0>1\), the set
\[
E_x(A_0)=
 \left\{\lambda>A_0:\ 
  \sup_{N\ge1}\left|\sum_{n=1}^N\Phi(\lambda^n x)\right|<\infty\right\}
\]
has Hausdorff dimension \(1\); the same is true after restricting to transcendental \(\lambda\). In particular this applies to **every finite family of centered Lipschitz periodic observables** simultaneously. The bound in the definition of \(E_x(A_0)\) can in fact be replaced by a single finite constant depending only on \(\Phi\), not on \(x,A_0\). For \(\Phi=0\) the statement is immediate.

For every fixed \(\lambda\) outside the countable set of bases with a rational power, and any nonzero smooth centered scalar observable, classical metric lacunary theory instead gives unboundedness for almost every \(x\). Thus, even when the literal per-base assertion in [Nicolau's Oberwolfach 2010 question 6(2)](https://publications.mfo.de/bitstream/handle/mfo/3207/OWR_2010_49.pdf?isAllowed=y&sequence=1#page=60) holds, it cannot be upgraded to a full-measure set of \(x\) working simultaneously for all such bases. The new theorem concerns this reversed-quantifier exceptional set, not novelty of the old positive-variance limit theorems.

## 1. Choosing a short phase interval against the accumulated sum

Work in \(V=\operatorname{span}\Phi(\mathbb T)\) with the Euclidean norm. The relative-interior assumption gives some \(\delta>0\) with the radius-\(4\delta\) ball in \(V\) contained in the convex hull; its affine span is \(V\) because it contains zero. Consequently for every unit \(v\in V\) there is a phase \(u_v\) with \(\langle v,\Phi(u_v)\rangle\le -4\delta\). Choose a common \(0<\eta<1/4\) small enough that on a closed phase interval of length \(\eta\) about \(u_v\) (considered modulo one),
\[
\langle v,\Phi(u)\rangle\le-3\delta .
\tag{1}
\]
This holds uniformly by the Lipschitz bound. Put \(M=\|\Phi\|_\infty\), \(L=\operatorname{Lip}\Phi\). For a centered finite family the relative-interior hypothesis follows automatically: if zero were on a supporting boundary in \(V\), a nonzero linear functional would be nonnegative on every value and have integral zero, hence vanish identically, contrary to the definition of \(V\).

Let \(P_n(\lambda)=x\lambda^n\) and \(S_n(\lambda)=\sum_{i=1}^n\Phi(P_i(\lambda))\). On \(\lambda\ge2\), for \(n\ge2\) one has
\[
\frac{\sum_{i=1}^{n-1}|P_i'(\lambda)|}{|P_{n-1}'(\lambda)|}
=\sum_{i=1}^{n-1}\frac{i}{n-1}\lambda^{i-n+1}
\le2,\qquad
\frac{|P_n'(\lambda)|}{|P_{n-1}'(\lambda)|}=\frac n{n-1}\lambda\ge\lambda.
\tag{2}
\]
On any closed parameter interval \(I\) on which \(P_{n-1}(I)\) has length \(\eta\), integration of the first derivative bound shows that the oscillation of \(S_{n-1}\) is at most \(D=2L\eta\). Equivalently apply the Lipschitz bound to each \(\Phi(P_i)\) and sum the exact integrated differences; no differentiability of \(\Phi\) is needed.

Choose a representative \(S_*=S_{n-1}(\lambda_*)\) in each such interval. If nonzero, choose the phase interval of (1) using \(v=S_*/|S_*|\), and if zero choose any phase interval of length \(\eta\). Whenever its phase condition at time \(n\) is met,
\[
\langle S_{n-1}(\lambda),\Phi(P_n(\lambda))\rangle
\le -3\delta |S_{n-1}(\lambda)|+(3\delta+M)D .
\]
The displayed bound also holds if \(S_*=0\), since then \(|S_{n-1}(\lambda)|\le D\). For a constant \(R=R(\Phi)\) sufficiently large, this implies \(|S_n(\lambda)|\le|S_{n-1}(\lambda)|\) when \(|S_{n-1}(\lambda)|\ge R\), by expanding the square of the norm and using \(|\Phi|\le M\). When the preceding norm is \(<R\) the next is at most \(R+M\). Thus any construction implementing these chosen phase conditions gives \(\sup_N |S_N|\le R+M\), since the first term has norm at most \(M\). The interval at each step is chosen in feedback from the preceding sum and may differ between parameter branches.

## 2. Cantor selection and dimension

Fix \(x\ne0\), choose \(A\) arbitrarily large, and use the base window \([A,U]\) with \(U=A+2/|x|\), so that \(P_1([A,U])\) has length two. Start with one closed interval \(I\) mapping under \(P_1\) to an interval of length \(\eta\). At step \(n\ge2\), each parent interval maps under \(P_{n-1}\) to an interval of length \(\eta\). By the second inequality in (2), its image under \(P_n\) has length at least \(A\eta\). It therefore contains at least \(b=\lfloor A\eta\rfloor-2\) distinct integer translates of the chosen closed phase interval of length \(\eta\). Retain exactly \(b\ge2\) of their closed inverse images. The sign of \(x\) merely changes the monotonicity orientation. At each chosen parameter every finite sum along this branch obeys the bound in §1.

The level-\(n\) cylinder diameters tend to zero, because \(|P_n'|\ge |x|n A^{n-1}\) on the full base window. Distinct cylinders at level \(n\) are at distance at least
\[
g_n=\frac{1-\eta}{|x|n U^{n-1}} .
\tag{3}
\]
Indeed, at their first sibling split at some \(j\le n\), the \(P_j\)-images of the siblings are separated by at least \(1-\eta\); the bound \(|P_j'|\le |x|nU^{n-1}\) gives (3) by the mean-value theorem.

Give each cylinder equal mass, with mass \(b^{-(n-1)}\) at level \(n\). An interval of length \(r\) with \(g_n\le r<g_{n-1}\) meets at most two level \(n-1\) cylinders, giving mass at most \(2b^{-(n-2)}\). Since \(g_n\) is a fixed multiple of \(n^{-1}U^{-(n-1)}\), this is \(O(r^s)\) for all \(s<\log b/\log U\). Hence the compact set has Hausdorff dimension at least
\[
\frac{\log(\lfloor A\eta\rfloor-2)}{\log(A+2/|x|)} .
\]
Letting \(A\to\infty\) past \(A_0\) proves full dimension. Removing algebraic bases deletes only a countable set, so does not change the dimension. The construction gives the same bound \(R+M\) for all these sets.

## 3. Prior and the fixed-base contrast

- [Nicolau's 2010 question 6(2), printed p. 2872](https://publications.mfo.de/bitstream/handle/mfo/3207/OWR_2010_49.pdf?isAllowed=y&sequence=1#page=60) asks which smooth scalar functions give almost-sure unboundedness for every fixed base. The exceptional sets above reverse the order in which the base and point are fixed.
- Bernard Petit, [*Le théorème limite central pour des sommes de Riesz–Raikov*, Theorems 1–2](https://doi.org/10.1007/BF01192715), Z. Wahrscheinlichkeitstheorie verw. Gebiete / Probab. Theory Relat. Fields 93 (1992), 407–438: for \(\lambda^r=a/b\) its least positive rational power, the variance vanishes exactly for the coboundaries \(g(a\cdot)-g(b\cdot)\). Its Fourier proof uses orbit sums. [Katusi Fukuyama, 2000, introduction](https://doi.org/10.1017/S0143385700000729) records Berkes's CLT for all real bases \(>1\), Petit's variance in the rational-power case, and Fukuyama's determination of the variance for all bases without rational powers. Those fixed-base results and the construction above are compatible.
- [Bugeaud, *Distribution Modulo One and Diophantine Approximation*](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=64) records Pollington's full-dimension construction prescribing a single fixed arc for the fractional parts of \(x\lambda^n\). [Bugeaud–Moshchevitin, Math. Z. 271 (2012), 627–637](https://doi.org/10.1007/s00209-011-0881-z) and [Kahane, C. R. Math. 352 (2014), 383–385](https://doi.org/10.1016/j.crma.2013.12.014) study prescribed sequences of target phases for powers. These are antecedents for the interval geometry; a prescribed phase sequence with only fixed positive precision does not give bounded accumulated sums. The additional mechanism here is the adaptive phase choice based on the vector sum and monotone-cylinder control of its variation.
