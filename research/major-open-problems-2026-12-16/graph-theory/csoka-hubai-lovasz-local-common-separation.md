# Common graphs, cut-local common graphs, and uniform-local common graphs are distinct classes

17 December 2026. Research draft, independently proof-checked.

Two existence questions in Csóka–Hubai–Lovász (preprint 2019, J. Graph Theory 102 (2023), §5) have affirmative answers, in each case witnessed by an explicit connected simple bouquet of cycles: one graph is cut-locally common but not common, and a second is uniformly locally common but not cut-locally common. These proofs do not classify weakly locally common graphs and do not require that bipartite noncommon graphs exist.

## 1. Normalization and two local inequalities

For a bounded real symmetric measurable kernel U on the square of a probability space, write t(F,U) for the usual homomorphism integral. We may take the space to be [0,1]. Write
\[
M_F(U)=\tfrac12\{t(F,1+U)+t(F,1-U)\},\qquad
\|U\|_\square=\sup_{A,B}\left|\int_{A\times B} U\right|.
\]
Here and below signed perturbations have \(\|U\|_\infty\le1\). The two [0,1]-valued colors are (1+U)/2 and (1−U)/2, so the unscaled random benchmark is M_F=1. Common means M_F≥1 for all such U. Uniform local commonness requires M_F≥1 on a fixed positive L-infinity ball; cut local commonness requires M_F≥1 on a fixed positive cut-norm ball, with the ambient limitation \(\|U\|_\infty\le1\) retained. These are unchanged by scaling U by 2 if one parametrizes the perturbation around the constant color 1/2.

By expanding in edge subsets, \(M_F(U)-1\) is the sum of \(t(H,U)\) over all nonempty even-cardinality edge subsets of F, with H the selected-edge graph and isolated vertices ignored. Let \(T=T_U\) be the self-adjoint integral operator on L², \(d=T1\), \(D=\|d\|_2^2=t(P_3,U)\) (P_3 is a two-edge path on three vertices), \(C=t(C_4,U)=\operatorname{tr}(T^4)\), and \(\sigma=\|T\|_{2\to2}\). If F contains a C4, its expansion has at least one term D and at least one term C. Every two-edge term is nonnegative (D or \((\int d)^2\)), and a single even cycle contributes a nonnegative trace of an even power.

For a cycle of length \(\ell\ge3\), write \(P_\ell^{\mathrm{root}}(x)\) for its homomorphism integral with one vertex fixed at x, and \(U_x(y)=U(x,y)\). Fubini gives \(P_\ell^{\mathrm{root}}(x)=\langle U_x,T^{\ell-2}U_x\rangle\) almost everywhere. Hence with \(\varepsilon=\|U\|_\infty\),
\[
 \|P_\ell^{\mathrm{root}}\|_2
 \le \varepsilon\left(\int\|T^{\ell-2}U_x\|_2^2\,dx\right)^{1/2}
 =\varepsilon\big(\operatorname{tr}(T^{2\ell-2})\big)^{1/2}
 \le\varepsilon\sigma^{\ell-3}\sqrt C.                  \tag{1}
\]
The middle identity is the squared Hilbert–Schmidt norm of \(T^{\ell-1}\). In particular (1) is at most \(\varepsilon^{\ell-2}\sqrt C\), since \(\sigma\le\varepsilon\). The rooted integral of a single leaf edge is d. When two rooted pieces have disjoint interiors and their root vertices are either different or the same, first integrate their interiors. After bounding all remaining edges in supremum norm, the absolute integral is bounded by the product of the two rooted L² norms, by either the separate L¹≤L² bounds or Cauchy–Schwarz at a shared root.

**Uniform theorem.** Every cactus containing a four-cycle is uniformly locally common. Here a cactus may be disconnected, and is a simple graph all of whose connected blocks are individual bridges or simple cycles. The same property holds for every selected-edge graph H. Let k≥4 be even and suppose H is not one even cycle. If H has several nontrivial components, take a terminal block in two components. If H is connected with several blocks, take two leaves of its block–cut-vertex tree; these are terminal blocks, because each cut-vertex node has degree at least two. Each terminal block is either (a) a leaf edge with the other end as its root or (b) a cycle with its unique attachment as its root. If a selected component is a single bridge or cycle, any vertex can serve as root. This covers trees, lone K2 components, and two terminal blocks with the same attachment. The only excluded connected single-block case with even k is a single even cycle, already positive.

The two pieces are interior-disjoint. If there are respectively two leaf edges, one leaf and one cycle, or two cycles, (1) and the \(\varepsilon\)-bounds on the remaining edges give
\[
 |t(H,U)|\le \varepsilon^{k-2}D,\qquad
 \varepsilon^{k-3}\sqrt{DC},\qquad
 \varepsilon^{k-4}C,
\]
respectively. In the last case k≥6, so each estimate is at most \(\varepsilon(D+C)\) when \(\varepsilon\le1\). Retaining one D and one C, discarding other nonnegative terms, and paying for at most \(2^{|E(F)|}\) terms proves
\[
 M_F(U)-1\ge(1-2^{|E(F)|}\varepsilon)(D+C).
\]
No assertion about cut local commonness follows by this estimate, because in the cut ball the ambient amplitude need not tend to zero.

**Cut theorem.** Every triangle-free bouquet of cycles containing a four-cycle is cut-locally common. A bouquet means that all cycles share a single common hub, with pairwise disjoint other vertices and no added edges. Put \(\delta=\|U\|_\square\), with \(\varepsilon\le1\). The layer-cake inequality gives \(|\langle Tf,g\rangle|\le4\delta\|f\|_\infty\|g\|_\infty\). If \(\sigma>0\), compact self-adjointness gives a real eigenfunction \(\phi\) for an eigenvalue of modulus \(\sigma\), \(\|\phi\|_2=1\). The integral equation gives \(\sigma\|\phi\|_\infty\le\|\phi\|_1\le1\). Consequently \(\sigma\le(4\delta)^{1/3}\).

Consider a term H on at least four edges in the expansion. If H contains a cycle, every such cycle is a whole original simple cycle in the bouquet and is attached to any remaining incident part only at the hub. If H is a single cycle, it is even and positive. Otherwise select such a terminal cycle and a second terminal piece of the preceding types; if they are in the same component this means another intact cycle or an outward leaf of a remaining pendant path, and if in separate components one can take a block in the other component. The absence of triangles gives \(\ell\ge4\) for the first cycle, so its rooted L² norm in (1) is at most \(\sigma\sqrt C\), while the other piece contributes at most \(\sqrt D\) or \(\sqrt C\). All remaining edges have modulus at most one. Thus \(|t(H,U)|\le\sigma(D+C)\).

If H is a forest with a nonstar tree component, take the two endpoints of a diameter path in that tree. They are leaves and their neighbors are distinct. Integrate the two leaf edges and all off-path branches. The latter give one-variable multipliers bounded in absolute value by one at each path vertex. The shortened path between the two leaf neighbors contains at least one edge; its operator integral has one or more T factors between pointwise multiplications of norm at most one, with d at both ends. Its absolute value is at most \(\sigma D\); the other components have absolute density at most one. If all nontrivial components are stars, a sole even-sized star has nonnegative density \(\int d^k\); an even number of isolated edges has nonnegative density \((\int d)^k\). In the remaining case at least one star has ≥2 edges and bounds its component by D using \(\|d\|_\infty\le1\), while some other nontrivial component has density at most \(4\delta\) in modulus: fix all vertices except the endpoints of one edge and apply the layer-cake inequality to the remaining one-variable factors. The graph is simple, so there is no second factor depending simultaneously on those same two variables. Thus the remaining term is at most \(4\delta D\). All cases give
\[
 M_F(U)-1\ge\big(1-2^{|E(F)|}(\sigma+4\delta)\big)(D+C).
\]
As \(\delta\downarrow0\) the right hand coefficient tends to one uniformly in all admissible U.

## 2. A noncommon graph which is cut-locally common

Use the four equally sized cells indexed by \(G=\mathbb F_2^2\), with nontrivial characters \(\chi_1,\chi_2,\chi_3=\chi_1\chi_2\), and define U by the value
\[
 U(x,y)=\big(8\chi_1(x+y)+8\chi_2(x+y)-9\chi_3(x+y)\big)/25
\]
on the cell of group labels x,y. This is real symmetric, translation invariant, has row integral zero and \(\|U\|_\infty\le(8+8+9)/25=1\). Its only nonzero operator eigenvalues are \(8/25,8/25,-9/25\). Set \(s_\ell=\operatorname{tr}(T_U^\ell)\), and
\[
 s_5=A=6487/25^5,\quad s_7=-B=-588665/25^7,\quad s_4=C_0=14753/25^4.
\]
A rooted cycle integral for either color \(1\pm U\) does not depend on the root cell, by translation invariance. Its constant equals the cycle trace \(1+(\pm1)^\ell s_\ell\), because the constant function is an eigenvector of eigenvalue 1 and the other nonzero eigenvalues are those of \(\pm T_U\). For a bouquet the cycle integrals therefore multiply exactly at the shared hub.

Let \(F_1\) be the bouquet of one C4, \(M=588665\) copies of C5 and \(N=4054375\) copies of C7. The cut theorem applies. The counts satisfy \(M A=N B\). For either sign each logarithm has positive argument, and
\[
 \log t(F_1,1\pm U)
 =\log(1+C_0)+M\log(1\pm A)+N\log(1\mp B)
 \le C_0-\frac{M A^2}{2(1+A)^2}<0.
\]
The first inequality uses \(\log(1+x)\le x\) for the C4 and C7 terms and \(\log(1+x)\le x-x^2/[2(1+A)^2]\) for \(|x|\le A\), by the bound on the second derivative. For the last strict inequality it suffices that \(1/2000<A<1/1000,\ M>500000,\ C_0<1/25\): replacing \(1+A\) by \(11/10\) still makes the displayed penalty exceed \(1/25\). Thus both colors individually beat the random benchmark downward, proving noncommonness.

## 3. A uniformly locally common graph which is not cut-locally common

Let \(F_2\) be the bouquet of sixty triangles, sixty pentagons, and one four-cycle. Its edge count is \(E=484\). The uniform theorem applies. We construct signed kernels U_q in the cut ball tending to zero which defeat both colors simultaneously.

Take \(q=2^k\ge4\), index equally weighted cells by \(\mathbb F_q^2\), choose any \(r=q/4\) directions among the \(q+1\) one-dimensional \(\mathbb F_q\)-subspaces, and let A(x,y) equal 1 precisely when \(x-y\ne0\) lies in a chosen direction. Put \(p=r(q-1)/q^2\) and \(V=A-p\). Every nontrivial additive character of \(\mathbb F_q^2\) is trivial on exactly one direction: write it using the trace of a nonzero \(\mathbb F_q\)-linear functional, and note its restriction to any line not annihilated by that functional is a nontrivial additive character. On a chosen direction the sum of the character over nonzero vectors is q−1 if it is trivial there and −1 otherwise. Thus the nonzero operator eigenvalues of V, apart from a zero constant eigenvalue, are
\[
 3/(4q)\text{ of multiplicity }r(q-1),\qquad
 -1/(4q)\text{ of multiplicity }(q+1-r)(q-1).
\]
Here the averaging divisor in the eigenvalue of the adjacency operator is precisely \(q^2\). In particular, writing \(s_\ell=\operatorname{tr}(T_V^\ell)\) in this section,
\[
 s_3=\frac{(q-1)(6q-1)}{64q^3},\qquad
 s_4=\frac{(q-1)(21q+1)}{256q^4},\qquad
 s_5=O(q^{-3}),\qquad s_4/s_3^2\longrightarrow 28/3.
\]

Take the constant \(m=-60s_3/E\) and set \(U_q=V+m\). For large q this is an admissible signed kernel, because \(p\to1/4\) and \(m\to0\). The cut norm is at most the operator norm (test indicators in L²), and the latter is \(\max(|m|,3/(4q))=O(q^{-1})\). For \(\eta=\pm1\), each rooted cycle integral is constant and equals \((1+\eta m)^\ell+\eta^\ell s_\ell\), by the same translations and eigenvector splitting as in §2.

Uniformly in the two signs, take logarithms of the product over this fixed bouquet. Each cycle logarithm is
\[
 \ell\log(1+\eta m)+
 \log\!\left(1+\frac{\eta^\ell s_\ell}{(1+\eta m)^\ell}\right).
\]
Thus the triangle contributes in its second term \(\eta s_3-3m s_3-s_3^2/2+O(q^{-3})\), the four-cycle contributes \(s_4+O(q^{-3})\), and each pentagon contributes \(O(q^{-3})\). The summed first terms contribute \(\eta E m-E m^2/2+O(q^{-3})\). All remainders have constants independent of q and of the chosen directions, by the explicit \(O(q^{-1})\) bound on m, moment formulas, and Taylor's theorem on a fixed neighborhood of 1. It follows that
\[
 \begin{aligned}
 \log t(F_2,1+\eta U_q)
 &=\eta(E m+60s_3)-E m^2/2-180m s_3-30s_3^2+s_4+O(q^{-3})\\
 &=s_4+(5\cdot60^2/(2E)-30)s_3^2+O(q^{-3}).
 \end{aligned}
\]
Since \(s_3\sim3/(32q)\), the coefficient after division by \(s_3^2\) tends to \(28/3+18000/968-30<0\). Both colors therefore lie strictly below the random benchmark for all sufficiently large powers of two, at cut distance tending to zero. No choice of a uniform cut radius can certify this F₂.

## 4. Original questions and scope of priority

- E. Csóka, T. Hubai and L. Lovász, [Locally common graphs](https://doi.org/10.1002/jgt.22881), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC10087361/), §5, asks both existence questions in this paper. They prove graphs containing K4 are weakly locally common but not uniformly locally common, and prove the weak local result for every graph whose even girth is 4. They report there was no known noncommon uniformly local graph. Their bipartite cut-local statement follows from Lovász's local Sidorenko theorem and does not produce a noncommon example.
- R. Hancock, D. Král', M. Krnc and J. Volec, [Towards characterizing locally common graphs](https://arxiv.org/abs/2011.02562), gives the theory for weak local commonness (direction-dependent radius); it is not a uniform cut or supremum-norm radius.
- The elementary odd-cycle competition in §2 is related to the triangle–pentagon construction in §4 of Csóka–Hubai–Lovász. [Common and uncommon graphs with identical local subgraph counts](https://hexagonmath.org/pdf/2612.02539v1) §1 treats bridgeless odd cacti with no even cycle; §2 gives a noncommon criterion with two odd lengths assuming no even cycle shorter than twice the second odd length, an assumption violated by both examples here. That preprint credits Lee for a disjoint-cycle precursor and Behague–Morrison–Noel for equal-length cycle gluing. No claimed advance here concerns the commonness of equal-length odd cacti.
- Targeted searches by exact question and uniform/cut/cactus keywords located no earlier answer to either of these two uniform separation questions. This is a priority check, not a claim of exhaustive literature coverage. No assertion is made about general cactus cut commonness or the third question in §5.
