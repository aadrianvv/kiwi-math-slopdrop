# A triangle-free connected cut-locally common but globally uncommon bouquet

17 December 2026 research draft, narrowed after review. Derived from the original manuscript at campaign-tip source blob `00e6d4aa8ee6db26d74ce66b8b624e0da3340091` (earlier draft blob `a3206e4c852c53d7f027bb370646589b0d958366`); the original two-question headline and the second witness have been removed.

**Theorem.** There is an explicit connected triangle-free simple graph that is cut-locally common but not common: the bouquet of one four-cycle, 588665 pentagons and 4054375 heptagons.

**Scope and prior work.** [Csóka–Hubai–Lovász, *Locally common graphs*, §5](https://doi.org/10.1002/jgt.22881) asked for separation of the uniform and cut versions of local commonness and for separation of cut-local from global commonness. [Jonathan A. Noel, *Two questions of Csóka, Hubai and Lovász on locally common graphs*](https://hexagonmath.org/2612.02538v1), publicly dated 15 December 2026, already answers both questions, including connected examples. His §3 also proves a broader cut-local commonness criterion for cacti, which covers our bouquet. We claim neither of the original separations nor the local positivity criterion as new. The retained contribution is the particular triangle-free connected witness and its explicit four-cell global noncommonness certificate, with a self-contained alternative proof of the required local positivity. No first-example claim is made.

## 1. Normalization and a local inequality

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

For the selected-edge graph of a bouquet, a rooted terminal piece is either an intact cycle attached to the rest only at its hub, or an edge at a leaf with its other endpoint as root. If a separate component is a single bridge or cycle, any vertex can serve as root. The preceding rooted estimates apply to these pieces.

**Cut-local positivity (a special case of Noel’s broader criterion).** Every triangle-free bouquet of cycles containing a four-cycle is cut-locally common. A bouquet means that all cycles share a single common hub, with pairwise disjoint other vertices and no added edges. Put \(\delta=\|U\|_\square\), with \(\varepsilon\le1\). The layer-cake inequality gives \(|\langle Tf,g\rangle|\le4\delta\|f\|_\infty\|g\|_\infty\). If \(\sigma>0\), compact self-adjointness gives a real eigenfunction \(\phi\) for an eigenvalue of modulus \(\sigma\), \(\|\phi\|_2=1\). The integral equation gives \(\sigma\|\phi\|_\infty\le\|\phi\|_1\le1\). Consequently \(\sigma\le(4\delta)^{1/3}\).

Consider a term H on at least four edges in the expansion. If H contains a cycle, every such cycle is a whole original simple cycle in the bouquet and is attached to any remaining incident part only at the hub. If H is a single cycle, it is even and positive. Otherwise select such a terminal cycle and a second terminal piece of the preceding types; if they are in the same component this means another intact cycle or an outward leaf of a remaining pendant path, and if in separate components one can take a block in the other component. The absence of triangles gives \(\ell\ge4\) for the first cycle, so its rooted L² norm in (1) is at most \(\sigma\sqrt C\), while the other piece contributes at most \(\sqrt D\) or \(\sqrt C\). All remaining edges have modulus at most one. Thus \(|t(H,U)|\le\sigma(D+C)\).

If H is a forest with a nonstar tree component, take the two endpoints of a diameter path in that tree. They are leaves and their neighbors are distinct. Integrate the two leaf edges and all off-path branches. The latter give one-variable multipliers bounded in absolute value by one at each path vertex. The shortened path between the two leaf neighbors contains at least one edge; its operator integral has one or more T factors between pointwise multiplications of norm at most one, with d at both ends. Its absolute value is at most \(\sigma D\); the other components have absolute density at most one. If all nontrivial components are stars, a sole even-sized star has nonnegative density \(\int d^k\); an even number of isolated edges has nonnegative density \((\int d)^k\). In the remaining case at least one star has ≥2 edges and bounds its component by D using \(\|d\|_\infty\le1\), while some other nontrivial component has density at most \(4\delta\) in modulus: fix all vertices except the endpoints of one edge and apply the layer-cake inequality to the remaining one-variable factors. The graph is simple, so there is no second factor depending simultaneously on those same two variables. Thus the remaining term is at most \(4\delta D\). All cases give
\[
 M_F(U)-1\ge\big(1-2^{|E(F)|}(\sigma+4\delta)\big)(D+C).
\]
As \(\delta\downarrow0\) the right hand coefficient tends to one uniformly in all admissible U.

## 2. The triangle-free witness and its noncommonness certificate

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

## 3. References and residual scope

- E. Csóka, T. Hubai and L. Lovász, [Locally common graphs](https://doi.org/10.1002/jgt.22881), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC10087361/), §5. Their triangle–pentagon example in §4 concerns weak local commonness rather than the present global noncommonness certificate.
- J. A. Noel, [Two questions of Csóka, Hubai and Lovász on locally common graphs](https://hexagonmath.org/2612.02538v1), publicly dated 15 December 2026. Prior solutions and stronger cut-local positivity are credited above.
- R. Hancock, D. Král', M. Krnc and J. Volec, [Towards characterizing locally common graphs](https://arxiv.org/abs/2011.02562), treats direction-dependent weak local commonness; this is not a uniform cut or supremum-norm radius.
- [Common and uncommon graphs with identical local subgraph counts](https://hexagonmath.org/pdf/2612.02539v1) treats bridgeless odd cacti and gives a noncommon criterion under a shortest-even-cycle condition not met by this bouquet. The present witness contains C4. No advance concerning the commonness of equal-length odd cacti is claimed.

The theorem makes no general classification of weakly locally common, uniformly locally common or cut-locally common graphs.
