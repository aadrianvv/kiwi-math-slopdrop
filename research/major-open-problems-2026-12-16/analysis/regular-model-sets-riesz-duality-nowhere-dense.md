# Averaged Euclidean model-set duality and the nowhere-dense Riesz obstruction

**Theorem.** A regular Euclidean model set, in any physical and internal dimensions, cannot be a Riesz sequence of exponentials on a bounded positive-measure set \(A\) contained modulo null sets in a closed nowhere-dense set. This rules out not only orthogonal spectra but also incomplete Riesz sequences for those domains. It does not say that such a domain cannot support a Riesz basis with some other frequency set.

The proof gives exact averaged sampling–interpolation duality. It is the Euclidean extension of the rotation duality in the Bownik–Londner Open Problem 1 companion. [Richard–Schumacher, Theorem 7.1 and Remarks 7.2–7.3](https://arxiv.org/pdf/1809.10750#page=18) give stable sampling–interpolation duality for model sets, with neighborhood/test-space and topological window hypotheses. The formulation below instead assumes uniform bounds on almost every shifted primal cut and concludes the reciprocal bounds on almost every shifted dual cut; the domain windows are only Borel. A single primal cut gives the uniform a.e. premise when its window is regular. Nowhere-dense \(A\) is not Riemann measurable when it has positive measure, and the continuous Fourier-support test space used in the cited theorem is then zero.

## 1. Exact identity with arbitrary measurable windows

Let \(M\subset\mathbb R^d\times\mathbb R^m\) be a full lattice with density \(D=1/\operatorname{covol}(M)\), and let \(A,W\) be bounded Borel sets of positive measure in \(\mathbb R^d,\mathbb R^m\), respectively. We count the projected frequencies with their lattice-point indices; if repeats occur, the synthesis has those repeated columns. For a shift \(z\) of \(M\), cut \(M+z\) by \(y\in W\) and project to \(x\). For a shift of \(M^*\), cut it by \(u\in A\) and project to \(v\). Denote the primal and dual families of indexed exponentials by the corresponding projected coordinates.

**Claim.** For any \(a,b>0\), the primal cuts have Riesz sequence bounds \(a,b\) on \(A\) for Haar-a.e. shift of \(M\) if and only if the dual cuts have frame bounds \(a/D,b/D\) on \(W\) for Haar-a.e. shift of \(M^*\). In this claim a frame sum counts repetitions, while a Riesz sequence cannot have repeats.

Let \(T_M=\mathbb R^{d+m}/M\) with Haar probability measure. The direct integral of the primal coefficient spaces is realized as \(L^2(\mathbb R^d\times W,D\,dx\,dy)\): unfolding a lattice fundamental domain shows that its norm squared equals the integral over \(z\in T_M\) of \(\sum_{(x,y)\in M+z,\,y\in W}|f(x,y)|^2\). The direct-integrated synthesis into \(L^2(A\times T_M)\) is
\[
  (Sf)(a_0,z)=\sum_{(x,y)\in M+z,\,y\in W} f(x,y)e^{2\pi i a_0\cdot x}.
\]
Initially take \(f\) with bounded first-coordinate support; the sum then has finitely many terms. For all shifts there is a uniform upper synthesis bound, even with repeated frequencies: the number of indexed frequencies in each unit cube is uniformly bounded because every corresponding full lattice point lies in a fixed-size product box with second coordinate in bounded \(W\). A nonnegative \(C_c^\infty\) function majorizing \(1_A\), its rapidly decaying Fourier transform, and an absolute row-sum bound for the Gram matrix give the claimed upper bound. This extends \(S\) to the direct integral; the same reasoning gives a uniform Bessel bound for all dual cuts through bounded \(A\).

The Fourier series of \(Sf\) in the \(z\) variable has coefficient indexed by \((u,v)\in M^*\):
\[
  D\int_{\mathbb R^d\times W} f(x,y)
      e^{2\pi i(a_0-u)\cdot x}e^{-2\pi i v\cdot y}\,dx\,dy.
\]
Let \(F_t(y)=(\mathcal F_x f)(t,y)\), where the transform in \(x\) uses the negative Fourier sign. Torus Parseval and the change of variables \(t=u-a_0\) in each term give the identities
\[
 \|Sf\|^2=D^2\!\int_{\mathbb R^d}
       \sum_{\substack{(u,v)\in M^*\\u-t\in A}}
       \left|\int_W F_t(y)e^{-2\pi i v\cdot y}\,dy\right|^2 dt,
 \qquad
 \|f\|^2=D\!\int_{\mathbb R^d}\|F_t\|_{L^2(W)}^2\,dt .
\]
They extend by Plancherel, the bounds above and density. Any \(L^2(\mathbb R^d;L^2(W))\) function \(F\) occurs. Thus a uniform synthesis norm inequality in the primal direct integral is equivalent to the corresponding dual frame norm inequality for a.e. \(t\), with the indicated factor. The fiberwise implications in both directions follow by testing a countable dense family of vectors on arbitrary measurable sets of shifts. For primal coefficient vectors one can use the fixed indexing by \(M\) over a fundamental torus domain, projecting finitely supported rational vectors onto the accepted indices. Finally a shift of \(M^*\) by \((-t,s)\) just translates all accepted projected frequencies by \(s\) relative to the displayed cut, which does not change frame bounds. Passing from Lebesgue-a.e. \((t,s)\) to its normalized torus fundamental domain proves the claim exactly.

## 2. One regular cut suffices; nowhere-dense windows make large reciprocal holes

Now assume the usual cut-and-project hypotheses that the first coordinate is injective on \(M\) and the second coordinate is dense. Assume \(|\partial W|=0\). Suppose the primal cut at \(z=0\) is a Riesz sequence on \(A\). All its physical translates have the same bounds. These shifts are dense in \(T_M\): given \((x,y)\), choose \((x_j,y_j)\in M\) with \(y_j\to-y\); the physical shifts \((x+x_j,0)\) represent torus classes tending to \((x,y)\). For almost every shifted lattice no point has internal coordinate on \(\partial W\), by Fubini over a fundamental domain and countability of \(M\). Any finitely many accepted lattice vectors at such a shift can be approximated simultaneously by accepted vectors of the approaching physical translates, because their internal coordinates lie in \(\operatorname{int}W\). Their frequency vectors converge, and boundedness of \(A\) gives convergence of the synthesis norm. Thus the same lower and upper Riesz bounds hold for almost every shifted primal cut. This step does not claim that one exceptional shift of an arbitrary Borel window is enough.

Suppose \(A\) is contained modulo null sets in a closed nowhere-dense \(E\); take a representative inside a bounded such \(E\). Choose any bounded nonempty open observation ball \(O\) of shifts \(t\) in \(\mathbb R^d\), and any \(R>0\). There are only finitely many lattice vectors with \(u\in\overline O+E\) and \(|v|\le R\), by lattice discreteness in a compact box. Outside the union of their sets \(u-E\), a nonempty open subset of \(O\), the reciprocal cut \(\{v:(u,v)\in M^*,\,u-t\in A\}\) has no frequency in \(B_R\), counting all lattice indices. This open subset has positive measure, so it contains a shift with the uniform lower frame bound established in §1.

Because \(|W|>0\) and \(|\partial W|=0\), take a fixed nonzero \(g\in C_c^\infty(\operatorname{int}W)\). Every reciprocal cut has a uniform local indexed counting bound (product boxes, as in §1), and \(\widehat g\) is rapidly decreasing. Therefore
\[
   \sup_t\ \sum_{\substack{(u,v)\in M^*\\u-t\in A,\ |v|>R}}
        |\widehat g(v)|^2\longrightarrow0 .
\]
For the selected good shifts with a hole, the frame sum on \(g\) is no larger than this tail. This contradicts the uniform positive lower frame bound as \(R\to\infty\), proving the theorem.