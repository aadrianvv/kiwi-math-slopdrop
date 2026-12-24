# Robust projective examples and a counting theorem for matroid Carathéodory

Research manuscript, 17 December 2026. Independent proof audit passed; literature priority remains provisional. A family answering the examples question and a quantitative result under a robust hypothesis; no claim to completely determine general matroid simplicial depth.

[Loho–Sanyal, *Tropical Carathéodory with Matroids*](https://arxiv.org/abs/1912.11262), §4.3 Questions 3–4 (already in the 2019 first version; journal version Theorem 1.2), ask for natural non-partition examples of the classical Matroid Carathéodory theorem and for bounds on matroid simplicial depth.

**Theorem A (robust counting).** Let \(M\) be any rank \(r\ge2\) matroid on \(n\) elements, and \(V:E\to\mathbb R^{r-1}\). Assume that for each cocircuit \(C\) and every unit vector \(u\),
\[
 |\{e\in C:\langle u,V(e)\rangle<0\}|\ge\gamma n               \tag{1}
\]
for a fixed \(\gamma>0\). Then at least \(\lceil\gamma n/r\rceil\) mutually disjoint bases hit \(0\) (their mapped convex hulls contain \(0\)). With \(s=\lceil A r\gamma^{-1}\log(2/\gamma)\rceil\) and an absolute \(A\), the total number of hitting bases is at least
\[
                 \frac{n^{r}}{2(s)_r}\ \ge\ \frac12(n/s)^r,            \tag{2}
\]
where \((s)_r=s(s-1)\cdots(s-r+1)\). For generic \(V\), these are actual \(r-1\)-dimensional simplices containing \(0\) in their interiors. For fixed \(\gamma\), the bound in (2) is a fraction \(e^{-O_\gamma(r)}\) of the universal upper bound \(\binom nr\).

**Theorem B (explicit non-partition family).** For every \(m\ge16\), the binary projective geometry \(PG(2m-1,2)\) admits an explicit sign-vector realization \(V:E\to\mathbb R^{2m-1}\), stable under arbitrary sufficiently small generic perturbations, satisfying (1) with \(\gamma=1/640\). The matroid has no independent cocircuit, so the independent-cocircuit shortcut in Loho–Sanyal §4.3 does not apply. Moreover no direct application of ordinary colorful Carathéodory is possible using \(r=2m\) disjoint origin-centered subsets whose every transversal is a matroid basis, even if the subsets are allowed to discard elements. These provide nontrivial instances of Theorem 1.2 in all the indicated ranks. In particular there are \(\Omega(n/r)\) disjoint hitting bases in this family, optimal in order for the disjoint count, without a claim about the sharp total depth.

## 1. Sampling and restriction

A rank-preserving restriction \(M|S\) has every cocircuit of the form \(C\cap S\) for an original cocircuit \(C\): the closure in \(M\) of a rank \(r-1\) hyperplane of the restriction is an original rank \(r-1\) hyperplane, and intersecting it back with \(S\) gives the restriction hyperplane. A set that meets every original cocircuit spans \(M\). Consequently any restriction \(S\) meeting all ranges in
\[
 \mathcal R=\{\{e\in C:\langle u,V(e)\rangle<0\}: C\ \text{cocircuit},\ \|u\|=1\}
\]
has rank \(r\), and every restriction cocircuit contains a point strictly on either side of every origin hyperplane (apply meeting also to \(-u\)). Its convex image therefore contains \(0\) in its interior. In particular, if \(T\subset S\) and its complement has rank at most \(r-1\), the complement is contained in a restriction hyperplane, so \(T\) contains a restriction cocircuit. This implies precisely the hypothesis of Loho–Sanyal Theorem 1.2 for \(M|S\) in dimension \(r-1\). Extend the independent hitting set furnished by that theorem to a basis of \(M|S\); convex-hull containment is preserved.

Deleting fewer than \(\gamma n\) elements preserves a meeting for every range by (1). Repeat the construction after removing each chosen hitting basis. The number of iterations is at least \(\lceil\gamma n/r\rceil\).

For (2), a shattered subset of the flat range family of a matroid must be independent: if it contains a circuit \(Q\), a flat cannot contain \(Q\setminus\{e\}\) without \(e\). Hence the VC dimension of flats, and of their complements, is at most \(r\). The VC dimension of the affine open-halfspace family on \(\mathbb R^{r-1}\) is at most \(r\), by Radon's theorem; preimages under \(V\) and restricting to homogeneous halfspaces do not enlarge it. Therefore on any list of \(k\ge r\) sample elements, even with repeated entries, the number of traces of \(\mathcal R\) is at most \((ek/r)^{2r}\) by the Sauer bound, multiplying the separate trace counts.

Here are the epsilon-net details for completeness. Sample \(s\) elements independently with replacement as \(X\), and take an independent second list \(Y\) of the same size. If some range is missed by \(X\), choose one such range deterministically. Its measure is at least \(\gamma\), so with conditional probability at least \(1/2\), \(Y\) contains at least \(\gamma s/2\) occurrences in it (binomial Chernoff, with \(A\) large). Equivalently generate \(2s\) independent draws and partition their positions uniformly into two size-\(s\) lists. Given all draws, a particular trace of \(\ell\ge\gamma s/2\) occurrences is missed by \(X\) with probability at most \(2^{-\ell}\), since all those positions must fall in \(Y\). Union-bound over at most \((2es/r)^{2r}\) traces. Thus the original failure probability is at most \(2(2es/r)^{2r}2^{-\gamma s/2}\le1/2\) with the stated absolute choice of \(A\). With probability at least \(1/2\) the sampled labels contain a hitting basis by the restriction argument. A given \(r\)-element basis has probability at most \((s)_r/n^r\) of inclusion: assign a distinct draw index to each of its \(r\) labels and union-bound. This proves (2). Since \(s=O_\gamma(r)\) and \(r!\ge(r/e)^r\), its stated comparison to \(\binom nr\) follows. The generic version can be enforced by asking that every \(r\) distinct mapped elements be affinely independent and no fewer than \(r\) have affine hull containing \(0\).

## 2. A uniformly balanced binary projective example

Let \(r=2m\), \(d=r-1\), and identify the binary vector space with \(F^2\), \(F=\mathbb F_{2^m}\). The ground set is \(F^2\setminus\{0\}\); each cocircuit is \(C_L=\{(x,y):L(x,y)=1\}\) for a nonzero binary linear functional \(L\). Thus \(n=2^{2m}-1\), \(|C_L|=2^{2m-1}\), and no cocircuit is independent.

Take \(d\) distinct nonzero \(\lambda_i\in F\) with no four distinct having sum zero. To construct them, put \(q=\lfloor m/2\rfloor\) and linearly embed over \(\mathbb F_2\) the vector space \(\mathbb F_{2^q}^2\) in \(F\). Use images of \(d\) distinct nonzero-parameter points \((t,t^3)\); there are enough for \(m\ge16\). Two distinct-parameter pairs with the same sum have the same \(a=t+s\ne0\) and the same product \(ts\), by \(t^3+s^3=a^3+tsa\) in characteristic two. They are the same unordered pair, proving the asserted four-sum property.

With \(\operatorname{Tr}:F\to\mathbb F_2\) the absolute trace, set
\[
             V_i(x,y)=(-1)^{\operatorname{Tr}(\lambda_i x y)},
                        \qquad 1\le i\le d .
\]
For \(\lambda\ne0\) the Walsh sum of this quadratic character against any linear character \(L'\), including \(0\), has magnitude \(2^m\) on \(F^2\): write \(L'(x,y)=\operatorname{Tr}(a x+b y)\), and sum first in \(y\); only the \(x\) with \(\lambda x+b=0\) survives. The indicator of \(C_L\) is \((1-(-1)^L)/2\); normalizing by \(|C_L|\) shows that the mean of every such quadratic character on every \(C_L\) has magnitude at most \(\delta=2^{1-m}\).

Fix \(u\in\mathbb R^d\), \(\|u\|=1\), and take \(Y=\langle u,V\rangle\) under the uniform law on \(C_L\). Then \(|\mathbb E Y|\le\delta\sqrt d\). All off-diagonal second moments have magnitude at most \(\delta\), so \( |\mathbb E Y^2-1|\le\delta(d-1)\). In the fourth moment, products whose indices are paired contribute exactly \( \sum u_i^4+6\sum_{i<j}u_i^2u_j^2\le3\). Other products have nonzero summed \(\lambda\) (use the four-sum property), so the total additional absolute error is at most \(\delta(\sum_i|u_i|)^4\le\delta d^2\). For \(m\ge16\) these give \(|\mathbb EY|\le1/32\), \(3/4\le\mathbb EY^2\le5/4\), \(\mathbb EY^4\le4\). Interpolation gives \(\mathbb E|Y|\ge(\mathbb E Y^2)^{3/2}/(\mathbb E Y^4)^{1/2}\), hence \(\mathbb E Y_-\ge1/8\) where \(Y_-=\max(-Y,0)\). Removing the contribution of \(Y_-\le1/16\) leaves at least \(1/16\). Cauchy–Schwarz now gives
\[
               \Pr(Y<-1/16)\ge (1/16)^2/(5/4)=1/320.
\]
Every perturbation of all vectors by at most \(1/32\) in Euclidean norm retains these sites strictly on the negative side. Since \(|C_L|\ge n/2\), condition (1) holds with \(\gamma=1/640\), also for a generic perturbation. All original vectors have length \(\sqrt d\), so none becomes zero.

## 3. No direct colorful partition

This uses a property of all simple binary matroids. Suppose \(r\) nonempty disjoint color classes have the property that every transversal forms a basis. Apply [Bérczi–Schwarcz, *Rainbow and monochromatic circuits and cuts in binary matroids*, Corollary 3](https://arxiv.org/abs/2012.05037) to the rank \(r\) restriction on their union: a rainbow circuit could be extended by one element from every missing class to a dependent full transversal. So there is no rainbow circuit, and the cited result gives a parallel color class, a singleton in a simple matroid.

A short direct check of this consequence uses binary coordinates in one chosen transversal basis. Every vector of class \(i\) has coordinate \(i\) equal to 1 (replace the \(i\)-th choice only). Draw arc \(i\to j\) for \(j\ne i\) if any class-\(i\) vector has a 1 in coordinate \(j\). A shortest directed cycle has no directed chord, so choosing the vector that witnesses each cycle arc, leaving the other initial choices fixed, gives a principal block equal to the identity plus a cyclic permutation. It has the all-ones vector in its kernel over \(\mathbb F_2\), making the full transversal singular. Thus the arc graph is acyclic and has a sink, whose class is a singleton. In the example a singleton cannot be origin-centered. This is only an obstruction to the direct all-transversals reduction, not a claim that no proof can use any earlier colorful result.

## References and limits

Question 3 and the depth Question 4 are explicit in [Loho–Sanyal, arXiv:1912.11262v1, §4.3](https://arxiv.org/pdf/1912.11262v1#page=12) and in [the journal version](https://doi.org/10.1007/s00454-022-00446-0). Their Theorem 1.2 is the existence input; the bent Walsh identity, standard epsilon-net counting method and binary color obstruction are credited as such. Our contribution is the quantitative restriction/counting argument and the explicit, uniformly robust non-partition family combining these ingredients. No general sharp lower/upper bound is claimed under only their unquantified theorem hypothesis. The same results are not resolved by the known upper/lower bounds for *colorful* simplicial depth. [Blagojević–Karasev–Zsigri, arXiv:2607.06172](https://arxiv.org/abs/2607.06172) gives a different conic existence theorem, not used here. Focused searches of the exact questions, robust depth/cocircuit sampling, and finite projective instances did not locate the stated counting result or explicit robust family; final priority remains provisional.
