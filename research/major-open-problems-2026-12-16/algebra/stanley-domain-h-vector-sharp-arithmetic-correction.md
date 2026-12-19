# Stanley's CM-domain block inequalities: all-characteristic geometry and the sharp arithmetic correction

Research proof, 19 December 2026. Let \(R=\bigoplus_{i\ge0}R_i\) be a finitely generated positively graded Cohen–Macaulay domain over a field \(k\), with \(R_0=k\). Standard means \(R=k[R_1]\); semistandard means \(R\) is finite over \(R^{(1)}=k[R_1]\); virtually standard means semistandard and \(\operatorname{Proj} R\to\operatorname{Proj}R^{(1)}\) is birational. Write
\[
  \operatorname{Hilb}_R(z)=(h_0+h_1z+\cdots+h_sz^s)/(1-z)^d,\qquad
  H_i=\sum_{v=0}^{i}h_v,\quad h_0=1,\quad h_s>0
\]
with \(d=\dim R\) and \(h_v=0\) for \(v>s\).

**Theorem.** For \(m\ge0,\ n\ge1,\ j=m+n<s\), the following hold.

1. For a geometrically integral virtually standard domain of dimension \(d\ge2\), in every characteristic,
\[
  \sum_{i=m+1}^{j} h_i\ge\sum_{i=1}^{n}h_i. \tag{1}
\]
Here geometrically integral may be stated for \(\operatorname{Proj}R\) or, equivalently in this situation, for \(R\) after extending to an algebraic closure.
2. For any **standard** domain of dimension \(d\ge1\) over an arbitrary field, put
\[
 g_j=\gcd(H_j,h_{j+1},\ldots,h_s).
\]
Then
\[
  \sum_{i=m+1}^{j} h_i\ge\sum_{i=1}^{n}h_i-(g_j-1). \tag{2}
\]
A stronger numerical form is
\[
 H_j\ge\min_{q\mid g_j} q\big(\lceil H_m/q\rceil+\lceil H_n/q\rceil-1\big). \tag{3}
\]
In particular (1) holds without geometric integrality if \(g_j=1\), and at all indices if \(h_s=1\). For Gorenstein \(R\) this gives \(h_1\le h_i\) for \(1\le i<s\), and hence unimodality for \(s\le5\), over every field. The latter is a domain statement, not an Artinian Gorenstein assertion.
3. For each integer \(r\ge1\), every prescribed dimension \(d\ge1\), and every \(s\ge3\), there are such standard domains over \(\mathbb Q\) and over every finite ground field for which \(g_j=r\) and (2) is equality simultaneously at every \(m,n\ge1,\ m+n<s\).

## 1. Literal old problem and priority

[Stanley 1991, Proposition 3.4 and the paragraph after it, printed p. 312](https://math.mit.edu/~rstan/pubs/pubfiles/85.pdf#page=6) prints (1) for a standard CM domain over a field of characteristic zero, without a geometric-integrality hypothesis, and asks whether it continues to hold over arbitrary fields. The literal printed field scope fails already over \(\mathbb Q\). The profile \((1,3,2,\ldots,2)\) occurs in dimension one in [Roberts–Roitman 1989, Example 4.6, p. 104](https://www.academia.edu/91833707/On_hilbert_functions_of_reduced_and_of_integral_algebras) (the original printed article is [here](https://doi.org/10.1016/0022-4049(89)90123-0)); adjoining an independent degree-one variable puts that prior example in Stanley's dimension range. Thus the counterexample profile is not new. The issue is that an integral projective scheme over the ground field need not be geometrically integral, and the classical full uniform-position argument does not apply to a union of conjugate components.

For the intended geometric characteristic-zero setting, credit Harris–Eisenbud's Corollary 3.5 in the 1982 Montreal lectures, as Stanley does. [Hofscheier–Katthän–Nill 2018, Theorems 1.9–1.10 and Proposition 4.5](https://arxiv.org/pdf/1711.09512#page=3) give the characteristic-zero virtually standard argument, including the equivalent Hilbert growth bound (their displayed (3)). In particular their numerical spanning-lattice-polytope theorem is already known; an all-characteristic proof of the underlying ring statement is not a new numerical Ehrhart inequality. The closest positive-characteristic precursor found is [Ballico–Yanagawa 1998](https://doi.org/10.1080/00927879808826236), whose [abstract](https://www.researchgate.net/publication/243045610_On_the_h-vector_of_a_Cohen-Macaulay_domain_in_positive_characteristic) studies the Hilbert functions in the strange-curve and trisecant-failure cases; [Yanagawa's research report, pp. 1–9](https://www.math.nagoya-u.ac.jp/~hasimoto/paper/Comm-Alg/18-all.pdf#page=7) and [Ballico–Miyazaki, Theorem 2.3](https://arxiv.org/pdf/math/9809042#page=9) document related characteristic-positive partial and regularity theorems. We did not have the full 1998 Ballico–Yanagawa publisher text, so no categorical nonoverlap claim is made for (1) in the standard subcase. The target here is the whole-section growth bound, not an extension of uniform position itself, which can fail in positive characteristic. The two-point sectional-monodromy ingredient is classical, e.g. [Kadets 2018, Lemmas 2.1–2.2](https://arxiv.org/pdf/1809.07293#page=3). The arithmetic repair below uses the stronger all-characteristic linear Kneser theorem, not uniform position.

## 2. A generic section is a finite extension field

Let \(d\ge2\) for this paragraph. Put \(X=\operatorname{Proj}R\), \(a=d-1\), embed \(Y=\operatorname{Proj}R^{(1)}\) in \(\mathbf P^N\) by \(R_1\), and write \(\phi:X\to Y\) for the finite surjective morphism given by semistandardness. (In the standard case \(\phi\) is the identity.) In the parameter Grassmannian \(G\) of projective planes of codimension \(a\), set \(F=k(G)\), and let \(\Lambda_\eta\) be its generic plane over \(F\). The incidence of \((x,\Lambda)\) with \(\phi(x)\in\Lambda\) is a Grassmannian bundle over \(X\): if \(w=N+1-a\) is the vector dimension of the plane, its fiber is \(\operatorname{Gr}(w-1,k^{N+1}/\ell_{\phi(x)})\), where \(\ell_{\phi(x)}\) is the tautological line. Hence the incidence is integral and has dimension \(\dim G=wa\). It dominates \(G\) by the projective dimension theorem applied to \(Y\) and a complementary plane. Its generic fiber is integral (localize affine domains at the generic point), is proper, and is zero-dimensional by the dimension count. It is consequently \(\operatorname{Spec}L\) for a finite field extension \(L/F\). This transitivity argument does not require \(k\) perfect, or the fiber separable.

Choose \(a\) degree-one forms defining \(\Lambda_\eta\) in \(\mathbf P^N_F\), and let \(B\) be their quotient of \(R_F\). The formation of \(\operatorname{Proj}\) on the section identifies \(\operatorname{Proj}B\) with that generic fiber. Choose \(t\in B_1\) nonvanishing at its single point; such a coordinate exists because the opens defined by degree-one generators cover \(\operatorname{Proj}B\), by semistandardness. The \(a\) forms and \(t\) are a homogeneous system of parameters (their projective zero locus is empty), hence regular by Cohen–Macaulayness. Thus \(B\) is dimension one, \(t\) is regular, \(\operatorname{Hilb}_B(z)=(\sum h_i z^i)/(1-z)\), and \((B[t^{-1}])_0=L\). For an original standard domain of dimension \(d=1\), take \(B=R,F=k\) and any nonzero \(t\in B_1\). It is regular and a parameter, and localization likewise gives a field: the ascending spaces below stabilize and exhaust \((B[t^{-1}])_0\), making it a finite-dimensional algebra without zero divisors over \(k\).

In either case set \(V_i=t^{-i} B_i\subseteq L\), so \(\dim_F V_i=H_i\). These spaces are ascending, \(V_0=F\), and their union is \(L\). The quotient by the final parameter \(t\) has Hilbert series \(\sum h_i z^i\), so all \(h_i\ge0\), \(V_s=L\), and \(V_j\ne L\) for \(j<s\). Products mean \(F\)-linear spans of elementary products. Then \(V_uV_v\subseteq V_{u+v}\), with equality when \(R\), hence \(B\), is standard.

## 3. The stabilizer and two-point geometry

For nonzero \(F\)-subspaces \(A,B'\subset L\), write \(W=AB'\) and \(E=\{e\in L:eW\subseteq W\}\). This is an intermediate field: if \(e\ne0\) is in \(E\), multiplication by \(e\) on the finite-dimensional space \(W\) is invertible, so \(e^{-1}\in E\). The [linear Kneser theorem of Bachoc–Serra–Zémor, Theorem 3](https://arxiv.org/pdf/1510.01354#page=3) applies to every field extension, including inseparable ones. Apply their no-stabilizer alternative over \(E\) to \(EA,EB'\); their product is \(W\) and its stabilizer over \(E\) is trivial. On writing \(q=[E:F]\) this gives
\[
 \dim_F W\ge
 q\big(\dim_E(EA)+\dim_E(EB')-1\big)
 \ge q\big(\lceil\dim_F A/q\rceil+\lceil\dim_F B'/q\rceil-1\big). \tag{4}
\]
In particular \(\dim_F W\ge \dim_F A+\dim_F B'-q\).

For a standard ring, take \(W=V_mV_n=V_j\). The stabilizer \(E\) also stabilizes every \(V_\ell=V_j V_{\ell-j}\) for \(\ell\ge j\). Therefore \(q\) divides \(H_j\) and every \(h_{\ell}=H_\ell-H_{\ell-1}\) for \(\ell>j\). This proves (3) and \(H_j\ge H_m+H_n-g_j\), which is exactly (2).

Now suppose \(X\) is geometrically integral and \(\phi\) birational. The finite birational morphism is an isomorphism over a dense open in \(Y\). The generic plane avoids its closed complement by dimension: incidence through a specified point has codimension \(a\) in \(G\), whereas the complement has dimension at most \(a-1\). It suffices to consider the generic complementary section of the geometrically integral embedded \(Y\). After passing to an algebraic closure only for the following geometric dimension checks, the generic plane avoids the singular locus as well. At a smooth point \(y\in Y\), the planes through \(y\) failing transversality are those whose vector directions in \(k^{N+1}/\ell_y\) do not complement the \(a\)-dimensional tangent directions of \(Y\). This is a proper closed subset of that Grassmannian; thus its incidence projects into a subset of dimension at most \(\dim G-1\). Consequently the generic section is geometrically reduced, i.e. \(L/F\) is separable.

If its degree is one, \(H_s=1\) and no indicated \(m,n\) exist. Otherwise \(w\ge2\). The incidence of a complementary plane containing two ordered distinct points of \(Y\) is a Grassmannian bundle over \(Y\times_k Y\setminus\Delta\), with fiber \(\operatorname{Gr}(w-2,k^{N+1}/\langle \ell_y,\ell_{y'}\rangle)\). The base is integral by geometric integrality, so the incidence is integral. It dominates \(G\) because the generic geometric section contains at least two distinct points. Its generic fiber over \(F\) is therefore integral as well; this finite étale fiber is exactly the off-diagonal part of the fiber square of \(\operatorname{Spec}L/F\). Thus the Galois group of the normal closure of \(L/F\) acts transitively on ordered pairs of distinct embeddings, so it is 2-transitive. Its point stabilizer is maximal (adding any element moving the designated point makes the generated group transitive and hence the whole group). The Galois correspondence implies \(L/F\) has no proper intermediate field. For \(j<s\), the nonzero product \(V_mV_n\subseteq V_j\) is proper in \(L\), so its stabilizer is \(F\). Applying (4) gives \(H_j\ge \dim_F(V_mV_n)\ge H_m+H_n-1\), i.e. (1). Standard generation was not used here.

## 4. Sharpness and the old counterexample

Fix \(r\ge1,\ e=s+1\ge4\). Take a field tower \(k\subset E\subset L=E(u)\) with \([E:k]=r,\ [L:E]=e\). Over \(\mathbb Q\) use \(u=2^{1/(re)}\), \(E=\mathbb Q(u^e)\) (Eisenstein). Over \(k=\mathbb F_q\) take \(E=\mathbb F_{q^r}\), \(L=\mathbb F_{q^{re}}\) and a generator \(u\) of \(L/E\). Put \(V=E+Eu\) and \(B=k[Vt]\subseteq L[t]\). In positive degrees the graded dimensions of \(B\) are
\[
  \dim_k B_i=\dim_k V^i=r\min(i+1,e)\quad(i\ge1).
\]
Indeed \(V^i\) is the \(E\)-span of \(1,u,\ldots,u^i\) for \(i\ge1\). This makes \(B\) finite free over \(k[t]\): choose a basis of \(L\) adapted to the ascending spaces \(k,V,V^2,\ldots,L\), and multiply each basis element by \(t\) to its first occurring exponent. Hence \(B\) is a one-dimensional standard CM domain; adjoining \(d-1\) independent degree-one variables gives any desired dimension and preserves the numerator. The resulting vector is
\[
  h=(1,2r-1,\underbrace{r,\ldots,r}_{e-2}).
\]
For \(m,n\ge1,\ j=m+n<s\), the left side in (2) is \(nr\), while the undiminished right side in (1) is \(nr+(r-1)\) and \(g_j=r\). Taking \(r=2,\ e=4,\ d=2\) gives the concrete \(\mathbb Q\)-counterexample \((1,3,2,2)\) to the literal 1991 formulation, consistent with the earlier Roberts–Roitman construction and distinct from any failure in the geometrically integral case.
