# Roggenkamp's Grothendieck group: a Cohn-localization description and exact equality criterion

Research draft, 18 December 2026. Targeted internal proof and literature audit completed 22 December 2026; see S1173 review report. No external refereeing.

## 1. The 1973 question and answer

[Kourovka Notebook Problem 4.56](https://arxiv.org/pdf/1401.0300#page=14), by K. W. Roggenkamp in the fourth issue (1973), lets \(R\) be commutative Noetherian and \(\Lambda\) a module-finite \(R\)-algebra. Let \(\mathcal T\) consist of modules \(U\) admitting
\[
 0\longrightarrow P\overset f\longrightarrow\Lambda^n
    \longrightarrow U\longrightarrow0,\qquad
 P_{\mathfrak m}\simeq\Lambda_{\mathfrak m}^n
 \quad(\mathfrak m\in\operatorname{Max}R).
\]
Part (a) asks for \(G(\mathcal T)\) relative to short exact sequences, in particular what equality of two classes means. Let \(\Sigma\) be all the monomorphisms \(f\) above, up to choosing a set of representatives, and let \(B=\Lambda_\Sigma\) be their Cohn universal localization (the initial algebra over \(\Lambda\) in which all \(B\otimes_\Lambda f\) are invertible). Let \(L=\prod_{\mathfrak m\in\operatorname{Max}R}K_0(\Lambda_{\mathfrak m})\). Then:
\[
 \boxed{0\ \longrightarrow\
  \operatorname{coker}\big[K_1(\Lambda)\to K_1(B)\big]
  \ \xrightarrow{\partial}\ G(\mathcal T)\
  \xrightarrow{\chi}\
  \ker\big[K_0(\Lambda)\to K_0(B)\oplus L\big]
  \ \longrightarrow\ 0.}
 \tag{1}
\]
Here \(\chi[U]=[\Lambda^n]-[P]\) in the indicated kernel.

For an exact equality test, first compare these global Euler classes of \(U,V\). If different, their classes are different. If equal, add identity maps on free summands to their two resolutions to identify the two ambient free modules \(F\) and the two projective kernels \(P\); call the resulting maps \(f,g:P\to F\). Then
\[
 [U]=[V]\text{ in }G(\mathcal T)
 \quad\Longleftrightarrow\quad
 [f_Bg_B^{-1}]\in\operatorname{im}\big[K_1(\Lambda)\to K_1(B)\big].
 \tag{2}
\]
This is a description in ordinary ring \(K_0,K_1\) and explicit fraction matrices, not a promise of an algorithm for arbitrary rings.

Part (b) prints \(\ker\phi=\ker\psi\). As **abstract isomorphism** the conclusion holds, by classical Bass cancellation, and its rank threshold cannot be lowered in general. As literal equality, or even as equivalence under an automorphism of the given free module, it is false. The contribution is the exact application of noncommutative localization to (a), not a new Bass or Cohn localization theorem.

## 2. The local-rank defect and the exact category

Throughout use left modules; the right-module version follows by taking the opposite algebra. All finite module kernels here are finitely presented, as \(\Lambda\) is left and right Noetherian. The module \(P\) in a defining presentation is projective: choose a finite free cover and its extension class; localization of \(\operatorname{Ext}^1_\Lambda(P,-)\) commutes with localization at \(R\setminus\mathfrak m\) by a resolution with finite free first terms. The extension class is locally zero, hence zero.

For any finitely presented module \(U\) of projective dimension at most one put \(\chi(U)=[F]-[P]\) for a finite projective resolution, and \(\delta(U)=(\chi(U)_{\mathfrak m})_{\mathfrak m}\in L\). The class is independent of resolution by Schanuel and additive in each short exact sequence of such modules by horseshoe. Precisely
\[
 U\in\mathcal T\quad\Longleftrightarrow\quad
 U\text{ is finitely presented of projective dimension }\le1
 \ \text{and }\delta(U)=0 .
 \tag{3}
\]
For the nontrivial implication choose a finite free cover \(F=\Lambda^n\), so its kernel is projective by Schanuel. The finite algebra \(\Lambda_{\mathfrak m}\) is semilocal: \(\mathfrak m\Lambda_{\mathfrak m}\) kills every simple module by Nakayama, and the quotient by it is a finite-dimensional algebra over the residue field. For finite projectives over a semilocal ring, reduction modulo the Jacobson radical detects isomorphism (lift an isomorphism to a split surjection, then use Nakayama on its kernel). Hence equality of projective \(K_0\) classes detects isomorphism there. Thus \(P_{\mathfrak m}\simeq F_{\mathfrak m}\) as required. In particular every free cover of the specified size has this local kernel condition.

Let \(\mathcal E\) be the full subcategory of all direct summands of objects in \(\mathcal T\). It is closed under finite direct sums and direct summands, and satisfies two of three in short exact sequences whose terms are finitely presented of projective dimension at most one. Here is the padding argument. For \(0\to U\to V\to W\to0\), if \(U,W\in\mathcal E\), add complementary summands \(U',W'\) to the ends and both to \(V\); the padded middle has zero \(\delta\) by (3). If \(V,W\in\mathcal E\), add \(V'\oplus W\) on the left and \(W'\) on the right in a split exact summand. The new middle \(V\oplus V'\oplus W\oplus W'\) and right \(W\oplus W'\) are in \(\mathcal T\), so the padded left is in \(\mathcal T\). If \(U,V\in\mathcal E\), add \(U'\) on the left and \(U\oplus V'\) on the right; again the padded third term has zero defect. These conclusions use no assumption that each direct summand of a zero-defect module has zero defect.

Consequently \(\mathcal E\) is exactly the torsion category of [Neeman 2007, Definition 0.4](https://doi.org/10.1016/j.aim.2007.01.010) for the monomorphisms \(\Sigma\): it contains their cokernels, splits idempotents, and is already closed under the defining two-of-three operation. Conversely that torsion category contains every direct summand of every such cokernel. The convention of projective dimension at most one includes zero. In fact there are no nonzero projectives in this torsion category: if a cokernel in \(\mathcal T\) had a nonzero projective summand, localize where it survives, and split the corresponding surjection from the free module onto that summand. The injection of a free module of the same rank would then land in a proper direct summand of the target, impossible by additivity and finiteness of the uniform dimension of finitely generated Noetherian modules. The same applies to their direct summands.

## 3. Extracting the zero-local-defect subgroup and testing equality

Cofinality of exact categories, or the following elementary argument, gives
\[
 K_0(\mathcal T)\ \simeq\ \ker\big[\delta:K_0(\mathcal E)\to L\big].
 \tag{4}
\]
For \(M,N\in\mathcal E\) of equal defect, choose an object \(C\) of opposite defect (a complement to \(M\) in \(\mathcal T\)) and assign \([M\oplus C]-[N\oplus C]\) in \(K_0(\mathcal T)\). The choice of \(C\) does not matter: if \(C'\) is another, add \(C'\oplus M\) to both terms for \(C\) and \(C\oplus M\) to both terms for \(C'\); those additions are in \(\mathcal T\) and give the same difference. A common added summand has no effect by padding it with its own complement. Replacing the middle \(V\) of an exact sequence by \(U\oplus W\) also has no effect, since \(U',W'\) as in §2 turn it into a relation in \(\mathcal T\). To use this when other summands are present, choose a complement for their sum separately; the preceding independence of padding then applies. Equality in the group completion of the direct-sum monoid with these exact-sequence relations is generated by common added summands and these replacements. The assignment therefore descends to the kernel and is an inverse to inclusion, proving (4).

The exact sequence in [Neeman, Theorems 0.5 and 0.10](https://doi.org/10.1016/j.aim.2007.01.010) gives
\[
 K_1(\Lambda)\to K_1(B)\xrightarrow{\partial}K_0(\mathcal E)
    \xrightarrow{\chi}K_0(\Lambda)\to K_0(B).
\]
The map \(\chi\) is the alternating projective class of the two-term complex for a torsion module. The map to local \(K_0\) is just its composite with the localization map to \(L\). Restricting to (4) gives (1). This use of the low-dimensional localization theorem does not assume injectivity or stable flatness of \(\Lambda\to B\).

For (2), the projective classes of the kernels agree after first matching the ambient free ranks by identities. Equality in \(K_0(\Lambda)\) gives a stable isomorphism of the kernels after adding a projective, and adding a complement increases this to adding the same finite free module to both. Thus the stated stabilization is possible. Neeman computes the boundary in §6, printed pp. 814–815: for two maps between the same objects that become invertible, the boundary of the fraction automorphism is the difference of their cone classes. Here these cones represent the two cokernels. Now use exactness and (4). Any choice in the stable identification yields the same criterion, or directly note that changing the identification composes with an automorphism defined over \(\Lambda\), which changes the fraction class only by the image of \(K_1(\Lambda)\).

The noninjective case can occur even over \(R=k[x]\) for a field \(k\): take \(\Lambda=\begin{pmatrix}k[x]&k\\0&k\end{pmatrix}\) with the top-right bimodule using specialization \(x=0\). Right multiplication by \(a=\operatorname{diag}(x,1)\) is injective on the left regular module, so belongs to \(\Sigma\). Its inversion forces the nonzero top-right corner to vanish, since \(a\) kills that corner on the left. This is why ordinary central-fraction localization is not substituted for Cohn localization in (1).

## 4. The rank threshold and the two readings of part (b)

When \(n>\dim\operatorname{Max}R\), (3) shows that each of the actual kernels is locally free of rank \(n\), and equality in \(G(\mathcal T)\) implies their stable isomorphism by \(\chi\). [Bass 1964, Theorem 9.3 under (8.1)](https://www.numdam.org/item/PMIHES_1964__22__5_0.pdf#page=25) cancels the stable summand, so the kernels are isomorphic. This argument for abstract isomorphism does not require the calculation of part (a). Literal equality already fails for the two coordinate projections \(\mathbb Z^2\to\mathbb Z/2\). Even an ambient automorphism cannot always make the kernels coincide: \(\mathbb Z/4\) and \((\mathbb Z/2)^2\) have equal class by the short exact sequence with two factors \(\mathbb Z/2\), and both are quotients of \(\mathbb Z^2\), but are not isomorphic.

For every even \(d\ge2\) the abstract-isomorphism assertion fails at \(n=d\). Take the commutative real affine sphere ring \(R=\Lambda=\mathbb R[x_0,\ldots,x_d]/(\sum x_i^2-1)\), a domain of maximal-spectrum dimension \(d\), and \(P\) the rank-\(d\) kernel of the coordinate row \(R^{d+1}\to R\). The coordinate column splits it, so \(P\oplus R\simeq R^{d+1}\); \(P\) is not free, because a basis would give a nowhere-zero continuous tangent field on the even sphere. Clear denominators of a fraction-field basis isomorphism to inject \(f:P\to R^d\). With a fixed stable isomorphism \(h:P\oplus R\to R^{d+1}\), write \(s=\det((f\oplus1)h^{-1})\in R\setminus\{0\}\), and take \(g=\operatorname{diag}(s,1,\ldots,1):R^d\to R^d\). Here \(B\) is the fraction field: every nonzero scalar is in \(\Sigma\), and every map of \(\Sigma\) becomes an isomorphism over the fraction field. The stabilized fraction automorphism in (2) has determinant 1, so the cokernel classes agree; the kernels \(P,R^d\) are not isomorphic. The classical nonfree sphere module is an input, not a novelty claim.

The latest printed problem still displays (4.56) without a solution note. Searches for this exact problem number, Roggenkamp's category, and its localization description found no earlier statement identifying the zero-local-defect subgroup or (2). The underlying low-dimensional localization and boundary calculation are Neeman's; the local cancellation threshold is Bass's.
