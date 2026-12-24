> Supporting proof: all-characteristic quadratic EGH and Betti implications are used here, not claimed as a separately novel theorem. OpenAI characteristic-zero result and Byoungchan Chi December 5, 2026 broader all-characteristic announcement are credited; full primary files of the latter were unavailable.

# Quadratic Eisenbud–Green–Harris and lex-plus-powers in arbitrary characteristic

**Theorem.** Let \(S=k[x_1,\dots,x_n]\) over any field, and let \(I\) be a homogeneous ideal containing a regular sequence of \(c\) quadrics, \(1\le c\le n\). Put \(P=(x_1^2,\dots,x_c^2)\). The lex-plus-powers ideal \(J\) obtained in each degree by adjoining to \(P\) the lexicographically greatest monomials outside \(P\) in number \(\dim_k I_d-\dim_k P_d\) in degree \(d\) exists and satisfies
\[
 H_{S/J}(d)=H_{S/I}(d),\qquad
 \beta^S_{i,j}(S/I)\le\beta^S_{i,j}(S/J)
\]
for all degrees and homological indices. In fact the latter table gives the former by consecutive cancellations. Here \(H\) denotes the Hilbert function and \(\beta_{i,j}=\dim_k\operatorname{Tor}_i^S(-,k)_j\). There is no restriction on the other generators of \(I\).

This includes characteristic two. The proof uses the division-coefficient method of OpenAI's [commuting-form manuscript](https://github.com/openai/math/tree/main/preprints/Commuting-Division-Coefficient-Forms-and-the-Artinian-Eisenbud-Green-Harris-Conjecture-September-23-2026) and [Betti companion](https://github.com/openai/math/tree/main/preprints/The-Artinian-Lex-Plus-Powers-Betti-Theorem-September-23-2026). Those works state theorems for arbitrary degrees over characteristic-zero fields. Here the ingredient replacing their construction is an elementary characteristic-free division algebra from the **Koszul dual of the given quadratic complete intersection**, with independent coefficient blocks that commute across rows. We include the transfer argument to specify the sidedness and the characteristic issues. The last, monomial step is [Mermin–Murai, Theorems 8.1 and 9.2](https://arxiv.org/pdf/0801.0391). An extension to certain mixed powers is given in §5. This is not a claim for arbitrary degrees in small characteristic.

## 1. A generic Clifford block, including characteristic two

Suppose \(q_1,\dots,q_c\) are a full regular sequence of quadrics in \(k[X_1,\dots,X_c]\). Write \(C=k[T_1,\dots,T_c]\) with \(\deg T_j=2\). Form a graded \(C\)-algebra \(D_0\) on degree-one elements \(e_1,\dots,e_c\), the \(T_j\) central, defined by the coefficients in commuting indeterminates \(X_i\) of
\[
                \left(\sum_i e_i X_i\right)^2=\sum_j T_j q_j(X).
 \tag{1}
\]
In other words, \(e_i^2\) is the corresponding diagonal coefficient, and \(e_ie_\ell+e_\ell e_i\) is the coefficient of \(X_iX_\ell\) for \(i<\ell\). There is **no** division by two.

This algebra is free over \(C\) on the ordered squarefree products of the \(e_i\). Spanning follows by interchanging inverted pairs and removing squares, with the correction terms having fewer letters. For independence let \(E\) be free over \(C\) on \(v_i\). Choose covectors \(b_i\) with \(b_i(v_i)\) equal to the prescribed square and \(b_i(v_\ell)+b_\ell(v_i)\) the prescribed mixed coefficient (take one off-diagonal entry zero). The operators \(v_i\wedge-+\iota_{b_i}\) on \(\bigwedge E\) satisfy (1). Applied to 1, each ordered squarefree product has highest exterior degree its corresponding exterior word, proving independence. Thus
\[
                   \operatorname{Hilb}_{D_0}(z)
                =\frac{(1+z)^c}{(1-z^2)^c}=\frac1{(1-z)^c}.
\]

We give the homological detail needed below. Let \(B=k[X]/(q_1,\dots,q_c)\) and regard it as \(T(V)/(R)\), for \(V=\operatorname{span}\{X_i\}\), with \(R\subset V^{\otimes2}\) spanned by the commutators and tensor lifts of the quadrics. Then
\[
                        D_0\ \cong\ B^!=T(V^*)/(R^\perp).
 \tag{2}
\]
Indeed the \(q_j\) are independent, so coefficient comparison in (1) expresses all \(T_j\) by products of the \(e_i\). A relation in \(R^\perp\) has symmetric tensor coefficients since it kills the commutators; grouping its off-diagonal terms in pairs and using (1) gives zero since it kills each lifted \(q_j\). Hence there is a surjection \(B^!\to D_0\).

For completeness, \(B\) is Koszul in every characteristic. In the Koszul complex on the \(X_i\) over \(B\), with exterior generators \(u_i\), write \(q_j=\sum_i X_i a_{ij}\) with \(a_{ij}\) linear. Its homology is exterior on the classes of \(\zeta_j=\sum_i a_{ij}u_i\). This follows by tensoring the Koszul resolutions over \(k[X]\) for the variables and the regular sequence \(q_j\) and augmenting on either side: the difference of the generator for \(q_j\) and \(\zeta_j\) in the double complex is a cycle identifying the two classes up to sign. Adjoin divided-power variables \(w_j\) of homological and internal degree 2 with differential \(d w_j^{(m)}=\zeta_j w_j^{(m-1)}\) for \(m\ge1\). This is a linear free resolution of \(k\) over \(B\). Indeed, filtration by total divided-power index first gives the just-computed exterior homology, then the tensor product of the one-generator complexes pairing \(w_j^{(m)}\) with \(\zeta_j w_j^{(m-1)}\); only the unit survives. The filtration is finite in each internal degree.

Recall the elementary quadratic-duality consequences. In a linear minimal resolution of \(k\) over a quadratic algebra \(B\), the generator space in position \(i\) is \((B_i^!)^*\): for \(i\ge2\) this is the intersection of \(V^{\otimes u}\otimes R\otimes V^{\otimes v}\) over \(u+v=i-2\). Indeed the degree-\(i\) kernel at the preceding position is obtained by imposing the first adjacent relation in \(V\otimes(B_{i-1}^!)^*\); the other adjacent relations already hold there. The differential uses multiplication of the first letter. Thus the Euler series gives \(\operatorname{Hilb}_{B^!}(z)=1/\operatorname{Hilb}_{B}(-z)=(1-z)^{-c}\), proving (2). Dualizing the exact finite complex in each positive internal degree gives the right Koszul resolution of \(k\) over \(B^!\), with terms \(B_i^*\otimes B^!\) generated in degree \(i\) (the same adjacent-relation description with the factors interchanged). In particular that resolution has length \(c\), since \(\operatorname{Hilb}_{B}(z)=(1+z)^c\).

## 2. Simultaneous commuting rows

Take the ordinary tensor product over \(k\) of \(c\) copies of \(D_0\), denoted \(D\); letters in different copies **commute**, without a graded sign. Write \(e_{ij}\) for the \(j\)-th letter of copy \(i\) and \(T_{ij}\) for its central parameters. Then \(D\) is finite free of rank \(m=2^{c^2}\) over the central polynomial ring \(C'=k[T_{ij}]\). The tensor product over \(k\) of the right resolutions just proved resolves the augmentation module \(k\) over \(D\) in length \(c^2\), by exactness over a field.

We claim that \(D\) is a domain. It is connected graded and noetherian (finite over \(C'\)). Every finitely generated graded left module has a minimal graded-free resolution: successively lift homogeneous bases modulo the positive ideal and resolve the finitely generated kernels. It terminates by step \(c^2\), since after tensoring with the right augmentation module the differentials are zero, while \(\operatorname{Tor}^D_i(k,-)\) vanishes for \(i>c^2\). Consequently the rank over \(C'\) of every graded left ideal is a multiple of \(m\), by taking the alternating sum in a finite free resolution. A nonzero graded left ideal has positive rank by torsion-freeness and rank at most \(m\); it therefore has full rank. Right multiplication by any nonzero homogeneous element has full-rank image and hence zero kernel, again by torsion-freeness. Highest homogeneous parts now rule out all zero divisors.

Put \(K=\operatorname{Frac} C'\). The localization \(\Delta=D\otimes_{C'}K\) is a division algebra, being a finite-dimensional domain over a field. We need \(K\) to be contained in its center, not necessarily equal to it. In \(\Delta[X]\), with the variables central, the \(c\) linear forms
\[
 t_i=\sum_{j=1}^c e_{ij}X_j
 \quad\text{commute and satisfy}\quad
 t_i^2=\sum_{j=1}^c T_{ij}q_j(X).
 \tag{3}
\]
The matrix \((T_{ij})\) is invertible over \(K\).

## 3. Partial sequences and the full ordered basis

Return to the theorem. We can make an infinite field extension before the argument: homogeneous dimensions, all graded Betti numbers, and regularity are preserved by extension, and the prescribed monomial ideal is determined by the dimensions and degrees. Apply a linear coordinate change and write the variables as \(X_1,\dots,X_c,Z_1,\dots,Z_{n-c}\) so that, writing the given quadrics as \(f_j(X,Z)\), the quadrics \(q_j(X)=f_j(X,0)\) form a full regular sequence. Indeed, take the \(Z\)'s to be linear parameters for the complete intersection, chosen successively by prime avoidance. Together with the \(f_j\) they form a full homogeneous parameter sequence, regular also in the reordered list with \(Z\) first.

Use (3) and append \(t_{c+j}=Z_j\). Write \(W=\Delta[X,Z]\), \(A=K[y_1,\dots,y_n]\) acting on the right of \(W\) by \(w y_i=w t_i\). Then
\[
                         W=\bigoplus_\alpha \Delta\, t^\alpha .
 \tag{4}
\]
For a verification, \(y_1^2,\dots,y_c^2,y_{c+1},\dots,y_n\) act by central elements forming a regular sequence on \(W\) with finite-dimensional quotient: they are invertible combinations of the \(q_j(X)\), followed by the \(Z\)'s. Degree induction gives finite generation of \(W\) over \(A\). Thus \(W\) has depth \(n\) at the homogeneous maximal ideal of \(A\) and the \(y_i\) themselves are regular (equivalently, by Auslander–Buchsbaum a minimal graded-free resolution has length zero). Since its Hilbert series over \(K\) is \(m/(1-z)^n\), \(W\) is right \(A\)-free on a basis in degree zero. Any \(K\)-basis of \(W_0=\Delta\) works, giving (4).

## 4. Initial positions and resolutions

Let \(Q=W/IW\), identifying \(S\) with its central image in \(W\). We recall the filtered transfer of the OpenAI Betti companion in the present setting. As a left \(S\)-module \(W\) is free and the action commutes with the right \(A\)-action. Tensor a minimal graded \(S\)-free resolution of \(S/I\) with \(W\). By (4) this is a right \(A\)-free resolution, still minimal since every nonzero differential entry of positive degree acts between degree-zero bases by a matrix of forms of that same positive degree. Consequently
\[
 \operatorname{Hilb}_{Q}(z)=m\operatorname{Hilb}_{S/I}(z),
 \qquad
 \beta^A_{i,j}(Q)=m\beta^S_{i,j}(S/I).
 \tag{5}
\]

In each degree take the least nonzero position for the lexicographic order on \((\alpha_n,\dots,\alpha_1)\) in (4). The leading coefficient subspace of \(IW\) at each position is a left ideal of \(\Delta\), so is zero or all of \(\Delta\). The nonzero positions are upward closed by right multiplication by the \(t_i\). Let \(M\) be the monomial ideal with those positions, identifying the ordered variables with \(x_1,\dots,x_n\). For \(1\le i\le c\),
\[
 \sum_j T_{ij} f_j(X,Z)=t_i^2+\text{terms in the ideal generated by the \(Z\)'s}.
\]
Each latter term, expanded in (4), has a positive exponent among the last \(n-c\) letters, hence is strictly later. Thus \(M\) contains the prescribed squares.

The associated graded quotient by positions is \(m\) copies of \(A/M_K\) where \(M_K\) has the same monomials as \(M\). This already proves equality of Hilbert functions by (5). In internal degree \(j\) filter the Koszul complex on \(y_1,\dots,y_n\) with coefficients \(Q\), putting a coefficient of position \(\alpha\) in exterior slot \(\sigma\) at total position \(\alpha+\mathbf 1_\sigma\). Use the descending spans of all positions from a given position onward. Addition compatibility and the shift on deleting an exterior index show that the associated graded complex is exactly the corresponding Koszul complex on \(m\) copies of \(A/M_K\). A filtered differential has rank at least that of its associated graded map. In this calculation each rank is a multiple of \(m\) because all the differentials and graded maps are left \(\Delta\)-linear. Thus by (5) the Betti table of \(S/I\) is obtained from that of \(S/M\) by consecutive cancellations: the rank difference divided by \(m\) at each differential subtracts that many units in the two adjacent homological positions at that internal degree. We use here that extension from \(k\) to \(K\) does not change the Betti numbers of \(S/M\).

Finally apply [Mermin–Murai, §§8–9](https://arxiv.org/pdf/0801.0391) to the monomial ideal \(M\supseteq P\), over the original characteristic. Their comparison for a monomial regular sequence supplies the lex-plus-powers ideal \(J\) and the consecutive cancellations from \(J\) to \(M\). The ideal and quotient conventions agree by shifting the positive part of the resolution by one for proper ideals; the unit ideal is trivial. Composing the cancellations proves the theorem.


## 5. Frobenius powers and additional linear powers

In characteristic \(p>0\), suppose the prescribed regular sequence consists of powers \(f_i^{p^{e_i}}\) of quadrics, \(1\le i\le c,\ e_i\ge0\), together with arbitrary powers \(\ell_j^{d_j}\) of linear forms, \(d_j\ge2\). The theorem still holds, prescribing degrees \(2p^{e_i}\) and \(d_j\) sorted in nondecreasing order. In characteristic zero the same argument works with every exponent on a quadric equal to 1. The proof places no restriction on the other generators of \(I\).

Indeed the roots \(f_i,\ell_j\) generate an ideal of the same radical, hence of the prescribed height. They form a regular sequence in any order: add homogeneous parameters to obtain a full system of parameters in the polynomial ring. In particular the \(\ell_j\) are independent. If there are no quadrics, the monomial regular-sequence comparison applies directly after a linear coordinate change in the sense of Mermin–Murai (the *containing ideal* need not be monomial; alternatively take its ordinary initial ideal first). Otherwise choose \(Z\) in §3 to begin with the \(\ell_j\) and complete them to linear parameters modulo the \(f_i\). Sort the quadratic indices by nondecreasing \(e_i\) before construction.

Every trailing principal minor of \((T_{ij})\) is nonzero. Eliminate columns \(j>i\) of each row \(i\) by subtracting combinations of the later rows in (3). Explicitly, in \(K\)-coefficients,
\[
 t_i^2+\sum_{i<h\le c} a_{ih}t_h^2
       =\sum_{j\le i} b_{ij} q_j(X),\qquad b_{ii}\ne0.
\]
Let \(r_i=p^{e_i}\) (or \(r_i=1\) in characteristic zero). Raise this equality to \(r_i\) in the commuting subalgebra and recall that \(q_j(X)=f_j(X,Z)\) modulo the \(Z\)'s. Then
\[
  \sum_{j\le i} b_{ij}^{r_i} f_j(X,Z)^{r_i}
         = t_i^{2r_i}+\sum_{i<h\le c} a_{ih}^{r_i} t_h^{2r_i}
             \pmod{(Z)}.
\]
The left side belongs to \(IW\), since \(r_j\le r_i\) when \(j\le i\). Its earliest position is \(t_i^{2r_i}\), as all correction terms have some later letter. The desired linear powers are already powers of last letters \(t_{c+j}=Z_j\). Hence \(M\) contains all these powers. Relabel its variables by nondecreasing prescribed degree before applying the final monomial comparison; this does not change Hilbert functions or graded Betti numbers. No extension containing roots of the scalar parameters is needed.


## 6. Scope and prior claims

The classical regularity/domain phenomenon for a graded Clifford algebra of a base-point-free system of quadrics in characteristic different from two precedes this argument (Aubry–Lemaire and Le Bruyn; see [Vancliff, §2A, Theorem 2.3](https://library.slmath.org/books/Book67/files/150122-Vancliff.pdf#page=10)). The direct verification above keeps diagonal coefficients in characteristic two and applies to the ordinary tensor product required by simultaneous commuting rows. OpenAI's commuting-form manuscript already uses commuting rows of square roots of auxiliary generic quadrics in §3. Here one instead uses the graded Clifford algebra of the restricted regular sequence itself. The ordered-position and filtered Koszul transfer in §4 is adapted from those manuscripts. The lex prefix length in the theorem in degree \(d\) is \(\dim_k I_d-\dim_k P_d\).

There is a **broader prior claim**. The abstract of Byoungchan Chi, [*Homological Transfer and the Eisenbud–Green–Harris Conjecture in Arbitrary Characteristic*](https://doi.org/10.5281/zenodo.24874825), version 0.7, 5 December 2026 ([DataCite metadata](https://api.datacite.org/dois/10.5281/zenodo.24874825)), announces EGH for arbitrary degrees over arbitrary fields and reduction of the absolute and relative Betti comparisons with cancellations to monomial flags, using a construction involving Brauer indices and compactified Jacobians. If valid, its absolute comparison together with Mermin–Murai would already cover the conclusions here. The separate [Hexagon manuscript 2612.02807v1](https://hexagonmath.org/pdf/2612.02807v1#page=2), Conjecture 1.1, explicitly restricts to \(p>\max d_i\). Neither announced extension is used or validated here. The point of this argument is a short elementary alternative for quadrics and their Frobenius powers, including characteristic two, not a priority claim for the theorem statements.
