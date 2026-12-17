# The Hardy endpoint index for every integer dilation and finite multiwavelet

Research companion, 17 December 2026. Extends the dyadic single-generator result in *No Schwartz Riesz wavelet in the Hardy space: a Cuntz endpoint index*. This is an integer-dilation extension only.

**Theorem.** Fix integers \(b\ge2\), \(r\ge1\). Let \(\psi_1,\ldots,\psi_r\in H^2(\mathbb R)\) have Fourier transforms continuous on \((0,\infty)\), each with \(O(t^\varepsilon)\) decay as \(t\downarrow0\) and \(O(t^{-1/2-\varepsilon})\) decay as \(t\to\infty\), for some \(\varepsilon>0\) (take the minimum over the finite list). Then
\[
 \{b^{j/2}\psi_c(b^j\cdot-k):j,k\in\mathbb Z,\ 1\le c\le r\}
\]
is not a Riesz basis of \(H^2(\mathbb R)\). In particular no finite family of Hardy Schwartz generators gives such a basis. We do not assume the number of generators is \(b-1\), that the output symbol is square before normalization, or that there is an affine dual.

## 1. Rectangular synthesis symbol in \(\mathcal O_b\)

Put \(q_0=b-1\). Split the frequency interval \([1,b)\) into the \(q_0\) unit bands \([a,a+1)\), \(a=1,\ldots,q_0\). Fourier series in translations give \(r\) scalar coefficient functions per scale, periodic of period 1. Decompose the Fourier output on \(\xi=b^j t\), \(1\le t<b\), with normalization \(b^{j/2}\). Then Fourier transform in the scale \(j\) with multiplier convention \(z^j\), \(z\in\mathbb T\), just as in the dyadic argument. The symbol is the rectangular \(q_0\times r\) matrix \(B(z)\) over \(\mathcal O_b\), with entries
\[
 B_{ac}(z)=
 \sum_{m\ge0}z^m M_{\widehat\psi_c(b^m t_a)}
                       \sum_{|w|=m}s_w
 +\sum_{k\ge1}z^{-k}M_{\widehat\psi_c(b^{-k}t_a)}
                       s_{0^{k-1}a}^{*},\qquad
 t_a=a+\sum_{j\ge1}\omega_j b^{-j}.
 \tag{1}
\]
Here the Cuntz digits are \(0,\ldots,b-1\); \(a\) in the adjoint prefix is one digit. The diagonal multipliers are continuous functions of the digit sequence. In the Lebesgue representation on \([0,1]\), \(s_i f(x)=\sqrt b\,1_{[i/b,(i+1)/b)}(x)f(bx-i)\). Positive \(m\) in (1) deletes \(m\) base-\(b\) digits of \(t\bmod1\) and provides factor \(b^{m/2}\). For \(m=-k\) the input fractional value \(b^{-k}t_a\) is obtained by prepending \(0^{k-1}a\), and the adjoint provides factor \(b^{-k/2}\). Thus this is exactly the same change of coordinates as in the dyadic case, with separate adjacent output bands and all \(r\) input generators. The two series converge in norm uniformly on \(z\), by the stated decay and \(\|\sum_{|w|=m}s_w\|=b^{m/2}\), \(\|s_{0^{k-1}a}^*\|=1\).

If synthesis were bounded invertible, the faithful Lebesgue representation of \(B(z)\) would have uniform lower bounds for it and its adjoint, hence be invertible as an operator from \(\mathcal H^r\) onto \(\mathcal H^{q_0}\) at every \(z\), by norm continuity. Inverse-closedness applied to the square \(B(z)^*B(z)\) in \(M_r(\mathcal O_b)\), and likewise \(B(z)B(z)^*\), gives a two-sided rectangular inverse in \(M_{r,q_0}(\mathcal O_b)\); it can be written \((B^*B)^{-1}B^*\) and depends continuously on \(z\). In particular
\[
       C(z)=B(z)B(1)^{-1}\in \mathrm{GL}_{q_0}(C(\mathbb T,\mathcal O_b)).
 \tag{2}
\]

## 2. Endpoint cyclic permutation

Compare the prefix representations on the base-\(b\) digit sequences eventually all zero or eventually all \(b-1\). Identify the two representations of each interior \(b\)-adic fractional value, and identify the all-zero and all-\((b-1)\) sequences as an endpoint label \(*\), exactly as for \(b=2\). Each generator agrees on every interior input basis vector in the two representations. Their representation difference is compact, also on rectangular matrix elements.

For each output row \(a\) of (1) and interior output digit value, the row in the two representations agrees: deleting finitely many digits gives identical fractional labels or the two identified endpoints, and the prefixed labels give identical fractions. For the exceptional output rows, the \(+\) representation of row \(a\) has real frequency \(a+1\); the \(-\) representation of row \(a\) has real frequency \(a\). Thus for \(1\le a<b-1\), the exceptional \(+\) row \(a\) equals the exceptional \(-\) row \(a+1\), including all generator columns. At nonnegative \(m\) all these integer output frequencies read the input endpoint; at negative \(m=-k\) the fraction in both rows is \((a+1)b^{-k}\in(0,1)\). At the final exceptional row the \(+\) frequency is \(b\), versus \(1\) at the first \(-\) row. In the \(+\) row the endpoint input is used for \(m\ge-1\), and otherwise the fractional input is \(b^{m+1}\); in the \(-\) row the endpoint is used for \(m\ge0\), and otherwise the input is \(b^m\). Thus shifting the summation index \(m+1\) gives the factor \(z^{-1}\) from the final \(+\) row to the first \(-\) row, with the prescribed frequency weights \( \widehat\psi_c(b^{m}t_a)\). At \(m=-1\) the prefix digit \(b-1\) on the all-\((b-1)\) tail gives exactly the missing endpoint input, as required.

Let \(U_z\) be identity on the nonexceptional output labels and the \((b-1)\)-cycle on the exceptional output labels, where output row \(a<b-1\) takes input row \(a+1\) and output row \(b-1\) takes \(z^{-1}\) times input row 1. Then
\[
  \pi_+(B(z))=U_z\pi_-(B(z)),\qquad
  \pi_+(C(z))=U_z\pi_-(C(z))U_1^{-1}.
  \tag{3}
\]
The determinant of its exceptional finite block is \((-1)^{b-2}z^{-1}\).

## 3. A finite-rank determinant contradicts the torsion \(K\)-group

Put \(A_\pm(z)=\pi_\pm(C(z))\). Equation (3) yields an invertible finite-rank perturbation \(F(z)=A_+(z)A_-(z)^{-1}=U_z[A_-(z)U_1^{-1}A_-(z)^{-1}]\) of the identity, with determinant
\[
    \det F(z)=\det U_z/\det U_1=z^{-1}.
 \tag{4}
\]
Here for \(I+T\) with \(T\) finite rank, determinant just means determinant restricted to a finite-dimensional subspace containing \(\operatorname{im}T\). It is independent of enlargement (the quotient action is trivial), multiplicative by choosing a space containing both ranges, and invariant under arbitrary invertible conjugation.

[Cuntz's \(K\)-group computation](https://annals.math.princeton.edu/1981/113-1/p07) gives \(K_0(\mathcal O_b)=\mathbb Z/(b-1)\) and \(K_1(\mathcal O_b)=0\). As in the dyadic proof, the split evaluation sequence at \(1\in\mathbb T\) and Bott periodicity give \(K_1(C(\mathbb T,\mathcal O_b))=\mathbb Z/(b-1)\). With \(h=b-1\), (2) implies \(C^h\) is stably null-homotopic. But its relative loop is the ordered product
\[
 A_+^h A_-^{-h}=\prod_{j=0}^{h-1} A_-^j F A_-^{-j}.
\]
It is an invertible perturbation of identity of uniformly finite rank and has determinant \(z^{-h}\) by (4). Its winding is nonzero.

For clarity, any stable null-homotopy of \(C^h\) induces a homotopy of its relative loop to identity, with norm-continuous compact parts at all intermediate parameters by compactness of the representation difference. Compress these compact parts uniformly to a sufficiently large fixed finite-dimensional space, retaining invertibility by the uniform inverse bound. The compressed endpoint loop need not equal the original finite-rank endpoint, because its range can vary with \(z\), but it is connected to the original by the invertible straight-line perturbation between the two. Along that short homotopy the perturbations have bounded finite rank and their finite-rank determinants are continuous: Newton identities express the determinant as a polynomial in the traces of a bounded number of powers, and trace is norm-continuous on sets of uniformly bounded finite rank. Thus the compressed endpoint has the same winding \(-h\), whereas the compressed full homotopy connects it to determinant one. This is impossible.

The result is compatible with the already known obstruction for well-localized **orthonormal** Hardy multiwavelets (including noninteger dilations), e.g. Bownik–Speegle's [*Wavelet dimension function for real dilations*, Theorem 4.8](https://pages.uoregon.edu/mbownik/papers/10.pdf#page=16). This manuscript instead allows a general, not necessarily biorthogonal Riesz basis, but claims only integer dilations. A focused search found no equivalent integer Riesz obstruction; no certified priority is asserted.
