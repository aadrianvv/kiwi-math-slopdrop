# No Schwartz Riesz wavelet in the Hardy space: a Cuntz endpoint index

Research manuscript candidate, 17 December 2026. Exact negative answer to Seip's question, stated as Bownik–Rzeszotnik Problem 2.2. No assumption of an affine dual system or multiresolution analysis.

**Theorem.** Let \(H^2(\mathbb R)=\{f\in L^2(\mathbb R):\widehat f=0\ \text{a.e. on }(-\infty,0)\}\). There is no complex Schwartz \(\psi\in H^2(\mathbb R)\) for which \(\{2^{j/2}\psi(2^j\cdot-k):j,k\in\mathbb Z\}\) is a Riesz basis of \(H^2(\mathbb R)\). In fact nonexistence holds when \(\widehat\psi\) is continuous on positive frequencies and, for some \(\varepsilon>0\),
\[
 |\widehat\psi(t)|=O(t^\varepsilon)\quad(t\downarrow0),\qquad
 |\widehat\psi(t)|=O(t^{-1/2-\varepsilon})\quad(t\to\infty).
 \tag{1}
\]
These bounds hold for a Hardy-space Schwartz function: its Fourier transform is smooth and identically zero on the negative open half-line, hence is flat at zero, and it decreases rapidly at \(+\infty\).

## 1. Positive-frequency dyadic bands

Use the Fourier convention with factor \(e^{-2\pi i x\xi}\). Synthesis for a Riesz basis would give a bounded invertible \(S:\ell^2(\mathbb Z^2)\to H^2(\mathbb R)\). Fourier series in \(k\) identify its input at scale \(j\) with the one-periodic function \(a_j(t)=\sum_k c_{j,k}e^{-2\pi i kt}\) in \(L^2([1,2])\). Dyadic band decomposition identifies its Fourier output, unitarily, with \(Y_j(t)=2^{j/2}\widehat{Sc}(2^j t)\) on \(1\le t<2\). For finite coefficient families the synthesis formula is
\[
 Y_j(t)=\sum_{m\in\mathbb Z} 2^{m/2}\widehat\psi(2^m t)\,a_{j-m}(2^m t),
 \tag{2}
\]
using periodic evaluation on the right. Fourier transform in the scale index \(j\), with convention \(\sum_j a_j z^j\), converts this to an operator-valued multiplier on \(L^2(\mathbb T;L^2([1,2]))\). We now identify its symbol as a loop of elements in the Cuntz algebra.

## 2. The Cuntz symbol

Let \(\mathcal O_2\) be the unital \(C^*\)-algebra on two isometries \(s_0,s_1\) with orthogonal ranges and \(s_0s_0^*+s_1s_1^*=1\). For a finite word \(w\) put \(s_w=s_{w_1}\cdots s_{w_{|w|}}\). The projections \(s_ws_w^*\) identify the cylinder functions on \(X=\{0,1\}^{\mathbb N}\) with the usual diagonal subalgebra \(C(X)\): finite-level projections give the indicator of each cylinder, are mutually orthogonal and nonzero at each level, and their sums under refinement agree. Write \(M_h\in\mathcal O_2\) for \(h\in C(X)\) under this identification. Let \(b(\omega)=\sum_{j\ge1}\omega_j 2^{-j}\) and \(t(\omega)=1+b(\omega)\in[1,2]\).

There is a faithful Lebesgue representation on \(L^2([0,1])\) given by
\[
 (s_i f)(x)=\sqrt2\,\mathbf1_{[i/2,(i+1)/2)}(x)f(2x-i),\qquad
 (s_i^* f)(x)=2^{-1/2} f((x+i)/2).
\]
It satisfies the defining relations, and faithfulness follows from simplicity of \(\mathcal O_2\). It represents \(M_h\) as multiplication by \(h\) evaluated on the almost-everywhere unique binary digits of \(x\). Identify this \(L^2\)-space with \(L^2([1,2])\) by \(t=1+x\).

For \(z\in\mathbb T\), the multiplier in (2) is the Lebesgue representation of
\[
 B(z)=\sum_{m\ge0} z^m M_{\widehat\psi(2^m t)}
                 \sum_{|w|=m}s_w
       +\sum_{k\ge1}z^{-k} M_{\widehat\psi(2^{-k}t)}s_{0^{k-1}1}^{*}.
 \tag{3}
\]
For \(m\ge0\), the sum of length-\(m\) isometries gives \(2^{m/2}\) times the binary left shift by \(m\) places on inputs, corresponding to the fractional part of \(2^m t\). For \(m=-k<0\), the adjoint of the prefix \(0^{k-1}1\) gives \(2^{-k/2}\) times the input at binary fraction \(2^{-k}t\). These are the two terms of (2), with no additional Jacobian factors in (3). The norm of the isometry sum is \(2^{m/2}\) by orthogonality; the norm of each adjoint is one. Assumption (1) makes both series absolutely convergent in \(C(\mathbb T,\mathcal O_2)\). All coefficients are continuous on \(X\), including at the two binary representations of any dyadic rational because they are functions of the real value \(t(\omega)\).

Invertibility of \(S\) gives uniform lower bounds for its multiplier and its adjoint, so both \(\pi_{\rm Leb}(B(z))\) and its adjoint are bounded below uniformly for almost every \(z\). For example test against a fixed output or input vector on arbitrary measurable \(z\)-sets, then use a countable dense set of vectors. Norm continuity gives the bounds for every \(z\). Hence these operators are invertible for every \(z\). Faithful representation and spectral permanence for unital \(C^*\)-subalgebras give \(B(z)^{-1}\in\mathcal O_2\); inversion is norm-continuous, so \(B\) is invertible in \(C(\mathbb T,\mathcal O_2)\).

## 3. Two binary endpoint representations

Let \(X_-\) be the eventually-zero digit sequences, and \(X_+\) the eventually-one sequences. On \(\ell^2(X_\pm)\) give \(\mathcal O_2\) the prefix representation \(s_i e_\omega=e_{i\omega}\). Both sets are closed under prefixing and deleting the first digit; the first-digit partition gives the Cuntz relations. Cylinder multipliers act diagonally. Each interior dyadic \(t\in(1,2)\) has exactly one representation in each set. Identify these common basis labels by their real values and identify the exceptional sequence of all zeros, with \(t=1\), with the exceptional sequence of all ones, with \(t=2\), in a single endpoint basis index \(*\). After this identification write the two representations on the same Hilbert space as \(\pi_-,\pi_+\).

For each \(s_i\), the actions agree on every interior input basis vector (prefixing gives the same interior dyadic value), so they differ in only the endpoint column. The same is true up to finite rank for their adjoints and all polynomials in the generators. By norm closure,
\[
     \pi_+(A)-\pi_-(A)\ \text{is compact for every }A\in\mathcal O_2.
 \tag{4}
\]

For (3), every *interior output row* is identical in the two representations. Indeed for \(m\ge0\) the row reads the single input obtained by deleting \(m\) leading digits, with coefficient \(z^m\widehat\psi(2^m t)\). The two resulting inputs have the same real fractional value unless deletion gives the two endpoint expansions, which have been identified. For \(m=-k<0\), it reads the single input obtained by prefixing \(0^{k-1}1\), a common interior dyadic with fractional value \(2^{-k}t\), with the same coefficient in the two representations.

For the exceptional output row, all coefficients compare exactly by a one-step shift:
\[
\begin{array}{c|cc}
 &\text{input } *&\text{interior input}\\ \hline
 \pi_-(B),\ t=1&m\ge0&m<0:\ t_{\rm in}=1+2^m\\
 \pi_+(B),\ t=2&m\ge-1&m\le-2:\ t_{\rm in}=1+2^{m+1}.
\end{array}
\]
In the second row the coefficient is \(z^m\widehat\psi(2^{m+1})\); in the first it is \(z^m\widehat\psi(2^m)\). Thus relabeling the summation index \(m+1\) in the second row gives exactly \(z^{-1}\) times the first. This includes the special prefix \(1\) applied to the all-ones sequence at \(m=-1\). The step is exact also for the collapsed endpoint column, since the series converge in norm. With \(P_*\) the rank-one endpoint projection, we have
\[
    \pi_+(B(z))=\bigl(I+(z^{-1}-1)P_*\bigr)\pi_-(B(z)).
 \tag{5}
\]

## 4. Contradiction by a compact relative loop

Cuntz's calculation gives \(K_0(\mathcal O_2)=K_1(\mathcal O_2)=0\). By evaluation at one point of the circle, suspension and Bott periodicity, \(K_1(C(\mathbb T,\mathcal O_2))=0\): the evaluation kernel is \(C_0(\mathbb R,\mathcal O_2)\), whose \(K_1\) is \(K_0(\mathcal O_2)=0\), and evaluation splits by constants. Hence any invertible \(B\) as above is null-homotopic through invertibles **after a finite matrix stabilization**.

Apply the two representations, amplified to this stabilization, to each member \(A\) of the homotopy. Its relative loop \(U_A(z)=\pi_+(A(z))\pi_-(A(z))^{-1}\) is invertible and differs from the identity by the norm-continuous compact \((\pi_+(A)-\pi_-(A))\pi_-(A)^{-1}\), by (4). The homotopy therefore connects the identity to the stabilization of \(I+(z^{-1}-1)P_*\), by (5). This is impossible. To see it without invoking an additional relative \(K\)-group, the compact parts in this homotopy form a compact set in operator norm, since the parameters \((z,\text{homotopy time})\) are compact. Simultaneously compress them to one sufficiently large finite-dimensional space containing the exceptional basis vector; the norm error is uniform and can be made less than the reciprocal of the common bound on inverse norms. Thus \(I\) plus these compressions is still an invertible homotopy, with the two endpoint loops unchanged. The finite-dimensional determinants would then give a homotopy in \(\mathbb C^\times\) between \(1\) and \(z^{-1}\), whose windings are \(0\) and \(-1\). This contradiction proves the theorem.

## 5. Exact source and scope

- [Bownik–Rzeszotnik, 1905.08230, §2.2 and Problem 2.2](https://arxiv.org/html/1905.08230v1#S2.SS2) states precisely the Schwartz Riesz wavelet question, credits [Seip, *Wavelets in \(H^2(\mathbb R)\): Sampling, Interpolation, and Phase Space Density* (1992), pp. 529–540](https://www.sciencedirect.com/book/9780121745905/wavelets), and notes that Auscher's negative answer concerns the orthonormal or **biorthogonal** cases, not general Riesz systems with a non-affine dual. The exact question is also item 2 on [Bownik's Winter 2003 course sheet](https://pages.uoregon.edu/mbownik/teach/umich/hw3.650w03.pdf#page=2). No premise on the dual is used here.
- [Cuntz 1977](https://doi.org/10.1007/BF01625776) supplies simplicity of the Cuntz algebra and [Cuntz 1981, *K-theory for certain \(C^*\)-algebras*](https://jot.theta.ro/jot/archive/1981-005-001/1981-005-001-009.pdf) its \(K_0,K_1\) calculation. These inputs are standard; the argument uses the relative endpoint rows of the Hardy synthesis loop.
- Targeted checks of the exact problem plus Cuntz wavelet, Hardy Riesz, topological Balian–Low and index keywords did not find the same obstruction or an unconditional answer covering the nonbiorthogonal case. Priority is not certified. This is a Hardy-space **positive-frequency** obstruction; it does not rule out well-localized wavelets for \(L^2(\mathbb R)\), oversampled Hardy frames, or Hardy Riesz wavelets with discontinuous Fourier profile (e.g. the Shannon system).
