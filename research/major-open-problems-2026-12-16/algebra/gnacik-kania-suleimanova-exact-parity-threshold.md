# Exact parity thresholds for symmetric doubly stochastic Suleĭmanova spectra

## 1. Questions, result, and comparison

For \(n\ge1\) and \(\alpha_1,\ldots,\alpha_{n-1}\ge0\), put \(\beta=\sum_i\alpha_i\) and consider the list
\[
 \sigma=(1,-\alpha_1,\ldots,-\alpha_{n-1}),\qquad \operatorname{tr}\sigma=1-\beta\ge0.
\]
Let \(\delta_n\) be the smallest \(\delta\in[0,1]\) such that **every** such list in size \(n\) with \(1-\beta\ge\delta\) is the spectrum of a real symmetric doubly stochastic matrix (entrywise nonnegative and all row and column sums one).

**Theorem.** \(\delta_1=0\), and for \(n\ge2\),
\[
 \boxed{\displaystyle
 \delta_n=\begin{cases}
 0,& n\ {\rm even},\\
 1/n,& n\ {\rm odd}.
 \end{cases}}
\]
Thus the single threshold valid in all sizes is exactly \(1/3\), with non-strict inequality. In even size the realizing matrix can also be taken centrosymmetric and to have constant diagonal \((1-\beta)/n\); in particular every even-sized trace-zero list is realized in its own size, including sizes \(4k+2\) beyond \(2\). The odd assertion is a sharp *uniform trace threshold*, not a characterization of the realizable lists below it.

[Gnacik and Kania, arXiv:1909.01291, Definition 1 and Problem 1, pp. 3–4](https://arxiv.org/pdf/1909.01291#page=3), published in *Linear Algebra Appl.* 592 (2020), 175–187, [doi:10.1016/j.laa.2020.01.029](https://doi.org/10.1016/j.laa.2020.01.029), ask exactly the size-uniform question with \(1+\sum_{j=2}^n\lambda_j\ge\delta\), \(\lambda_j\le0\), and prove \(\delta=1/2\) is sufficient. Sorting is only notation below; the result includes ties and zero eigenvalues. [Johnson and Paparella, *Perron spectratopes and the real nonnegative inverse eigenvalue problem*, §§6, pp. 16, 18](https://arxiv.org/pdf/1508.07400#page=16) (2015 preprint, 2016 journal) record Johnson–Marijuán–Pisonero's doubly stochastic question as Problem 6.2 and separately ask the trace-zero version as [Problem 6.8](https://arxiv.org/pdf/1508.07400#page=18); their Theorem 6.3 gives symmetric realizations in Hadamard orders. Our even theorem gives the affirmative part of both in *every even order*, with no padding, and does not claim that the unrestricted odd case is generally affirmative. [Nader–Mourad–Bretto–Abbas (2019)](https://www.sciencedirect.com/science/article/pii/S0024379519300412) established odd-order negative examples in the doubly stochastic problem. [Raeisi Sarkhoni–Momenaee Kermani–Rivaz (2025)](https://doi.org/10.1016/j.laa.2024.12.020) proved the exact odd-order one-negative-eigenvalue obstruction used for sharpness here. We rederive it for completeness, not as a new obstruction. [Kania, arXiv:2509.24079 (2025), §§3–5](https://arxiv.org/pdf/2509.24079) optimizes fixed cycle eigenbases and also treats Hadamard orders. The new sufficiency argument below uses an orthogonal decomposition adapted to the requested list, not a single prescribed eigenbasis.

## 2. A centered constant-diagonal Gram matrix in every even size

Given a real symmetric positive semidefinite \(G\) with \(G\mathbf1_n=0\), eigenvalue list \((0,\alpha_1,\ldots,\alpha_{n-1})\), and \(G_{ii}\le1/n\), set \(P=J_n/n-G\), where \(J_n\) is the all-ones matrix. Then \(P\) has eigenvalue \(1\) on the constant vector and acts as \(-G\) on its orthogonal complement. It has row and column sums one and is entrywise nonnegative since \(|G_{ij}|\le\sqrt{G_{ii}G_{jj}}\le1/n\). Conversely, any symmetric doubly stochastic realization gives such \(G\) by this formula, including when some \(\alpha_i=0\).

In fact, for \(n=2m\) we construct a centered PSD matrix \(G\) with **constant** diagonal \(\beta/n\) for any prescribed \(\alpha_i\ge0\), without restricting \(\beta\) until we form \(P\). For \(m=1\) use \(G=\alpha_1 vv^\top\), \(v=(1,-1)/\sqrt2\). For \(m\ge2\), sort the masses in descending order and split
\[
 a_i=\alpha_{2i-1}\quad(1\le i\le m),\qquad
 b_i=\alpha_{2i}\quad(1\le i\le m-1).
\]
Thus \(a_1\ge b_1\ge a_2\ge\cdots\ge b_{m-1}\ge a_m\). Write \(\bar b=m^{-1}\sum_i b_i\), \(\bar a=m^{-1}\sum_i a_i\), and \(\Delta=a_1-a_m\).

On \(\mathbb R^m\) choose a centered PSD matrix \(B\) with eigenvalues \(0,b_1,\ldots,b_{m-1}\) using the real Fourier basis on \(\mathbb Z/m\mathbb Z\): the normalized constant vector gets zero, consecutive \(b_{2j-1},b_{2j}\) go to the cosine and sine of frequency \(j\) for \(1\le j\le\lfloor (m-1)/2\rfloor\), and for even \(m\) the last mass goes to the flat alternating column. The paired squared entries at coordinate \(x\) are \(m^{-1}(1+\cos(4\pi jx/m))\) and \(m^{-1}(1-\cos(4\pi jx/m))\). Hence for either parity
\[
 \big|B_{xx}-\bar b\big|
 \le \frac1m\sum_{j=1}^{\lfloor (m-1)/2\rfloor}(b_{2j-1}-b_{2j})
 \le\frac{b_1-b_{m-1}}m\le\frac{\Delta}m.                 \tag{1}
\]
The second inequality sums a subset of the nonnegative consecutive gaps of the sorted \(b\)'s; the \(m=2\) sum is empty and the alternating column gives \(B_{xx}=\bar b\) exactly. If \(\Delta=0\) then both mass lists are constant and there is no deviation.

Define \(d_x=\beta/m-B_{xx}\). We show \(d\) is majorized by \(a=(a_1,\ldots,a_m)\). Its sum is \(\sum_i a_i\), with \(|d_x-\bar a|\le\Delta/m\). The sum of its \(k\) largest deviations from \(\bar a\) is at most \(\min(k,m-k)\Delta/m\), by bounding either the top \(k\) deviations or the negatives of the other \(m-k\). On the other hand, expanding into consecutive gaps gives for \(1\le k<m\)
\[
 \sum_{i=1}^{k}(a_i-\bar a)
 =\sum_{j=1}^{m-1}\left(\min(k,j)-\frac{kj}{m}\right)(a_j-a_{j+1})
 \ge\frac{\min(k,m-k)}m\Delta .                            \tag{2}
\]
Indeed the coefficient is \(j(m-k)/m\) for \(j\le k\), and \(k(m-j)/m\) for \(j\ge k\). This verifies each defining inequality including ties or \(\Delta=0\). The real [Schur–Horn theorem](https://doi.org/10.2307/2372705) now gives a real symmetric \(A\) with diagonal \(d\) and eigenvalues \(a_i\), so \(A\) is PSD. The use of a real orthogonal conjugation is sufficient here.

The maps \(U_\pm:\mathbb R^m\to\mathbb R^{2m}\), \(v\mapsto(v,\pm v)/\sqrt2\), have orthogonal images that span the whole space. Set
\[
 G=U_+BU_+^\top+U_-AU_-^\top.
\]
Its spectrum is the union of those of \(A,B\), its constant vector lies in the zero eigenspace inherited from \(B\), and its diagonal entries are \((B_{xx}+d_x)/2=\beta/(2m)\). Thus \(P=J_n/n-G\) is a realization for \(\beta\le1\); each entry is at least \((1-\beta)/n\). The involution which swaps the two equal halves commutes with \(G\) and with \(P\); permuting coordinates makes this involution the reversal permutation, which gives the claimed centrosymmetry (and persymmetry since \(P\) is symmetric). No Hadamard matrix is used.

## 3. Odd size and the matching obstruction

Let \(n\ge3\) be odd and arrange, for example, \(\alpha_1\ge\cdots\ge\alpha_{n-1}\). Put \(a_*=\alpha_{n-1}\). By §2 realize the remaining masses in a centered even-size Gram matrix \(G_0\) on the first \(n-1\) coordinates with constant diagonal \((\beta-a_*)/(n-1)\). Extend \(G_0\) by zero in the last row and column. The centered unit vector
\[
 w=\frac{(1,\ldots,1,-(n-1))}{\sqrt{n(n-1)}}
\]
belongs to its kernel and is orthogonal to the eigenvectors in the centered subspace of the first \(n-1\) coordinates. Thus \(G=G_0+a_*ww^\top\) has exactly the desired eigenvalue list, with no loss of zero multiplicities. At an old coordinate its diagonal entry is
\[
 \frac{\beta-a_*}{n-1}+\frac{a_*}{n(n-1)}
 \le\frac{\beta}{n-1}.
\]
At the new coordinate it is \(a_*(n-1)/n\le\beta/n\) since \(a_*\) is the smallest of \(n-1\) nonnegative numbers of sum \(\beta\). Both are at most \(1/n\) whenever \(\beta\le(n-1)/n\). This proves sufficiency at \(1-\beta\ge1/n\), including equality.

For necessity of this **uniform** bound use the prior rank-one test \((1,-\beta,0,\ldots,0)\), \(0<\beta\le1\). If it has a symmetric doubly stochastic realization, the \(1\)-eigenspace is exactly the constants (it is simple), so subtracting from \(J_n/n\) gives \(G=\beta vv^\top\) for a real centered unit vector \(v\). In odd \(n\), \(\|v\|_\infty^2\ge1/(n-1)\): the maximum of \(\sum x_i^2\) on the cube slice \(|x_i|\le1,\sum x_i=0\) is attained at a vertex. There can be at most one nonsaturated coordinate at a vertex, since opposite variations of two nonsaturated coordinates stay in the slice. There must be a nonsaturated coordinate by odd parity, and it is zero since the sum of the \(n-1\) saturated signs is an even integer. Thus the maximum on the slice is \(n-1\), applied to \(x=v/\|v\|_\infty\). Entrywise nonnegativity on the diagonal forces
\[
  \frac1n\ge \beta\|v\|_\infty^2\ge\frac{\beta}{n-1}.
\]
For \(1-\beta<1/n\) this rank-one list is impossible, proving that no lower trace threshold can work. Taking \(n=3\) gives the all-size lower bound, and the even and odd constructions give the all-size upper bound.