# Bounded-symbol truncated Toeplitz operators need not be norm dense

Independent proof candidate, 17 December 2026.

**Theorem.** There is an explicit Blaschke product \(\theta\) such that, if \(\mathcal T_\theta\) is the space of bounded truncated Toeplitz operators on the Hardy model space \(K_\theta=H^2\ominus\theta H^2\) and \(\mathcal S_\theta\) is the operator norm closure of its operators admitting bounded symbols, then
\[
  \mathcal T_\theta/\mathcal S_\theta
       \text{ contains a complemented copy of }\ell^\infty/c_0. \tag{1}
\]
In particular, bounded-symbol truncated Toeplitz operators are not always norm dense, answering the question in [Garcia–Ross, *Recent Progress on Truncated Toeplitz Operators*, immediately after Corollary 3.6](https://facultystaff.richmond.edu/~wross/pdf/rptto.pdf#page=13) (2011 preprint, 2013 publication). This differs from existence of a single TTO without a bounded symbol: even all compact TTOs lie in \(\mathcal S_\theta\).

## 1. Two adjacent radial scales are visible to one normalised model kernel

Take \(a_i=2^{-2^{i+4}}\), \(r_i=1-a_i\) for \(i\ge1\), and \(\theta\) the Blaschke product with these zeros. In fact the proof works whenever \(a_{i+1}/a_i\to0\) and all ratios are \(\le\eta\) for a fixed sufficiently small \(\eta>0\). Denote model kernels by
\[
 k_\xi(z)=\frac{1-\overline{\theta(\xi)}\theta(z)}{1-\bar\xi z}.
\]
The usual Hardy-normalized kernels
\[
 f_i(z)=\frac{\sqrt{1-r_i^2}}{1-r_i z}
\]
belong to \(K_\theta\) and have norm one since \(\theta(r_i)=0\). In the convention that the inner product is linear in its first argument, their Gram matrix \(G\) has real positive entries and
\[
 |G_{ih}|\le 2\sqrt{\min(a_i,a_h)/\max(a_i,a_h)}
          \le 2\eta^{|i-h|/2}\qquad(i\ne h).
\]
Choose \(\eta\) so \(4\sqrt\eta/(1-\sqrt\eta)<1\). Schur's test gives \(G\) boundedly invertible and \(G-I\) compact: compress to indices \(\ge N\), use the same estimate with \(\sup_{i\ge N}a_{i+1}/a_i\to0\), and the rest has finite rank. The span of \(f_i\) is dense in \(K_\theta\), as a function orthogonal to them vanishes at all zeros of the Blaschke product and belongs to \(\theta H^2\) by inner factorization. Hence the synthesis \(F:\ell^2\to K_\theta\) of \((f_i)\) is a bounded isomorphism with \(G=F^*F\).

For each pair \(p=2j-1,\ q=2j\), let
\[
 b_j=\sqrt{a_p a_q},\qquad \xi_j=1-b_j,\qquad
 s_j=\sqrt{2/a_p},\qquad g_j=k_{\xi_j}/\|k_{\xi_j}\|_2.
\]
Write \(H_{ij}=\langle k_{\xi_j},f_i\rangle/s_j\). Reproduction at \(r_i\) gives all positive real values:
\[
 H_{ij}=\frac{\sqrt{a_i(2-a_i)}}{s_j(a_i+b_j-a_i b_j)}
 \le
 \begin{cases}
 \sqrt{a_p/a_i},&i\le p,\\
 \sqrt{a_i/a_q},&i\ge q .
 \end{cases} \tag{2}
\]
At \(i=p,q\) the ratio in the display tends to \(1\), since \(b_j/a_p=a_q/b_j\to0\). Both row and column sums of \(H\) are bounded by a fixed geometric sum using (2). Also \(H e_j-(e_p+e_q)\to0\) in \(\ell^2\): the tails beyond the pair are bounded by geometric series in which the first ratio \(a_p/a_{p-1}\), respectively \(a_{q+1}/a_q\), tends to zero. Consequently
\[
 \|k_{\xi_j}\|_2^2/s_j^2
       =\langle G^{-1}H e_j,H e_j\rangle\longrightarrow 2.
 \tag{3}
\]
Here \(G^{-1}-I\) is compact, and the paired unit vectors tend weakly to zero. Denote \(c_{ij}=\langle g_j,f_i\rangle\); (2), (3) and Schur's test show that the matrix \(c\) is bounded \(\ell^2\to\ell^2\) (in fact its row and column sums are bounded). Since \(F^*\) is invertible, this says the \(g_j\) form a Bessel sequence in \(K_\theta\). Moreover
\[
 c_{p j},c_{q j}\to 1/\sqrt2,\qquad
              \sum_{\ell\ne j}|c_{p\ell}c_{q\ell}|\to0.  \tag{4}
\]
For the latter assertion, \(\sup_{\ell\ne j}|c_{p\ell}|\to0\) by (2): for \(\ell<j\) use the ratio \(a_p/a_{p-1}\), and for \(\ell>j\) use \(a_{p+1}/a_p\). Multiply by the uniformly bounded sum of the \(q\)-th row.

## 2. Bounded symbols vanish under an entire sequence of probes

Let \(C_\theta\) be the canonical conjugation on \(K_\theta\), with boundary values \(C_\theta f(z)=\theta(z)\overline{z f(z)}\). It preserves pointwise boundary modulus. For any bounded operator \(A\) on \(K_\theta\) define
\[
                       P_j(A)=\langle A C_\theta f_q,f_p\rangle .
\]
Then \(|P_j(A)|\le\|A\|\). For \(A=A_\varphi=T_\varphi\) with \(\varphi\in L^\infty(\mathbb T)\), the defining compression yields
\[
               |P_j(A)|\le\|\varphi\|_\infty\int_{\mathbb T}|f_p f_q|\,dm\longrightarrow0. \tag{5}
\]
Indeed write \(z=e^{it},\, -\pi\le t\le\pi\), and split at \(|t|=b_j\). On the inner interval the normalized kernel squared \(|f_p|^2\) has integral at most \(C b_j/a_p\) since the denominator is at least \(a_p\). On the outer interval \(|f_q|^2\) has integral at most \(C a_q/b_j\), using \(|1-r_q e^{it}|^2=a_q^2+2r_q(1-\cos t)\ge c(a_q^2+t^2)\). Cauchy–Schwarz on the two intervals, with the other kernel's full norm one, proves (5). By continuity, \(A\mapsto(P_j(A))_j\) sends \(\mathcal S_\theta\) into \(c_0\).

## 3. Bounded Toeplitz sums realize arbitrary persistent probe sequences

For \(\gamma\in\ell^\infty\) define
\[
  A_\gamma=\sum_j\gamma_j\, g_j\otimes C_\theta g_j ,
  \qquad (x\otimes y)f=\langle f,y\rangle x. \tag{6}
\]
This is a bounded linear construction in \(\gamma\) since the \(g_j\) and \(C_\theta g_j\) are Bessel sequences: it is the product of their synthesis/analysis maps with the diagonal operator \(\operatorname{diag}\gamma\). The partial sums converge strongly. Each rank-one summand is a TTO with bounded symbol, by [Sarason, Theorem 5.1(a)](https://files.ele-math.com/articles/oam-01-29.pdf#page=12): the unnormalized \(k_\xi\otimes C_\theta k_\xi\) has boundary symbol \(\overline{\theta(z)/(z-\xi)}\), which is bounded for every fixed \(|\xi|<1\). The TTO space is weak operator closed, for example by the compression criterion of [Sarason, Theorem 4.1](https://files.ele-math.com/articles/oam-01-29.pdf#page=10). Thus (6) belongs to \(\mathcal T_\theta\). If \(\gamma\in c_0\), the same diagonal factorization shows operator norm convergence of the partial sums, so (6) lies in \(\mathcal S_\theta\).

Antilinearity and isometry of \(C_\theta\) give, with \(p,q\) paired as before,
\[
    P_j(A_\gamma)=\sum_\ell\gamma_\ell c_{p\ell}c_{q\ell}
                =\frac12\gamma_j+o(1)      \tag{7}
\]
by (4). The error tends to zero uniformly over \(\|\gamma\|_\infty\le1\). Hence \( [\gamma]\mapsto [2A_\gamma] \) is a bounded injection of \(\ell^\infty/c_0\) into \(\mathcal T_\theta/\mathcal S_\theta\) with bounded left inverse \([A]\mapsto[(P_j(A))]\), since (5) kills \(\mathcal S_\theta\). Their composition in the other order is a bounded projection, proving (1). For example \(\gamma_j=1\) then yields a single TTO of distance at least \(1/2\) from \(\mathcal S_\theta\).

## Literature and precise scope

Baranov–Bessonov–Kapustin proved weak density (the preceding Corollary 3.6), which is compatible with this result. The known density of continuous bounded-symbol approximants in the compact TTO class is explicitly recorded in [Looi, arXiv:2610.31382v1, after Corollary 5.3](https://arxiv.org/pdf/2610.31382#page=20), citing O'Loughlin; in particular compact examples without bounded symbols cannot settle the present problem. Looi and [Ma, arXiv:2610.28417v1](https://arxiv.org/abs/2610.28417) address existence and uniform bounds for individual bounded symbols; Looi also gives dense meagre subsets within compact TTOs and unbounded least symbol norms. Those do not imply operator-norm non-density in the full bounded space. No exact negative answer to the norm-density question or its complemented-quotient form was found in the targeted primary search. The statement here does not classify the model spaces where norm density fails.