# The Björner deficit is stretched-exponentially small

Research proof, 18 December 2026. Same project as [the strict counterexample and sharp leading asymptotic](bjorner-spanning-trees-sharp-asymptotic-minimum.md), not a second problem count. Awaiting independent review.

**Theorem.** Use the notation of that proof: \(\mathcal X\) is a projection determinantal random set on \(N\) sites, its real symmetric projection kernel has constant diagonal \(\pi\in(0,1)\), and the centered-weight variance is at least \(c\pi\|w\|_2^2\) for a fixed \(c>0\). There are \(C,\gamma>0\) depending only on \(c\) such that, uniformly in all real zero-sum \(w\),
\[
 \mathbb P(X\ge0)\ \ge\ \pi-C\pi e^{-\gamma/\sqrt\pi},
 \qquad X=\sum_{i\in\mathcal X}w_i.                                    \tag{1}
\]
For the uniform spanning tree of \(K_n\), with \(\pi=2/n\) and \(c=1/2\), the strict finite deficit in Björner's proposed minimum is thus below every inverse power of \(n\). The explicit strict witness of the baseline remains; (1) does not give a matching error order, nor claim Björner's finite inequality. The question is [Oberwolfach 2017 problem (2), p.75](https://ems.press/content/serial-article-files/46666#page=71). The new ingredient is a multi-level conditional estimate, not the classical DPP determinant identity or the transfer-current representation.

## 1. A gap forced by excluding any moderately small set

It suffices to treat \(\pi\) sufficiently small depending on \(c\), and \(w\ne0\), \(\|w\|_2=1\), with \(\mathbb P(X\ge0)\le\pi\). The heavy positive site lemma and conditional Chebyshev bound from §1 of the baseline give a site \(e\) with \(w_e>\delta_0(c)>0\) and
\[
 \mathbb P(X<0\mid e\in\mathcal X)\le C_0\pi,\qquad
 \mathbb P(X\ge0,\ e\notin\mathcal X)\le C_0\pi^2.                       \tag{2}
\]
Write \(m=N\pi=\operatorname{rank}K>0\) for the deterministic set size. Take any \(F\) containing \(e\) with \(l=|F|\le L=\lfloor\eta/\sqrt\pi\rfloor\), where \(\eta>0\) will be a small constant depending only on \(c\). Let \(C_F\) be its complement, \(s_F=\sum_{i\in F}w_i\), and set \(u_i=w_i+s_F/(N-l)\) for \(i\in C_F\). Thus \(u\) is centered on \(C_F\); put \(\sigma_F=\|u\|_2\).

By a union bound \(\mathbb P(\mathcal X\cap F=\varnothing)\ge1-l\pi\). The kernel conditioned on exclusion is
\[
 K^- = K[C_F,C_F]+D_-,\qquad
 D_-=K[C_F,F] (I-K[F,F])^{-1}K[F,C_F].
\]
This follows by applying the Schur inclusion formula to the complementary DPP with kernel \(I-K\) and taking complements again (the complementary inclusion identity follows immediately from inclusion–exclusion). The matrix \(I-K[F,F]\) is invertible because \(\|K[F,F]\|\le l\pi<1/2\) for small \(\pi\). The kernel \(K^-\) is a positive contraction by the Schur complement of \(I-K\), and it is a projection because its induced set has constant size \(m\), so \(\operatorname{tr}(K^--(K^-)^2)=0\). Positivity and the original diagonal give \(|K_{ij}|\le\pi\), hence
\[
 0\le (D_-)_{ii}\le 2l\pi^2,\qquad
 \operatorname{tr}D_-=l\pi,\qquad
 \|\operatorname{diag}D_-\|_2\le\sqrt2\,l\pi^{3/2}.
\]
For the trace, use \(K[F,C_F]K[C_F,F]=K[F,F] (I-K[F,F])\); the last bound follows by multiplying the maximum diagonal by the trace.

The conditional variance of \(\sum_{C_F} u_i1_{\{i\in\mathcal X\}}\) is at least \(c\pi\sigma_F^2/2\). To see this, extend \(u\) by zero on \(F\) and compare the original and exclusion variance formulas. Write \(W=\operatorname{diag}(u)\), \(K_0=K[C_F,C_F]\), and \(d_0=\operatorname{tr}(W^2D_-)\). The two new mixed traces and the new square trace in \(\operatorname{tr}(W(K_0+D_-)W(K_0+D_-))\) are each nonnegative and at most \(d_0\), by positivity and \(K_0,D_-\le I\). The first variance trace increases by \(d_0\), so the loss is at most \(2d_0\le4l\pi^2\sigma_F^2=o(\pi\sigma_F^2)\) uniformly up to \(L\). The fourth-cumulant bound of the baseline for \(K^-\), whose diagonal is at most \(2\pi\), gives centered fourth moment \(O(\pi\sigma_F^4)\) (its proof only needs this diagonal upper bound). Consequently the exclusion-conditional centered positive-part expectation is at least \(b\pi\sigma_F\) for some \(b>0\) depending only on \(c\), by \(L^1,L^2,L^4\) interpolation.

Under exclusion denote the mean of \(X\) by \(\mu_-\). Its nonnegativity probability \(p_-\) is at most \(C_0\pi^2/(1-l\pi)\le2C_0\pi^2\) by (2), uniformly in \(F\). If \(\sigma_F>0\) and \(\mu_-\ge-b\pi\sigma_F/2\), then \(\mathbb E(X_+\mid\mathrm{exclude}\ F)\ge b\pi\sigma_F/2\). On the other hand, conditional Hölder gives
\[
 \mathbb E X_+\le p_-(\mu_-)_+ + O(\pi^{1/4}\sigma_F p_-^{3/4})
\]
in this conditional law, and \((\mu_-)_+\le\mathbb E X_+\). Therefore \(\mathbb E X_+=O(\pi^{7/4}\sigma_F)\), a contradiction for small \(\pi\). The exclusion mean is
\[
 \mu_-=-\frac{m}{N-l}s_F+\sum_{i\in C_F}u_i(D_-)_{ii}.
\]
Since \(l\le\eta/\sqrt\pi\), the second term in absolute value is at most \(\sqrt2\,\eta\pi\sigma_F\). Choose \(\sqrt2\eta\le b/4\), and use \(m/(N-l)\le2\pi\) for small \(\pi\). It follows that
\[
 s_F\ge b\sigma_F/8\quad(\sigma_F>0).                                   \tag{3}
\]
If \(\sigma_F=0\), the exclusion statistic is the deterministic value \(-m s_F/(N-l)\); \(p_-<1\) instead implies \(s_F>0\).

## 2. Repeated inclusion and a signed Chernoff estimate

Consider a set \(F\) as above whose full inclusion has positive probability; zero-probability branches are always omitted. The remaining sites then have the positive-contraction Schur kernel \(K^+=K[C_F,C_F]-D_+\), with \(D_+=K[C_F,F]K[F,F]^{-1}K[F,C_F]\). Its diagonal is at most \(\pi\), its trace is \(m-l\) by fixed size, and \(D_+\) is positive with diagonal at most \(\pi\) and trace \(l(1-\pi)\). Hence the conditional mean \(\mu_+\) of \(X\) satisfies
\[
 \mu_+=\frac{N-m}{N-l}s_F-\sum_{i\in C_F}u_i(D_+)_{ii}
 \ \ge\ (1-\pi)s_F-\sqrt{l\pi}\,\sigma_F .
\]
Using (3) and \(l\pi\le\eta\sqrt\pi\), for all sufficiently small \(\pi\) this is at least \(a\sigma_F\) for an absolute-in-\(\pi\) \(a>0\) depending only on \(c\). If \(\sigma_F=0\), the score is deterministically positive.

For \(\sigma_F>0\), put \(\delta=2\sqrt\pi\) and \(J_F=\{i\in C_F:u_i<-\delta\sigma_F\}\). Set these residual weights to zero, keeping the deterministic part of the score unchanged, and call the capped statistic \(Y\). Then \(Y\ge X\), equality on no selection from \(J_F\), and \(\mathbb E Y\ge a\sigma_F\) conditional on inclusion of \(F\). The capped weights \(v_i\) still satisfy \(\sum v_i^2\le\sigma_F^2\) and \(-v_i\le\delta\sigma_F\).

For \(t>0\) the DPP determinant and \(\log(1+x)\le x\) for the real eigenvalues of \((K^+)^{1/2}(e^{-t\operatorname{diag}v}-I)(K^+)^{1/2}\) give the conditional inequality
\[
 \log\mathbb E e^{-t(Y-\mathbb EY)}
 \le \sum_i K^+_{ii}(e^{-tv_i}-1+t v_i).
\]
The determinant is positive since \(I-K^++(K^+)^{1/2}e^{-t\operatorname{diag}v}(K^+)^{1/2}\) is positive definite. Take \(t=1/(\delta\sigma_F)\); then \(-t v_i\le1\) and \(e^z-1-z\le(e-2)z^2\) for all \(z\le1\), by its integral Taylor remainder. The right side is at most \((e-2)\pi/\delta^2=(e-2)/4\). It follows that \(\mathbb P(Y<0\mid F\subseteq\mathcal X)\le Q_\pi=\exp((e-2)/4-a/(2\sqrt\pi))\).

Write \(q_F=\mathbb P(X<0\mid F\subseteq\mathcal X)\). On no selection from \(J_F\) one has \(X=Y\); conditional inclusion of each further site has probability at most \(\pi\). Therefore, for \(l<L\),
\[
 q_F\le Q_\pi+\sum_{j\in J_F}\mathbb P(j\in\mathcal X\mid F\subseteq\mathcal X)\,q_{F\cup\{j\}}
 \le Q_\pi+\tfrac14\max_j q_{F\cup\{j\}},
\]
since \(|J_F|\le\delta^{-2}=1/(4\pi)\); an empty maximum contributes zero. This applies only to positive-probability conditioning events, so branches that would exceed the fixed size are absent. At \(l=L\) use \(q_F\le1\). Iteration gives \(q_{\{e\}}\le (4/3)Q_\pi+4^{-(L-1)}\le C e^{-\gamma/\sqrt\pi}\). The score succeeds with probability at least \(\pi(1-q_{\{e\}})\), proving (1) for small \(\pi\). Enlarging \(C\) makes the stated lower bound trivial in the remaining compact \(\pi\)-range. No independence of the conditional branches, nor a tail approximation of an infinite sequence, is used.