# Roberts's length enumeration: the exact logarithmic asymptotic for \(O\)-sequences

Let \(L(n)\) be the number of distinct Hilbert vectors \(h=(1,h_1,\ldots,h_e)\) of standard graded Artinian algebras with \(\sum_i h_i=n\), with no restriction on embedding dimension or socle degree. Equivalently, count numerical \(O\)-sequences of total mass \(n\), not their realizations.

**Theorem.** \(\log L(n)\sim\pi\sqrt n\). Equivalently, \(L(n)=\exp((\pi+o(1))\sqrt n)\). This holds over every field by Macaulay's theorem.

[Leslie Roberts's 1994 Problem (6), p. 330](https://mast.queensu.ca/~robertsl/research.htm) asks for the enumeration by this total mass. [Stanley–Zanello, *A note on the asymptotics of the number of O-sequences of given length*, Discrete Math. 342 (2019), 2033–2034, Theorem 1 and Remark 2](https://arxiv.org/pdf/1810.07326#page=2) give \(p(n-1)\le L(n)\le\exp(O(\sqrt n\log n))\) and ask for an asymptotic. Their Remark 2 already identifies the late Macaulay form used below. The theorem determines the leading constant in the logarithm, not a ratio asymptotic for \(L(n)\) itself. The argument counts the partitions on **all** successive late plateaus together, then computes their exact variational constant.

## 1. Late Macaulay digits and their partition census

Pad a Hilbert vector by zeros past its socle degree. In homogeneous degree \(i\ge1\) write \(a^{\langle i\rangle}\) for the Macaulay shift of \(a\); a sequence with \(h_0=1\) is admissible exactly when \(0\le h_{i+1}\le h_i^{\langle i\rangle}\) for \(i\ge1\). The shift is strictly increasing on nonnegative integers (lexicographic order on the canonical binomial expansions is preserved by shifting). For \(C_i=\binom{i+2}{2}\), \(C_i^{\langle i\rangle}=C_{i+1}\). Thus if \(h_i\ge C_i\), all preceding \(h_j\ge C_j\), giving mass at least \(\binom{i+3}{3}\). Consequently, for a vector of mass \(n\) and
\[
 m_0=\lceil(6n)^{1/3}\rceil,
\]
one has \(h_i<C_i\) for every \(i\ge m_0\).

For \(h_i<C_i\) each top-minus-bottom in the \(i\)-binomial expansion is zero or one, with the ones forming its initial segment. More explicitly write uniquely
\[
 h_i=B_i(k_i)+a_i,\qquad
 B_i(k)=k(i+1)-\binom{k}{2},\qquad 0\le k_i\le i,\quad 0\le a_i\le i-k_i .
\tag{1}
\]
The first \(k_i\) nontrivial binomial terms sum to \(B_i(k_i)\); the remaining \(a_i\) terms are unit binomials. Equivalently the intervals \([B_i(k),B_i(k)+i-k]\) partition \(0,\ldots,C_i-1\). The shifted value is \(B_{i+1}(k_i)+a_i\). Hence for every adjacent pair in this range, the Macaulay condition is **equivalent** to \(k_{i+1}\le k_i\), with \(a_{i+1}\le a_i\) required exactly if \(k_{i+1}=k_i\). In the strictly decreasing case even the largest residual with the new \(k\) lies below \(B_{i+1}(k_i)\).

Start in degree \(m\ge1\) with maximum late slope \(K\), and prescribe plateau endpoints
\[
 b_{K+1}=m\le b_K\le\cdots\le b_1,\qquad \ell_k=b_k-b_{k+1}.
\]
The degree indices in the \(k\)-plateau are \(b_{k+1},\ldots,b_k-1\), for \(1\le k\le K\); the zero-slope tail begins at \(b_1\). Empty plateaus are permitted. Within a plateau the residuals form a partition with at most \(\ell_k\) parts each at most \(b_{k+1}-k\), since that is the cap on its first index and all subsequent caps increase. The zero-slope tail is an arbitrary partition with largest part at most \(b_1\). The fixed nonresidual mass is \(E=\sum_{i=m}^{b_1-1} B_i(k_i)\).

For \(q=e^{-\beta}\) and \(j\ge0\), put \(G_\beta(j)=\sum_{a=1}^j-\log(1-q^a)\). Standard rectangle partition enumeration by Gaussian binomials gives the residual generating weight. For an upper bound replace the \(k\)-plateau cap \(b_{k+1}-k\) by \(b_{k+1}\). Its logarithmic factor is then \(G_\beta(b_{k+1})+G_\beta(\ell_k)-G_\beta(b_k)\), including empty plateaus, and the zero-slope tail contributes \(G_\beta(b_1)\). These terms cancel to give the upper bound
\[
 \log\sum_{\text{residual choices}}q^{E+\sum_i a_i}
 \ \le\ -\beta E+G_\beta(m)+\sum_{k=1}^K G_\beta(\ell_k).
\tag{2}
\]
For \(K=0\), take \(b_1=m\). We will also use
\[
 g(x)=\int_0^x-\log(1-e^{-u})\,du,\qquad
 \beta G_\beta(j)\le g(\beta j),\qquad
 \beta G_\beta(j)\longrightarrow g(x)\ \text{if }\beta j\longrightarrow x<\infty .
\tag{3}
\]
These are upper and lower Riemann sums for the decreasing integrand, whose singularity at zero is integrable.

## 2. A variational constant in closed form

For any finitely supported nonincreasing sequence \(x_1\ge x_2\ge\cdots\ge0\), let \(y_k=x_k-x_{k+1}\) and
\[
 {\cal F}(x)=\sum_{k\ge1} g(y_k)-\frac12\sum_{k\ge1}x_k^2,\qquad
 {\cal C}=\sup_x {\cal F}(x).
\tag{4}
\]
Define \(x_k^*=\log((k+2)/k)\), \(y_k^*=x_k^*-x_{k+1}^*\), and \(s_k=\sum_{i=1}^k x_i^*=\log((k+1)(k+2)/2)\). The series in (4) converge at \(x^*\), since \(x_k^*=O(k^{-1})\), \(y_k^*=O(k^{-2})\), and \(g(z)=O(z(1+|\log z|))\) near zero. We have
\[
 u_k=1-e^{-y_k^*}=\frac{2}{(k+1)(k+2)},\qquad g'(y_k^*)=s_k .
\]
Concavity gives \(g(y_k)-g(y_k^*)\le s_k(y_k-y_k^*)\). Summing is legitimate: for either \(x\) or \(x^*\), \(\sum s_k y_k=\sum_i x_i^*x_i\) by summing the nonnegative terms in the opposite order. Thus \({\cal F}(x)\le {\cal F}(x^*)-\frac12\sum (x_k-x_k^*)^2\). Truncations of \(x^*\) converge in the value of (4): just the last difference changes to \(x_K^*\to0\), and both series tails go to zero. This proves \({\cal C}={\cal F}(x^*)\).

For the Rogers dilogarithm \({\cal L}(u)=\operatorname{Li}_2(u)+\frac12\log u\log(1-u)\), the complementary identity for \(\operatorname{Li}_2\) gives \(g(y_k^*)=\operatorname{Li}_2(u_k)+s_k y_k^*\). Since \(\sum s_k y_k^*=\sum (x_k^*)^2\), we have \({\cal C}=\sum_k{\cal L}(u_k)\). Apply the classical [five-term identity of the Rogers dilogarithm, (1.4) in Kirillov's survey](https://academic.oup.com/ptps/article-pdf/doi/10.1143/PTPS.118.61/5200829/118-61.pdf#page=6) to \(a=1/j\), \(b=2/(j+1)\), \(j\ge2\). As the other two arguments are \(a(1-b)/(1-ab)=1/(j+2)\) and \(b(1-a)/(1-ab)=2/(j+2)\), this gives
\[
 {\cal L}\left(\frac2{j(j+1)}\right)
 ={\cal L}(1/j)-{\cal L}(1/(j+2))
   +{\cal L}(2/(j+1))-{\cal L}(2/(j+2)).
\]
Telescoping, and using \({\cal L}(u)+{\cal L}(1-u)=\pi^2/6\), gives
\[
 {\cal C}={\cal L}(1/2)+{\cal L}(1/3)+{\cal L}(2/3)=\pi^2/4.
\tag{5}
\]

## 3. Uniform upper estimate at exact mass

For mass \(n\) choose \(m=\lceil n^{5/12}\rceil\); for large \(n\) it exceeds \(m_0\). By monotonicity of the slope after \(m_0\), we have \(K=k_m\le m_0\). There are at most \((n+1)^m\) prefixes below \(m\); the number of choices of \(K\) and positive-slope endpoints is at most \((m_0+1)(n+1)^{m_0}\), since every nonempty positive plateau ends before index \(n+1\). The logarithm of both overheads is \(o(\sqrt n)\). This includes profiles vanishing before \(m\), with empty late part.

Uniformly for \(i\ge m,\ k\le m_0\), (1) gives \(B_i(k)\ge\lambda ki\) where \(\lambda=1-m_0/(2m)\to1\). Also
\[
 \sum_{i=m}^{b_1-1} k_i i
 =\sum_{k=1}^{K}\sum_{i=m}^{b_k-1}i
 \ge \tfrac12\sum_{k=1}^K(b_k-m)^2 .
\]
For any \(\beta>0\), use \(x_k=\beta(b_k-m)\), \(x_{K+1}=0\), and multiply (2) by \(\beta\). Equations (2)–(3) give an upper bound \(g(\beta m)+\sum g(y_k)-\frac{\lambda}{2}\sum x_k^2\). By concavity of \(g\) and \(g(0)=0\), the last two sums are at most \(\lambda^{-1}{\cal F}(\lambda x)\le{\cal C}/\lambda\). For any fixed prefix and endpoints, the number of choices of the prescribed exact total mass is no more than \(q^{-n}\) times the weighted count; the prefix mass has safely been dropped. Taking \(\beta=\sqrt{{\cal C}/n}\) and using \(\beta m\to0\), we obtain
\[
 \log L(n)\le (2\sqrt{\cal C}+o(1))\sqrt n.
\tag{6}
\]

## 4. Lower bound via the weighted count and monotone extraction

Let \(Z(\beta)=\sum_{n\ge1}L(n)e^{-\beta n}\). Equation (6) implies \(\limsup_{\beta\downarrow0}\beta\log Z(\beta)\le{\cal C}\). For example, for each fixed \(\eta>0\) bound the large-\(n\) terms by \(\exp(2\sqrt{{\cal C}+\eta}\sqrt n-\beta n)\), absorb \(\eta'\beta n\), \(0<\eta'<1\), into a geometric sum, and maximize the remaining quadratic in \(\sqrt n\), giving \(({\cal C}+\eta)/((1-\eta')\beta)\).

For the lower bound on \(Z\), choose any fixed finite sequence \(x_1\ge\cdots\ge x_K\ge0\), put \(x_{K+1}=0\), take a fixed \(m>K\), and set \(b_k=m+\lfloor x_k/\beta\rfloor\). Choose the prefix \(h_j=\binom{j+2}{2}\) for \(j<m\); it permits every indicated first tail value in (1). By the exact Macaulay comparison in §1, **every** rectangle partition with its true cap \(b_{k+1}-k\), and every partition with largest part at most \(b_1\) in the zero tail, gives a distinct valid \(O\)-sequence. The prefix cost is fixed and \(\beta^2E\to\frac12\sum x_k^2\) by summing the linear term in \(B_i(k)\) on these fixed finitely many plateaus. Formula (3) gives the limit for each rectangle with its true cap: after multiplying by \(\beta\), the logarithmic factor tends to \(g(x_{k+1})+g(y_k)-g(x_k)\). This telescopes with the zero tail to \(\sum g(y_k)\). Thus \(\liminf\beta\log Z(\beta)\ge{\cal F}(x)\), and on taking the supremum we have \(\beta\log Z(\beta)\to{\cal C}\).

Finally, under the probability law proportional to \(L(n)e^{-\beta n}\) on \(n\), \(\beta^2 n\to{\cal C}\) in probability. Indeed, for any fixed \(0<\varepsilon<{\cal C}\) and small fixed \(a>0\), exponential Markov applied with \(\pm a\beta n\) bounds the upper and lower deviations by ratios \(Z((1\mp a)\beta)/Z(\beta)\) times \(\exp(\mp a({\cal C}\pm\varepsilon)/\beta)\), respectively. Their logarithms, multiplied by \(\beta\), have upper limits \({\cal C}a^2/(1\mp a)-a\varepsilon<0\). Consequently
\[
 \sum_{j\le({\cal C}+\varepsilon)/\beta^2} L(j)
 \ \ge\ Z(\beta)e^{({\cal C}-\varepsilon)/\beta}(1-o(1))
 =\exp((2{\cal C}-\varepsilon+o(1))/\beta).
\]
The numbers \(L(n)\) are nondecreasing: increase \(h_1\) by one, allowing initially \(h_1=0\); the Macaulay conditions remain valid and the map is injective. For each large \(n\) set \(\beta=\sqrt{({\cal C}+\varepsilon)/n}\) and bound the sum above by \(nL(n)\). It follows that \(\liminf\log L(n)/\sqrt n\ge (2{\cal C}-\varepsilon)/\sqrt{{\cal C}+\varepsilon}\). Let \(\varepsilon\) decrease to zero and combine with (5)–(6).

**Further comparison.** [Cioffi–Guida (2026), §1 and Proposition 2.6](https://doi.org/10.1007/s00200-026-00746-5) discuss Roberts's successive-ratio question and give recursive enumeration and sub-Fibonacci bounds; they explicitly note that their upper bound does not improve the 2019 asymptotic upper estimate. The 2019 subexponential upper estimate already rules out a successive-ratio limit strictly bigger than one. The logarithmic equivalent here, by itself, does not establish convergence of the successive ratios or give a multiplicative equivalent for the count.
