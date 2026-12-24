# Near-critical cutpoint counts: collapse at the mean scale and the exact last-cluster law

**Research draft; 19 December 2026.** [Hua-Ming Wang and Lingyun Wang, *Local time, upcrossing time and weak cutpoints of a spatially inhomogeneous random walk on the line*, SPA 181 (2025), 104550, Introduction, Remark 5 following Theorem 2](https://www.sciencedirect.com/science/article/abs/pii/S0304414924002588), explicitly expects a nondegenerate limit for \((\log\log n)^\beta |C\cap[1,n]|/\log n\) when \(0<\beta\le1\), for \(C=C(a,b), C(*,a)\), or \(C_w\). Here \(C(a,b)\) selects total local time \(a\) and total upcrossing count \(b\), \(C(*,a)\) selects total upcrossing count \(a\), and \(C_w\) is the paper's weak-cutpoint set. (The May 2024 arXiv v2 states the prior mean asymptotics and the \(\beta=0\) limit, but does not print this proposed nondegenerate law.) The expectation-normalized counts instead tend to zero in probability, for each of the listed sets. In the ordinary cutpoint case \(C(*,1)\) there is a joint nondegenerate replacement: the last location has an exponential gap on the hazard clock, and the total count scaled by the logarithm of that random location is asymptotically an independent exponential. The published Gamma laws at fixed drift \(\Upsilon/(2i)\), \(\Upsilon>1\), have different hypotheses and are not contradicted. This note is separate from the [2008 local-time limsup problem](csaki-foldes-revesz-cutpoint-local-time-sharp-limsup.md).

Let \(X\) be the reflected nearest-neighbor walk on the nonnegative integers, started at 0, with right transition probabilities \(p_i\) as in the \(\beta\)-family of Wang:
\[
 p_i=\frac12+\frac14\left(\frac1i+\frac1{i(\log\log i)^\beta}\right)
 \quad\text{for all sufficiently large }i,\qquad 0<\beta\le 1.
\]
At the finitely many remaining positive sites take the paper's regularization; none of the claimed limits changes for arbitrary fixed \(0<p_i<1\) there. Write \(D(i,j)=\sum_{k=i}^{j-1}\prod_{\ell=i+1}^k(1-p_\ell)/p_\ell\) and \(D(i)=D(i,\infty)\), so \(D(i)\sim i L(i)\), where \(L(i)=(\log\log i)^\beta\) for \(i\ge3\), by [Wang's Lemma 1](https://arxiv.org/pdf/2306.14376v2#page=5). Write \(C_i\) for the event that \(i\) is an ordinary cutpoint (exactly one upcrossing to \(i+1\)), \(N_n=\sum_{i=1}^n{\bf1}_{C_i}\), and \(M_n=\max\{i\le n:C_i,\ i\ge1\}\) with empty maximum zero. Set
\[
 H(t)=\sum_{3\le i\le t}\frac{1}{D(i)\log i}.
\]
By the paper's Corollary 1, there are almost surely infinitely many ordinary cutpoints, so \(M_n\to\infty\) almost surely. All logarithms are natural. At exceptional small values write \(\log(M_n\vee3)\) and \(\log(N_n\vee1)\).

**Theorem.** For every \(a\ge b\ge1\) and every \(C=C(a,b), C(*,a), C_w\),
\[
 \frac{L(n)}{\log n}|C\cap[1,n]|\ \longrightarrow\ 0 \quad\text{in probability}. \tag{1}
\]
The corresponding expectations converge to strictly positive constants, so these variables are not uniformly integrable. For the ordinary cutpoint count, with \(E_1,E_2\) independent mean-one exponentials, we have
\[
 \left(H(n)-H(M_n),\ \frac{N_n}{\log(M_n\vee3)}\right)
 \ \xrightarrow{\ d\ }\ (E_1,E_2). \tag{2}
\]
In particular, for \(0<\beta<1\),
\[
 \frac{\log\log n-\log(N_n\vee1)}{(\log\log n)^\beta}\ \xrightarrow{\ d\ }\ E_1;
 \tag{3}
\]
at \(\beta=1\),
\[
 \frac{\log(N_n\vee1)}{\log\log n}\ \xrightarrow{\ d\ }\ \mathrm{Uniform}[0,1]. \tag{4}
\]
The same limits (3) and (4) hold with \(\log(N_n\vee1)\) replaced by \(\log\log(M_n\vee3)\). The logarithmic law (2) is asserted only for ordinary cutpoints, not for other marks in (1).

## 1. The printed normalization degenerates for each mark

From Wang's [arXiv v2 display (27), PDF p. 13](https://arxiv.org/pdf/2306.14376v2#page=13), with the conditional hypotheses (23) and (24) verified for precisely these marks in the [proof of Theorem 1, §§5–6](https://arxiv.org/pdf/2306.14376v2#page=32), each large block satisfies
\[
 \mathbb P(C\cap(2^k,2^{k+1}]\ne\varnothing)
 \le \frac{C_0}{k}\sum_{2^{k-1}<i\le 2^{k+1}}\frac1{D(i)}
 \le \frac{C_1}{k(\log k)^\beta}. \tag{5}
\]
This is a finite-block inequality: (27) lower-bounds the expected number of marked sites in the enlarged block by the probability of an occupied block times a harmonic sum of order \(k\). The global summability assumption in Wang's convergence *conclusion* is used only after applying that inequality, and is not needed for (5). In the current model the one-site asymptotic and the conditional identities apply on the tail; the drift ratio is eventually increasing. For every fixed \(0<\alpha<1\), sum (5) over blocks between \(n^\alpha\) and \(n\), including the two boundary blocks. The sum is \(O_\alpha((\log\log n)^{-\beta})\to0\). Thus with probability tending to one all marked sites at most \(n\) already lie below \(n^\alpha\). By [Wang's Proposition 2 and Remark 3](https://arxiv.org/pdf/2306.14376v2#page=5), their expectation below \(n^\alpha\), multiplied by \(L(n)/\log n\), tends to \(\alpha\) times the corresponding constant, since \(L(\lfloor n^\alpha\rfloor)/L(n)\to1\). Apply Markov's inequality and let \(\alpha\downarrow0\) to prove (1). The positive limiting mean constants are \(2^{-a}\binom{a-1}{b-1}\), \(1\), and \(2\), respectively. In particular this rules out a nondegenerate law on the printed scale, rather than only ruling out convergence to the printed mean.

## 2. Last cutpoint and the harmonic excess

Let \(Q_i\) be the first-hit path segment from \(i\) to \(i+1\). These segments are independent by strong Markov. The event \(M_n=j\ge1\) depends only on \(Q_i\) with \(i>j\), since a cut at \(j\) means that all those segments avoid \(j\). Conditional on this event the remaining segments have their original independent laws. For \(i<j\), the event \(C_i\) then requires just the path from the first hit of \(i+1\) to the first hit of \(j+1\) to avoid \(i\), of probability \(1/D(i,j+1)\); the same formula gives the certain event at \(i=j\). Also \(\mathbb P(C_i)=1/D(i)\). In particular for \(3\le r\le n\),
\[
 H(n)-H(r-1)=\mathbb E[{\bf1}_{M_n\ge r}K(r,M_n)],\qquad
 K(r,j)=\sum_{i=r}^{j}\frac1{\log i\,D(i,j+1)}. \tag{6}
\]

We show uniformly over \(3\le r\le j/2\) as \(j\to\infty\) that
\[
 K(r,j)=1+H(j)-H(r-1)+o(1), \tag{7}
\]
and \(K(r,j)\le C\) when \(j/2<r\le j\) for large \(j\). Here are quantitative estimates justifying all cutoffs. Let \(m_j=\lfloor j/\log j\rfloor\). For \(i\ge j-m_j\), every scale-product factor between \(i+1\) and \(j\) is \(1+O(1/j)\), and a product over at most \(m_j\) factors is \(1+o(1)\), uniformly. Thus \(D(i,j+1)=(1+o(1))(j+1-i)\) and \(\log i\sim\log j\). The sum from \(j-m_j\) through \(j\) tends to \(1\), with exact coefficient because the harmonic sum there is \(\log m_j+O(1)\). On \(j/2\le i<j-m_j\), the scale products are uniformly bounded below by a positive constant, so the sum of \(1/(\log i\,D(i,j+1))\) is \(O(\log\log j/\log j)\). The sum of \(1/(\log i\,D(i))\) over all \(j/2\le i\le j\) is \(o(1)\). The same constant-product bound proves the assertion \(K(r,j)\le C\) when \(j/2<r\le j\).

For earlier \(i\), use the exact identity
\[
 D(i,j+1)=D(i)(1-P_{ij}),\qquad P_{ij}=\prod_{u=i}^{j}\left(1-\frac1{D(u)}\right), \tag{8}
\]
obtained by iterating \(D(u)-1=((1-p_{u+1})/p_{u+1})D(u+1)\) in the tail of the scale sum. If \(i\le\sqrt j\), then \(P_{ij}\le e^{-c\log j/L(j)}\) uniformly by the part of its product above \(\sqrt j\), using \(D(u)\le C u L(j)\) there. The difference between the two weighted sums up to \(\sqrt j\) is consequently bounded by \(C H(j)e^{-c\log j/L(j)}=o(1)\) since \(H(j)=O(\log\log j)\). For \(\sqrt j<i<j/2\), we have \(D(i)\ge c iL(j)\) (here \(L(i)/L(j)\to1\) uniformly), \(\log i\ge\tfrac12\log j\), and \(P_{ij}\le\exp[-c\log(j/i)/L(j)]\). The absolute difference summed over this region is thus at most
\[
 \frac{C}{L(j)\log j}\sum_{\sqrt j<i<j/2}
 \frac{1/i}{\exp(c\log(j/i)/L(j))-1}
 = O\!\left(\frac{1+\log L(j)}{\log j}\right)=o(1).
\]
For the bound, group \(i\)'s by unit widths of \(\log(j/i)\). Each group has bounded \(\sum 1/i\), the initial group begins at \(\log 2\), the groups up to \(L(j)\) contribute a harmonic sum of order \(L(j)(1+\log L(j))\), and the rest a geometric sum of order \(L(j)\). All difference terms are nonnegative, so discarding an initial portion \(i<r\) does not spoil the estimates. This proves (7).

The same estimates without the factors \(1/\log i\) show, with \(m=m_j\), that
\[
 \sum_{1\le i< j-m}\frac1{D(i,j+1)}=o(\log j). \tag{9}
\]
Indeed, on \([j/2,j-m)\) the harmonic bound is \(O(\log\log j)\). Below \(j/2\) the excess over the sum with \(D(i)\) in the denominator is \(O(1+\log L(j))+O(\log j\,e^{-c\log j/L(j)})\) by the same two earlier ranges. The unweighted sum with \(D(i)\) in the denominator is \(o(\log j)\) because \(D(i)/i\to\infty\); finitely many initial indices contribute \(O(1)\). In (7) and (9) all constants and errors depend on \(j\) only, not \(n\) or any observed trajectory.

## 3. Exponential gap on the hazard clock

For \(r\to\infty\), (5) with \(C=C(*,1)\) bounds \(\mathbb P(\exists\, i\in[r,2r]: C_i)\) by a quantity tending to zero, uniformly in \(n\). Equations (6) and (7), with the bounded kernel at \(r\le M_n<2r\) and \(H(2r)-H(r-1)=o(1)\), imply
\[
 H(n)-H(r-1)
 =
 \mathbb E[{\bf1}_{M_n\ge r}\{1+H(M_n)-H(r-1)\}]+o(1)
 \quad(n\ge r\to\infty). \tag{10}
\]
Set \(Y_n=H(n)-H(M_n)\). The deterministic sequence \(H(n)\) diverges because \(0<\beta\le1\), and its jumps tend to zero. At each fixed \(h>0\), choose \(r=r(n,h)\to\infty\) with \(h_n=H(n)-H(r-1)\to h\) and \(h_n\le h\), by crossing the level \(H(n)-h\) with \(H(r-1)\). Then (10) is
\[
 h_n=\mathbb P(Y_n<h_n)+\int_0^{h_n}\mathbb P(Y_n<t)\,dt+o(1). \tag{11}
\]
This implies tightness: for fixed large \(h\) the integral is at most \(h_n\mathbb P(Y_n<h_n)\), so \(\limsup_n\mathbb P(Y_n\ge h)\le 1/(1+h)\). At a continuity point \(h>0\) of any weak subsequential limit CDF \(F\), (11) gives \(h=F(h)+\int_0^h F(t)\,dt\) (dominated convergence of the integrals and a sandwich at \(h_n\)). Right-continuity extends to every \(h\ge0\), so \(F\) is continuous and solves this Volterra equation with \(F(0)=0\). Differentiating gives \(F'=1-F\), hence \(F(h)=1-e^{-h}\) on \(h\ge0\). This proves the first marginal of (2).

## 4. Conditional exponential cluster size and independence

Given \(M_n=j\), count the earlier cutpoints in \([j-m_j,j)\) as \(Z_j\). For \(j=i_0>i_1>\cdots>i_k\ge j-m_j\), the conditional joint membership probability is
\[
 \prod_{s=1}^k D(i_s,i_{s-1}+1)^{-1}. \tag{12}
\]
The constraints use the disjoint first-hit segments with indices in \((i_s,i_{s-1}]\); each such block needs to avoid \(i_s\). Once the higher blocks have passed their own avoidance tests they already avoid \(i_s\), so no further condition on them appears. For fixed \(k\), putting \(h_s=i_{s-1}-i_s\ge1\), the factor from this block is \((1+o(1))/(h_s+1)\) uniformly over all choices with \(\sum_s h_s\le m_j\), by the same near-diagonal scale-product bound as in (7). Thus the conditional \(k\)-th falling factorial moment of \(Z_j\) is
\[
 (1+o(1))k!\sum_{\substack{h_1,\ldots,h_k\ge1\\\sum_s h_s\le m_j}}
 \prod_{s=1}^k \frac1{h_s+1}\sim k!\,(\log j)^k.
\]
The upper and lower bounds on the sum are the \(k\)-th powers of the harmonic sums up to \(m_j\) and up to \(\lfloor m_j/k\rfloor\); both have coefficient one. This proves convergence of all normalized ordinary moments of \(Z_j/\log j\) to \(k!\). The exponential law is moment-determinate, by its moment generating function near zero; tightness and passage of each moment on subsequences use the higher moments just bounded. By (9), conditional expected count outside \([j-m_j,j]\) is \(o(\log j)\), so \(N_n/\log j\) given \(M_n=j\) has the same limit. These conditional laws do not depend on \(n\) once \(j\) is specified and has positive conditional-event probability; hence the convergence of bounded continuous test expectations is uniform in \(n\ge j\) as \(j\to\infty\). Since \(M_n\to\infty\) almost surely and \(Y_n\) is a function of \(M_n\), conditioning for products of bounded continuous test functions proves independence and (2).

Finally put \(W_t=\log\log(t\vee3)\). By \(D(i)\sim i(\log\log i)^\beta\), the difference \(H(n)-H(j)\) agrees up to relative error approaching zero uniformly as \(j\to\infty\), plus an absolute \(o(1)\) from sum versus integral, with \((W_n^{1-\beta}-W_j^{1-\beta})/(1-\beta)\) for \(\beta<1\), and with \(\log(W_n/W_j)\) for \(\beta=1\). The integral comparison uses the eventually decreasing summand \(1/[i\log i(\log\log i)^\beta]\). Substituting \(j=M_n\) is valid by \(M_n\to\infty\) and tightness of \(Y_n\). For \(\beta<1\) it gives \(W_{M_n}/W_n\to1\) in probability and then \((W_n-W_{M_n})/W_n^\beta\Rightarrow E_1\) by the mean-value theorem; for \(\beta=1\) it gives \(W_{M_n}/W_n\Rightarrow e^{-E_1}\), uniform on \([0,1]\). By the second, strictly positive, limit in (2), \(\log(N_n\vee1)-W_{M_n}=O_{\mathbb P}(1)\), which proves (3) and (4).
