# Sharp waiting time for discrete first-passage patterns

**Theorem.** Let \((S_j)_{j\ge0}\) be simple symmetric random walk, and let \(m_n\) be positive integers with \(m_n\equiv n\pmod2\) and \(m_n/\sqrt n\to c\in(0,\infty)\). Let \(I_n\) be the first start index \(i\ge0\) at which the next \(n\) steps form a first passage from \(S_i\) to \(S_i-m_n\), and let \(T_n=I_n+n\) be the detection time. Then
\[
 \frac{I_n}{n\log n},\ \frac{T_n}{n\log n}
 \ \Rightarrow\ \operatorname{Exp}\!\left(2\sqrt{2\pi}\,c\,e^{-c^2/2}\right)
\quad\text{(rate parametrization)},
\]
and
\[
 {\mathbb E}T_n\ \sim\ {\mathbb E}I_n\
 \sim \frac{e^{c^2/2}}{2\sqrt{2\pi}\,c}\,n\log n .
 \tag{1}
\]
In fact the rescaled waiting times have uniform exponential upper tails (and hence all fixed positive moments converge).

**Original question.** [Pitman–Tang, *Patterns in random walks and Brownian motion*, Séminaire de Probabilités XLVII (2015), Open Problem 1(2), p. 65](https://www.columbia.edu/~wt2319/Patterns.pdf#page=17) asks for the exact asymptotics of the mean waiting time for \(\mathcal{FP}^{\lambda,n}\), the first-passage walks ending at the parity-adjusted \(\lambda_n\sim\lambda\sqrt n\), fixed \(\lambda<0\). Our \(c=-\lambda\) gives the literal equivalent in (1) and a limiting law. The earlier Theorem 5(4) bounded the expected waiting between respective orders \(n\) and \(n^{5/4}\). Immediately below the open problem, the printed Peres Conjecture 1 predicts the two-sided order \(n\log n\). This proves that conjecture and strengthens it to the exact mean equivalent and exponential waiting law. We do not claim a new result for the separate bridge clause, for which the authors already mention a scaling-limit approach in the paragraph after this problem. Targeted searches for this exact first-passage pattern, question label, and asymptotic did not find a predecessor. This is a proposed proof, not externally refereed.

## 1. Exact overlaps and the prefix score

For \(h\ge1\) and integer \(k\), write
\[
 a_h(k)={\bf1}_{\{k>0\}}\frac{k}{h}\,{\mathbb P}(S_h=k).
\]
The ballot identity says that this is the probability to first hit \(-k\) at time \(h\) for \(k>0\), and it is zero for \(k\le0\) by definition. Let
\[
 A_i=\{ S_{i+j}>S_i-m_n\ (0\le j<n),\quad S_{i+n}=S_i-m_n\},
 \qquad p_n={\mathbb P}(A_0)=a_n(m_n).
\]
The lattice local central limit theorem gives
\[
 n p_n\longrightarrow b_c=c\sqrt{2/\pi}\,e^{-c^2/2}.
 \tag{2}
\]
The span-two factor is retained: \(m_n\) has the same parity as \(n\).

With \(\mathcal F_j=\sigma(S_0,\ldots,S_j)\), the exact conditional overlap formula on \(A_i\) is
\[
 {\mathbb P}(A_{i+h}\mid\mathcal F_{i+n})
 = a_h\big(-(S_{i+h}-S_i)\big)\quad(1\le h\le n).
 \tag{3}
\]
For \(h<n\), if \(S_{i+h}\ge S_i\), the already observed value at \(i+n\) lies at or below the target of \(A_{i+h}\), excluding that event because it is too early. Otherwise \(S_{i+h}<S_i\); the target \(S_{i+h}-m_n\) lies strictly lower than the entire already observed part of the walk from \(i+h\) to \(i+n\). From \(i+n\), the fresh \(h\) steps must first descend exactly \(S_i-S_{i+h}\) at step \(h\). This gives (3); at \(h=n\) the whole new pattern is fresh and the same formula simply reads \(a_n(m_n)\). For \(h>n\) the conditional probability is \(p_n\). The formulas hold when testing a detected first occurrence at a stopping time, by applying them on each deterministic detection-time event, which is measurable with respect to the corresponding past.

For \(H=\lfloor n/(\log n)^2\rfloor\) define the random prefix score for a walk started at zero by
\[
 Z_H=\sum_{h=1}^H a_h(-S_h).
\]
For a fresh walk, symmetry gives
\[
 {\mathbb E}a_h(-S_h)=\sum_{k>0,\ k\equiv h\ (2)}
                 \frac{k}{h}\,{\mathbb P}(S_h=k)^2,\qquad
 h\,{\mathbb E}a_h(-S_h)\longrightarrow\kappa=\frac1{2\pi}.
 \tag{4}
\]
For the limit, the local limit probability at \(k=x\sqrt h\) is asymptotic to \(2(2\pi h)^{-1/2}e^{-x^2/2}\), on the proper parity lattice. The Riemann sum for \(h\,{\mathbb E}a_h(-S_h)\) has mesh \(2/\sqrt h\) and limit \(\pi^{-1}\int_0^\infty x e^{-x^2}dx=1/(2\pi)\). The tails are uniform by the Gaussian binomial bound specified below. Hence \({\mathbb E}Z_H=(\kappa+o(1))\log n\).

## 2. Sharp concentration of the score under a detected pattern

Let \(b_h(k)={\mathbb P}(S_h=k)\). On the admissible nonnegative parity lattice \(\,b_h(k+2)/b_h(k)=(h-k)/(h+k+2)\,\) for \(k\le h\), with zero at \(k+2>h\). The central binomial estimate and successive applications of this ratio give \(b_h(k)\le C h^{-1/2}e^{-c_0 k^2/h}\) for \(0\le k\le h\), with absolute constants \(C,c_0>0\). For example the ratio is at most \(\exp[-(k+1)/(h+1)]\), so multiplying the ratios from the smallest nonnegative lattice point proves the asserted Gaussian bound after altering constants. Therefore
\[
 \sup_k a_h(k)\le C/h,\qquad
 \sup_{k\equiv h\ (2)}|a_h(k+2)-a_h(k)|\le C h^{-3/2}.
 \tag{5}
\]
For the second bound at nonnegative admissible \(k\le h\), the difference equals
\[
 \frac{b_h(k)}{h}\left[2-\frac{(k+2)(2k+2)}{h+k+2}\right] .
\]
Its absolute value is bounded by \(C b_h(k)(1+k^2/h)/h\), and the Gaussian bound applies. The one lattice step across zero for odd \(h\) costs at most \(b_h(1)/h\); all other nonpositive or out-of-range cases follow from the zero convention or the same endpoint ratio.

Changing one step at index \(j\) changes \(S_h\) by two for \(h\ge j\), and thus the total score by at most \(C\sum_{h=j}^H h^{-3/2}\le C'/\sqrt j\). The bounded differences inequality on independent increments yields
\[
 {\mathbb P}(|Z_H-{\mathbb E}Z_H|>(\log n)^{3/4})
      \le 2e^{-c_1\sqrt{\log n}}.
 \tag{6}
\]
The same estimate up to a constant holds under \(\mathbb P(\,\cdot\mid A_0)\). Indeed the Radon–Nikodym derivative of the prefix law relative to the fresh-walk prefix law is \(\mathbb P(A_0\mid\mathcal F_H)/p_n\). This numerator is zero if the path has already hit \(-m_n\), and otherwise is \(a_{n-H}(m_n+S_H)\le C/(n-H)\) by (5); (2) bounds the ratio by a constant depending only on the fixed limit \(c>0\).

Call an occurrence good if its prefix score, shifted to start at \(S_i\), differs from the deterministic mean \({\mathbb E}Z_H\) by at most \((\log n)^{3/4}\). Thus good scores are uniformly \((\kappa+o(1))\log n\), and conditional on any fixed occurrence its bad probability is \(o(1/\log n)\) by (6). The upper bound \(C\log n\) holds deterministically for all overlap sums up to \(n\) by (5). Moreover, the part after \(H\) and through \(n\) is \(O(\log(n/H))=O(\log\log n)\), also deterministically. No independence between overlapping pattern indicators is assumed.

## 3. A sharp block probability from first-detection conditioning

Let \(C_L=\sum_{i=0}^{L-1}{\bf1}_{A_i}\), \(q_n(L)={\mathbb P}(C_L>0)\), and take \(L=L_n\sim tn\) for fixed \(t>0\). If there is an occurrence with start in this block, stop at its first detection time \(\tau=i+n\); this is a stopping time, possibly infinite if there is none in the block. The first occurrence is bad with probability at most \(L p_n\,o(1/\log n)=o(1/\log n)\), by a union bound over deterministic starts and the preceding bad estimate.

On \(\tau<\infty\), no occurrence with an earlier start contributes to \(C_L\). Using (3), the conditional expected count in the block is at most
\[
 1+Z_H+O(\log\log n)+L p_n .
\]
If there are fewer than \(H\) available shifts we use only the upper bound by the full nonnegative prefix score. The last term bounds shifts beyond \(n\) by their fresh probabilities. Thus the conditional mean is at most \((\kappa+o(1))\log n\) on good, and \(O(\log n)\) on all occurrences. Taking expectations and bounding the bad contribution by \(o(1)\) gives
\[
 Lp_n={\mathbb E}C_L\le (\kappa+o(1))\log n\ q_n(L)+o(1).
\]
Conversely use the expected count in the extended start block \([0,L+H-1]\). On a good first occurrence from the original block it contains all \(H\) following shifts, whose combined conditional expected count is \(Z_H\) by (3). Hence
\[
 (L+H)p_n\ge (\kappa-o(1))\log n\
                 \big(q_n(L)-o(1/\log n)\big).
\]
Since \(H=o(n)\) and \(Lp_n\to t b_c>0\), these inequalities prove
\[
 q_n(L)\sim\frac{Lp_n}{\kappa\log n}.
 \tag{7}
\]
The slight extension of the second block is only to avoid a possibly truncated final cluster; it does not change the leading count.

## 4. Exponential waiting law and mean

Partition start indices into consecutive blocks of \(n\) starts. Write \(J_j\) for the indicator that block \(j\) has an occurrence. Each uses only increments in its own chronological block and the next, so sigma-fields of groups with no equal or adjacent blocks are independent. Let \(q=q_n(n)\sim b_c/(\kappa\log n)\). The neighboring double-hit probability is exactly \(2q-q_n(2n)=o(q)\), since two adjacent half-open start blocks form the block of \(2n\) starts. This uses (7) at \(t=1,2\).

For completeness, when checking \(M_n\sim x\log n\) consecutive blocks, group them into groups of \(k_n=\lfloor\sqrt{\log n}\rfloor\) consecutive blocks separated by one discarded block. For each group the union probability is \(k_n q(1+o(1))\): the Bonferroni correction is at most \(k_n o(q)\) for adjacent pairs plus \(O(k_n^2q^2)\) for independent pairs. Retained groups are independent. The discarded blocks cost probability \(O(M_n q/k_n)=o(1)\), and the incomplete final group costs \(O(k_n q)=o(1)\). Consequently the no-hit probability tends to \(\exp(-x b_c/\kappa)\). At most one partial block separates a general start-index threshold from a multiple of \(n\), and \(q=o(1)\). This proves the asserted exponential distribution for \(I_n/(n\log n)\); adding \(n\) for detection time has no effect.

Finally, using just every other block gives independent block trials, each with success probability \(q\ge c_2/\log n\) for large \(n\). Their geometric bound gives \({\mathbb P}(I_n>x n\log n)\le C e^{-c_3 x}\) for all \(x\ge0\) and all large \(n\), after adjusting absolute-in-\(x\) constants (depending on \(c\)). Therefore all positive moments converge. In particular the mean equivalent is \(n\log n\) times \(\kappa/b_c=e^{c^2/2}/(2\sqrt{2\pi}\,c)\), as claimed.
