# Van der Laan's work/repair conjecture: the nine-period policy is globally optimal

Proposed proof, not externally refereed. Dinard van der Laan's [2011 article, *Probability in the Engineering and Informational Sciences* 25, 307–342](https://doi.org/10.1017/S0269964811000039) states in its published abstract the conjecture that the infinite repetition of \((d^1,d^1,d^2,d^1,d^2,d^1,d^2,d^1,d^2)\) is optimal among the restricted Markov policies in an example. His preceding [Tinbergen Discussion Paper 10-036/4](https://papers.tinbergen.nl/10036.pdf#page=13) specifies the work/repair model in Example 7 (printed p. 11), and [Example 39 and §7.1](https://papers.tinbergen.nl/10036.pdf#page=42) explicitly identify the same word and approximate reward \(0.3435\), conditional on unproved optimal threshold and frequency selection steps. We prove the exact conjecture by optimizing directly over all action words, without a threshold assumption. The formula gives the optimum at every limiting frequency and for every pair of nontrivial work/repair transition parameters. Earlier regular decision-sequence methods, including Altman–Gaujal–Hordijk's [2003 book](https://doi.org/10.1007/b93837), are background; the mechanical sequences and passage between regularity and balance are not claimed new. I did not find this fixed-frequency reward formula or the nine-period optimality proof in targeted later searches.

## 1. Model and theorem

Let \(x\in[0,1]\) be the probability that the machine is good at the start of an epoch. Work \(W=d^1\) pays expected reward \(x\) and sends \(x\) to \(a x\). Repair \(R=d^2\) pays zero and sends \(x\) to \(b x+1-b\). Assume \(0<a,b<1\). In Example 7, \(a=4/5\), \(b=7/10\): work never cures a bad machine and leaves a good machine good with probability \(4/5\); repair preserves good state and cures bad state with probability \(3/10\). An open-loop word chooses between these two fixed actions without observations of the machine state. We allow arbitrary infinite action words, with no frequency hypothesis for the unrestricted upper bound. If randomized, the action plan uses randomization independent of the machine's transition draws; conditioning on the entire plan gives the same bounds.

Write \(m\) for the work-to-repair ratio, so the work frequency is \(m/(1+m)\). Let \(\ell_a(s)\), \(s\ge0\), be the continuous piecewise-linear interpolant of \(a^j\) at the nonnegative integers. Define
\[
N(m)=1-(1-b)\sum_{j\ge1}b^{j-1}\ell_a(jm),\qquad
G(m)=\frac{1-b}{1-a}\frac{N(m)}{1+m}.
\tag{1}
\]
For every finite \(m\ge0\), the optimal limiting expected average reward among words with that limiting ratio is exactly \(G(m)\); more precisely every such word has limsup average at most \(G(m)\), and one attains the limit. At infinite ratio the bound and optimum are \(G(\infty)=0\). Without prescribed frequency the optimum is \(\max_{m\ge0}G(m)\), attained by a mechanical schedule defined below. There is exactly one maximizing ratio. For \(m>0\) it is characterized by
\[
(1+m)N'_-(m)\ \ge\ N(m)\ \ge\ (1+m)N'_+(m).
\tag{2}
\]
For \(a=4/5,b=7/10\), both inequalities at \(m=5/4\) are strict, and the exact optimal expected average is
\[
\boxed{\displaystyle \frac{1854185}{5398383}=0.3434704429\ldots .}
\]
The nine-period word \(WWRWRWRWR\) attains it. Every optimal periodic word in this example is a repetition of this word up to cyclic shift. These statements hold for every initial \(x\), with the same bound on limsup, and both the maximizing ratio and optimal period persist for all \((a,b)\) in an open neighborhood of \((4/5,7/10)\).

## 2. Compressing a word at repairs

First take a periodic word containing \(K>0\) repairs, and its unique periodic probability trajectory (the whole-period map is a strict affine contraction). Label consecutive repairs cyclically by \(i\in\mathbb Z/K\mathbb Z\); let \(y_i\) be the good probability just before the \(i\)-th repair and \(k_i\ge0\) the number of subsequent works before the next repair. With \(\tilde y_i=b y_i+1-b\), we have
\[
y_{i+1}=a^{k_i}\tilde y_i,\qquad
\text{reward between repairs }i,i+1=\frac{\tilde y_i-y_{i+1}}{1-a}.
\tag{3}
\]
The formula includes \(k_i=0\). Thus if bars denote averages over the \(K\) repair indices, the period's reward per epoch is
\[
\frac{1-b}{1-a}\cdot \frac{1-\bar y}{1+\bar k}.
\tag{4}
\]
Iterating the first relation in (3) backward on the periodic extension gives the absolutely convergent expansion
\[
y_i=(1-b)\sum_{j\ge1}b^{j-1}a^{k_{i-j}+\cdots+k_{i-1}}.
\tag{5}
\]
In fact the omitted term after \(j\) recursions is bounded by \(b^j\). For each \(j\) the cyclic average of the integer \(S_{i,j}=k_{i-j}+\cdots+k_{i-1}\) is \(j\bar k\), including \(j>K\). Because \(\ell_a\) is convex and agrees with \(a^s\) at integers, Jensen gives
\[
\overline{a^{S_{i,j}}}\ \ge\ \ell_a(j\bar k).
\tag{6}
\]
Equations (4)–(6) give the period upper bound \(G(\bar k)\), simultaneously at all frequencies. Since all weights in (5) are positive and \(\ell_a\) has a genuine slope change at each positive integer, equality for a periodic word holds if and only if each cyclic consecutive \(j\)-block has work-gap sum in \(\{\lfloor j\bar k\rfloor,\lceil j\bar k\rceil\}\), for every \(j\). For integer \(j\bar k\), this means that exact sum; the supporting line with slope strictly between adjacent slopes gives the necessity. At mean zero all \(k_i=0\).

For a finite prefix of length \(n\) of an arbitrary word, repeat that prefix periodically, and compare its first copy from the actual initial \(x\) to the same copy started in the unique period state. Each step contracts absolute probability differences by at most \(c=\max(a,b)<1\); the one-step reward difference is at most the current difference. The total error is at most \(1/(1-c)\), independently of the word and \(n\). The periodic comparison applies with \(m\) equal to the prefix work-to-repair ratio. A prefix without repairs gives the all-work periodic comparator of value zero, and similarly an all-repair word gives zero. This proves the unrestricted limsup upper bound and, by continuity of \(G\) on the extended ratio space, the fixed-frequency one. For randomized open-loop choices, the same finite-prefix inequality holds conditional on the plan, hence averaging gives the unrestricted bound. If its ratio converges almost surely to a fixed \(m\), bounded convergence gives the fixed-frequency bound as well.

To attain \(G(m)\), take successive work gaps
\[
k_i=\lfloor(i+1)m+\varphi\rfloor-\lfloor im+\varphi\rfloor,\qquad i\in\mathbb Z,
\tag{7}
\]
for any real phase \(\varphi\). Starting at repair index zero, use the schedule \(R W^{k_0}R W^{k_1}R W^{k_2}\cdots\). Every length-\(j\) sum is one of the adjacent integers around \(jm\); for fixed \(j\) its average over the first \(K\) ending indices tends to \(jm\), by telescoping the floors (or by averaging the \(j\) translated gap averages). Therefore its average \(a^{S_{i,j}}\) tends to \(\ell_a(jm)\), since that function is affine between these two values. For the actual one-sided initial condition the error in applying (5) at index \(i\) is at most \(b^i\), where the two-sided prescribed gaps define the full comparison sum. The omitted tail of (5) after \(j=J\) is at most \(b^J\) uniformly in \(i\), which permits passage through the geometric series. Formula (3) summed to a whole number of repair intervals differs from (4) only by the endpoint term \((y_0-y_K)/(K(1-a))\) before dividing by average interval length. Incomplete final intervals have bounded length for fixed \(m\) by (7), and the ratio of works to repairs is \(m\). This proves attainment for all finite \(m\); at \(m=\infty\) choose all work. In particular for rational \(m=p/q\) the gaps are \(q\)-periodic.

## 3. Finding the maximizing ratio exactly

The series in (1) converges uniformly; its right and left derivatives on \(m>0\) can be taken termwise, because \(\ell_a\) has Lipschitz constant \(1-a\) and \(\sum j b^{j-1}<\infty\). The function \(N\) is increasing, bounded and strictly concave: every open subinterval of positive arguments contains an interior slope change of some \(-\ell_a(jm)\), and all coefficients are positive. We have \(N(0)=0\), \(N(m)>0\) for \(m>0\), and \(G(m)\to0\) as \(m\to\infty\). The maximum is therefore attained at some finite \(m>0\). If \(m_0\) satisfies (2), the affine line
\[
N(m_0)+\frac{N(m_0)}{1+m_0}(m-m_0)=\frac{N(m_0)}{1+m_0}(1+m)
\]
supports \(N\) from above. This proves global optimality. Conversely (2) is the necessary one-sided derivative condition at any interior maximum. Strict concavity makes the supporting upper bound strict at every other \(m\), so the maximizer is unique.

For the original parameters and \(m_0=5/4\), group \(j=4k+r\), \(r=1,2,3,4\), \(k\ge0\). Put \(t=a^5 b^4\), \(h_r=\lfloor5r/4\rfloor\), \(\theta_r=5r/4-h_r\), \(c_r=b^{r-1}a^{h_r}\). The following expressions use only two geometric sums:
\[
\begin{aligned}
S&=\sum_{j\ge1}b^{j-1}\ell_a(jm_0)
  =\frac{\sum_{r=1}^4c_r(1-(1-a)\theta_r)}{1-t},\\
D_+&=\sum_{r=1}^4 c_r\left(\frac r{1-t}+\frac{4t}{(1-t)^2}\right),\\
D_-&=D_+ +(a^{-1}-1)c_4\left(\frac4{1-t}+\frac{4t}{(1-t)^2}\right),\qquad
N'_\pm(m_0)=(1-b)(1-a)D_\pm.
\end{aligned}
\]
Indeed the only extra left derivative is when \(4\mid j\), where the integer-power factor is \(a^{jm_0-1}\) instead of \(a^{jm_0}\). Substitution at \(a=4/5,b=7/10\) gives
\[
\begin{split}
S&=\frac{2907895}{1799461},\qquad N(m_0)=\frac{1854185}{3598922},\\
(1+m_0)N'_-(m_0)-N(m_0)&=\frac{25858688645}{3238059890521}>0,\\
(1+m_0)N'_+(m_0)-N(m_0)&=-\frac{32022561355}{3238059890521}<0 .
\end{split}
\]
Thus \(m_0\) uniquely maximizes \(G\), whose value is the boxed fraction. Both strict signs persist by continuity in \((a,b)\), using the displayed finite expressions. The gaps in (7) for \(m_0\) are one \(2\) and three \(1\)'s per four repairs, yielding the conjectured action word. Conversely an optimal periodic word must have this ratio and attain equality in (6). Taking \(j=1\) restricts its gaps to \(1,2\), and taking \(j=4\) forces every four consecutive gaps to sum to \(5\). Subtracting neighboring four-gap sums gives \(k_{i+4}=k_i\), with exactly one \(2\) per four, proving the claimed periodic uniqueness. No claim of uniqueness over all infinite words is made: for example finite changes leave the limiting average unaffected.
