# An upper bound \(X/\sqrt{\log X}\) for sums of two palindromes

**Theorem.** Fix an integer base \(g\ge2\). The number \(A_g(X)\) of positive integers at most \(X\) representable as a sum of two positive base-\(g\) palindromes satisfies
\[
 A_g(X)\ll_g \frac{X}{\sqrt{\log X}}
\]
for all sufficiently large \(X\).

[Dmitrii Zakharov, *Most integers are not a sum of two palindromes*, Theorem 1, equations (4)–(6), and final paragraph](https://doi.org/10.1017/S0305004124000276), [author PDF](https://arxiv.org/pdf/2402.10808), proves zero density and notes that the proof gives a logarithmic exponent \(1/4-\varepsilon\). His palindrome-preserving local switch is the point of departure here. It can be used without fixing the untouched digits in the second palindrome; sampling alternate renewal gaps instead of preassigned blocks also removes a factor equal to the switch length. Together these yield the displayed exponent \(1/2\) without a \(\log\log X\) loss. The previous density question is due to Cilleruelo–Luca–Baxter and is also Green Problem 95; this is a sharpening of Zakharov's solution, not another solution to the density question. The companion lower bound is \(\gg_g X/\log X\), so we do not assert a sharp logarithmic exponent. Targeted priority searches did not locate the improved upper bound.

## 1. A switch with two tests on the second palindrome

Let \(\mathcal P_n\) denote the positive palindromes of exactly \(n\) digits, and let \(p\in\mathcal P_n,\ q\in\mathcal P_m\), \(n\ge m\), with \(d=n-m\). Number the digits from the least significant position \(0\). Start the switch at a position \(i\ge1\) with \(i+d+1\le L:=\lfloor m/2\rfloor-1\). In particular all changed positions and their reflections are distinct in each respective palindrome and avoid the leading/trailing digits.

Suppose the digits in \(p\) at positions \(i,i+d+1\) are both nonzero, and the \(d\) intervening digits are zero. Suppose also that the two digits of \(q\) at positions \(i,i+1\) are at most \(g-2\); nothing is demanded of the other digits in the corresponding block of \(q\). Decrease the two endpoint digits of \(p\) by 1 and change every intervening digit to \(g-1\). Increase the two indicated digits of \(q\) by 1. Make all the corresponding reflected edits. This gives genuine palindromes of the same respective lengths.

As a digit-register difference, in the low block of width \(d+2\) the change for \(p\) is
\[
 \Delta=-1-g^{d+1}+(g-1)\sum_{r=1}^d g^r=-(g+1),
\]
and for \(q\) it is \(g+1\). The coefficient vector for \(p\) is palindromic, so its reflected register again has difference \(\Delta\), shifted to start at \(n-1-(i+d+1)\). The reflected \(q\) register starts at \(m-1-(i+d+1)\), with its two positive edits at offsets \(d,d+1\), giving register difference \(g^d(g+1)\). Since \(m+d=n\), the two high-register numerical changes cancel too. This reasoning is about the integers themselves and does not assume anything about the carries of their sum. It includes \(d=0\) with an empty middle.

If \(J\) such switches have disjoint low \(p\)-blocks and disjoint low \(q\)-edits, and all lie within \(1,\ldots,L\), each subset of them can be performed independently. All \(2^J\) results are distinct ordered pairs with the same sum: their \(p\)-registers differ exactly at the switches chosen in one subset and not the other. The reflected registers never intersect the corresponding lower half.

## 2. Many independently marked gaps

Draw \(p,q\) uniformly and independently from their respective sets. Their digits at positions \(1,\ldots,L\) are independent uniform digits, across both words and all those positions. Extend each of these two lower-half sequences artificially to an independent infinite i.i.d. digit sequence, retaining the real digits within this range. Put \(\pi=(g-1)/g\). For the extended \(p\) word let \(T_0<T_1<\cdots\) be its successive nonzero positions, starting from position 1. The numbers \(T_{j+1}-T_j-1\) of intervening zero digits are i.i.d. geometric, with probability \(\pi g^{-d}\) of being exactly \(d\).

Inspect the alternate gaps \([T_{2j},T_{2j+1}]\), \(j=0,\ldots,K-1\), with \(K=\lfloor\pi L/4\rfloor\) for \(L\) sufficiently large. At every inspected gap, whether or not it has length \(d\) in zero digits, also inspect the two \(q\) digits at \(T_{2j}\) and \(T_{2j}+1\). These pairs of positions are disjoint because \(T_{2j+2}\ge T_{2j}+2\). Conditional on the entire extended \(p\) word, the tests that both such digits are at most \(g-2\) are independent Bernoulli\((\pi^2)\), with conditional joint law not depending on the \(p\) word. Hence, without conditioning, the count \(J\) of inspected gaps that have exactly \(d\) zeros and pass their \(q\) mark is binomial with mean
\[
 \mu=K\pi^3 g^{-d}\asymp_g m g^{-d}.
\]
The first \(2K\) nonzero positions all lie in \(1,\ldots,L\) unless a \(\operatorname{Bin}(L,\pi)\) variable is below \(2K\le \pi L/2\), of probability at most \(e^{-c_g L}\). We do not condition the binomial law of \(J\) on this event. Instead a union bound and Chernoff give that all inspected gaps fit and \(J\ge\mu/2\) except with probability at most \(e^{-c_g L}+e^{-\mu/8}\). On the good event actual lower registers suffice, each good pair supplies a fiber of size at least \(2^{\mu/2}\), and distinct gap blocks are disjoint.

Call a sum good if it has at least one good pair. Such sums are at most \(|\mathcal P_n||\mathcal P_m|2^{-\mu/2}\), since their full fibers in the same length pair are disjoint. The others are at most the number of bad pairs, bounded by the exceptional probability times \(|\mathcal P_n||\mathcal P_m|\). The artificial extensions do not affect whether a pair is good: when the first \(2K\) nonzero positions fit, the gaps and the \(q\) edits determining goodness all lie in the real digits. Thus, after adjusting constants for bounded \(m\),
\[
 |\mathcal P_n+\mathcal P_m|\le C_g |\mathcal P_n||\mathcal P_m|
 \exp(-c_g m g^{-(n-m)})
 \qquad(n\ge m\ge1).
 \tag{1}
\]

## 3. Sum over lengths

Use \(|\mathcal P_\ell|\le g^{(\ell+1)/2}\) and first sum at fixed \(n\). The terms with \(m<n/2\) have total \(O_g(g^{3n/4})\) by the geometric series. For \(m\ge n/2\), (1) yields a total at most a constant times
\[
 g^n\sum_{d\ge0}g^{-d/2}e^{-c_g n g^{-d}}\ \ll_g\ \frac{g^n}{\sqrt n}.
\]
Indeed, after multiplication by \(\sqrt n\), the summands are \(x^{1/2}e^{-c_g x}\) on the geometric sequence \(x=ng^{-d}\). Their sum is uniformly bounded, by geometric summation for \(x\le1\) and exponential decay on geometric bins for \(x>1\). All summands in a representation below \(X\) have length at most \(N=1+\lfloor\log_g X\rfloor\). Summing over \(n\le N\) gives \(O_g(g^N/\sqrt N)=O_g(X/\sqrt{\log X})\), as claimed.
