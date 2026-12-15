# Prime-factor words: Kátai's pattern conjectures and an end-trimming coupling

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r537.md). This is not peer review or formal verification.

Research draft, 14 December 2026.

## 1. Questions and answers

The source is I. Kátai, [*Some old and new problems on arithmetical functions*, §§3.2–3.3, pp. 137–138](https://ac.inf.elte.hu/Vol_055_2023/133_55.pdf#page=5), Ann. Univ. Sci. Budapest. Sect. Comput. 55 (2023), 133–150, [DOI](https://doi.org/10.71352/ac.55.133). Distinguish two sampling rules:
* **I:** take a uniform integer \(2\le n\le x\). Order the prime factors of \(n(n+1)\), **with multiplicity**. Record 0 for a factor of \(n\), 1 for one of \(n+1\).
* **P:** take a uniform prime \(3<q\le x\). Order the **odd** prime factors of \((q-1)(q+1)\), again with multiplicity. Record 0 for \(q-1\), 1 for \(q+1\).

These give a word \(W\) of random length \(k\). The omission of finitely many inputs has no effect on the assertions below. Write \(L=\log\log x\), with natural logarithms, and fix a binary word \(w\) of length \(\ell\ge1\). Let \(K_w\) count its contiguous occurrences, overlaps included. Counting all starts or omitting the first, as in the printed \(j=1,\ldots,k-\ell\) convention for \(p_{j+1},\ldots,p_{j+\ell}\), differs by at most one.

Set \(p_w=2^{-\ell}\), and let \(b_j=1\) if the last \(\ell-j\) bits of \(w\) equal its first \(\ell-j\) bits and 0 otherwise. Put
\[
 v_w=p_w+2p_w\sum_{j=1}^{\ell-1}2^{-j}b_j-2(\ell-1)p_w^2 .
\]
For **both** sampling rules we prove
\[
 \mathbb E(K_w-2Lp_w)^2\sim 2v_w L,\qquad
 \frac{K_w-2Lp_w}{\sqrt{2v_w L}}\ \Longrightarrow\ \mathcal N(0,1).       \tag{1}
\]

* **Conjecture 2.** This gives (A) and (B) for each fixed pattern, with \(c=2^{2\ell+1}v_w\) and \(d=\sqrt c\). The \(\sqrt{\log\log n}\) in (B) instead of \(\sqrt L\) makes no difference in probability. The standardization must be allowed to depend on the word, not just its length: for \(00\) and \(01\) the constants \(c\) in (A) are respectively 12 and 4.
* **Conjecture 3.** With the natural word-probability centering \(2L/2^\ell\), (C) and the normal-limit reading of (D) hold with \(c=2v_w\), \(d=\sqrt c\). In (C), replacing the prime count by \(\operatorname{li} x\) as the averaging denominator is harmless. The [printed expressions](https://ac.inf.elte.hu/Vol_055_2023/133_55.pdf#page=6) instead have \(2^k\), with \(k\) the total number of odd prime factors counted with multiplicity; (D) also lacks a comparison sign before \(u\). With the **literal centering** \(2L/2^k\), (C) is false: the mean square is \(\sim 4p_w^2 L^2\), and the corresponding quotient by a fixed positive multiple of \(\sqrt L\) tends to \(+\infty\) in probability, not to a normal law.
* **Conjecture 4.** The uniformity of complete words in the stated central range, for given \(\Omega(n)=A,\ \Omega(n+1)=B\), is **false**. Here \(\Omega\) counts prime factors with multiplicity. We give a quantitative obstruction to the supremum assertion, not a conditional asymptotic for every individual pair \(A,B\).

The proof gives more than (1). The arithmetic word can be coupled to an independent-bit word of Poisson length, with all differences confined to prefixes and suffixes whose lengths have bounded moments of every fixed order. In particular, writing \(R_1\) for the longest run of ones, for integer \(h\) with \(h-\log_2 L=O(1)\) we have in both cases
\[
 \Pr(R_1<h)=\exp(-L\,2^{-h})+o(1).                                     \tag{2}
\]
The same holds for zeros.

For context, [De Koninck and Kátai, UDT 18 (2023), no. 2, 1–18](https://doi.org/10.2478/UDT-2023-0010), study normal numbers made by concatenation. We use the classical Kubilius approximation viewpoint; compare [Ford's shifted-prime model](https://arxiv.org/abs/2408.03803) and [Gorodetsky's general sieve model](https://arxiv.org/abs/2608.14190), with earlier references there. We give the needed simultaneous labelled approximation below, rather than infer independence of two factorizations from marginal models. The prime-distribution inputs are the classical Bombieri–Vinogradov theorem, Brun–Titchmarsh, Mertens' theorem and the prime number theorem.

## 2. Prefixes of the marked sieve

Ignore repetitions for now. At each prime \(5\le p\le x+1\) put a symbol \(*,0,1\) for absence or the side on which it occurs. Keep also a leading local variable: the residue of \(n\) modulo 12 in I, or of \(q\) modulo 3 in P. In the comparison process this variable is uniform on all 12 residues or respectively the two nonzero residues, independent of the symbols. The comparison symbols are independent over \(p\), with probabilities
\[
 \Pr(0)=\Pr(1)=\theta_p,\qquad
 \theta_p=1/p\quad\text{in I},\qquad \theta_p=1/(p-1)\quad\text{in P}.
\]
In either case put \(\kappa_p=2\theta_p\).

**Prefix estimate.** For \(u_0\le u\le\tfrac12\sqrt{\log x}\), \(Y=x^{1/u}\), the total variation distance on the leading variable and all symbols through \(Y\) is
\[
 \ll e^{-c u}+O_D((\log x)^{-D})                                       \tag{3}
\]
for absolute \(c>0,u_0\) and arbitrary fixed \(D>0\).

To see this, the data of the occupied primes through \(Y\) are a squarefree product \(d\) and its choices of sides. In the independent process \(d>x^{1/12}\) has probability \(O(e^{-u/12})\): with \(\alpha=1/\log Y\),
\[
 \mathbb E d^\alpha \le \exp\left(\sum_{5\le p\le Y}
               \kappa_p(p^\alpha-1)\right)\ll1
\]
since \(\sum_{p\le Y}(\log p)/p\ll\log Y\). We shall compare each exact configuration with \(d\le x^{1/12}\), summing absolute errors. The remaining arithmetic probability is then bounded by the independent tail plus this error.

Specify the leading variable and the sides for all \(p\mid d\). To impose absence on all remaining primes through \(Y\), use bands
\[
 I_j=(Y^{2^{-j-1}},Y^{2^{-j}}],\qquad j\ge0,
\]
restricted to remaining primes \(\ge5\). The \(\kappa_p\)-sum in each band is absolutely bounded by Mertens, even for the last nonempty band. Let \(D_j\) count hits there and put \(h_j=2\lfloor u(j+1)/1000\rfloor\), taking \(u_0\) large so \(h_j\ge2\). The even Bonferroni truncation \(U_j=\sum_{i=0}^{h_j}(-1)^i\binom{D_j}i\) dominates the no-hit indicator, and \(U_j-\binom{D_j}{h_j}\) is a lower bound. Thus the joint indicator is between
\[
 \prod_j U_j-\sum_j\binom{D_j}{h_j}\prod_{i\ne j}U_i
 \quad\text{and}\quad \prod_j U_j.                                     \tag{4}
\]
This follows by telescoping, using the nonnegative upper bounds. Products may be restricted to the finitely many nonempty bands.

In the independent model the no-hit probability on each band is bounded below by a positive absolute constant since \(\kappa_p\le1/2\). Moreover \(\mathbb E\binom{D_j}{h_j}\le C^{h_j}/h_j!\) with \(C\) absolute. Since the sum of these errors is \(O(e^{-cu})\), independence shows that the expectations of (4) differ from the exact probability by a relative \(O(e^{-cu})\): the product of the upper-bound ratios is at most \(\exp(O(\sum_j C^{h_j}/h_j!))\), and the subtracted sum has the same relative error bound. Multiplying by the probability of the specified leading data and \(d\)-hits, then summing over all small configurations, gives total error \(O(e^{-cu})\).

It remains to compare the two expanded polynomials arithmetically. Each monomial specifying hits on an extra product \(g\) expands by side choices. We have
\[
 m=dg\le x^{1/12} Y^{\sum_j2^{-j}h_j}\le x^{1/12+8/1000}<x^{1/8}.
\]
The constraints form **one** residue class modulo \(12m\) in I, or one reduced class modulo \(3m\) in P (at each \(p\) it is \(+1\) or \(-1\)). The independent main term is precisely the corresponding uniform mass. Across all expansions for fixed \(m\), the count with absolute coefficients is \(O(8^{\omega(m)})\), where \(\omega\) counts distinct prime factors: each prime is assigned to \(d\) or \(g\), its side is chosen, and the optional marked band in (4) costs at most \(1+\omega(m)\) possibilities. The finite initial variable costs a constant.

In I the summed errors are \(O(x^{-1}\sum_{m\le x^{1/8}}8^{\omega(m)})\). In P write
\[
 E(M)=\max_{(a,M)=1}\left|\pi(x;M,a)-\pi(x)/\varphi(M)\right|.
\]
The summed error is
\[
 \ll\frac{1}{\pi(x)}\sum_{m\le x^{1/8}}8^{\omega(m)}(1+E(3m))
 \ll_D(\log x)^{-D}.
\]
Indeed the unweighted \(E\)-sum is \(O_A(x(\log x)^{-A})\) for every \(A\) by Bombieri–Vinogradov at this level. Use Cauchy–Schwarz and
\[
 \sum_{m\le x^{1/8}}64^{\omega(m)}(1+E(3m))
 \ll x(\log x)^{O(1)}
\]
by trivial progression counting, \(1/\varphi(m)\ll(\log x)/m\), and
\(\sum_{m\le x}64^{\omega(m)}/m\le\prod_{p\le x}(1+64/(p-1))\ll(\log x)^{64}\).
This also covers the omission of the first two primes and more than suffices for I. The sandwich (4) now proves (3).

## 3. One coupling for the whole word

**Coupling lemma.** For either rule, on a common probability space there is a word \(Z\) of \(N\sim{\rm Poisson}(2L)\) independent fair bits (conditional on \(N\)) such that \(W\) and \(Z\) become identical by removing at most \(M\) letters from **each end of each word**, with \(\sup_{x\ge x_0}\mathbb E M^r<\infty\) for every fixed \(r>0\).

To couple the actual data (including the leading variable) and the comparison symbols, use their finite prefix tree. At each leaf match the minimum mass of the two laws. Working up the tree, at each node pair as much of the two residual masses in its descendants as possible. Only one side can then have a residual in that node. Thus the probability of agreement through **each** prefix is the sum of the minimum prefix masses, one minus its total variation distance. Sample the actual integer or prime conditionally given its data. This realizes (3) simultaneously for every indicated cutoff.

Independently across primes in the comparison marginal couple each hit indicator of mean \(\kappa_p\) to a Poisson count of that mean, with disagreement probability \(O(\kappa_p^2)\) by matching the probabilities at 0 and 1. The comparison hit's side is a fair coin independent of the counts; when both counts are one use that label for the Poisson point. Use independent fair labels for all other Poisson points. This can be implemented by a conditional kernel on the comparison data, preserving the preceding coupling. The concatenated Poisson labels in increasing prime order form an independent-bit word of Poisson mean
\(\lambda_x=\sum_{5\le p\le x+1}\kappa_p=2L+O(1)\).
One may append independent labels in an independent Poisson number of mean \(2L-\lambda_x\) if positive; if negative, split the Poisson total by independent binomial thinning at rate \(2L/\lambda_x\) and keep the **first** resulting number of labels. The removed suffix has Poisson length of bounded mean. In both cases we obtain \(Z\).

We record a bound to handle multiplicity. For an individual factor \(m=n,n+1\) or \(q-1,q+1\), let \(d(m)\) be the product of its full prime powers of exponent at least two. For any \(j\ge1\),
\[
 \Pr(d(m)>e^j)\ll e^{-j/4}+x^{-1/10} .                                 \tag{5}
\]
In fact \(\sum_{d\ {\rm squarefull}}d^{1/4}/\varphi(d)<\infty\) by the Euler product, since the local tail starts at exponent two. For \(d\le\sqrt x\) the probability \(d\mid m\) is \(O(1/\varphi(d))\) by trivial counting in I or Brun–Titchmarsh in the reduced class \(\pm1\bmod d\) in P. For larger \(d\le x+1\), trivial counting gives \(O((\log x)/d)\), proving (5) by the union bound.

Fix any integer \(u_0\le j\le\tfrac12\sqrt{\log x}\). Except with probability
\[
 O(e^{-c'j})+O_D((\log x)^{-D}),                                         \tag{6}
\]
the data through \(x^{1/j}\) match, both \(d(m)\)'s are at most \(e^j\), and no Poisson count differs from its comparison indicator at any prime above \(e^j\). This uses (3), (5), and \(\sum_{p>e^j}\kappa_p^2\ll e^{-j}\). In particular all arithmetic and Poisson labels in \((e^j,x^{1/j}]\) coincide in order, without repetitions of an individual prime. Here \(e^j<x^{1/j}\). With the same exceptional bound, the numbers of comparison hits and Poisson points through \(e^j\) are \(O(j)\), by their mean \(O(1+\log j)\) and the exponential moment bound at parameter 1. The arithmetic prefix has \(O(j)\) letters too: the primes 2 and 3 add at most two distinct factors and the extra multiplicity is at most \(2j/\log 2\) by (5). The arithmetic suffix above \(x^{1/j}\) has at most \(3j\) letters by the size of the product, and the Poisson suffix has mean \(O(1+\log j)\), so is \(O(j)\) outside an event of type (6). Changing the final Poisson mean affects only \(O(j)\) terminal letters with that same exceptional bound. If it shortens the common middle we shorten the partner's middle accordingly.

Take \(M\) to be the least possible common trimming bound. We have just proved \(\Pr(M>Cj)\) satisfies (6) throughout this range. For any fixed \(r\) summing these bounds controls the truncated \(r\)-th moment, taking \(D\) large. Beyond the last such \(j\), use Cauchy–Schwarz and \(M\le k+N\), where \(k=O(\log x)\) deterministically and \(N\) is Poisson, together with (6) at that last \(j\), taking \(D>2r+2\). This proves the lemma.

## 4. Fixed patterns and longest runs

Removing one terminal letter changes the count of all starts of a fixed word by at most one. Thus the arithmetic and Poisson pattern counts differ by a random variable bounded in every fixed moment, also allowing the first-start convention. For iid fair bits let \(I_i\) indicate a start of \(w\) at \(i\). For deterministic length \(m\), the variance of the count is \(m\gamma+O_\ell(1)\), where
\[
 \gamma=p_w(1-p_w)+2\sum_{j=1}^{\ell-1}(p_w 2^{-j}b_j-p_w^2),
\]
by independence at distances at least \(\ell\) and direct overlap counting otherwise. Hence \(\gamma\ge0\), and \(v_w=\gamma+p_w^2>0\). The count has mean \(m p_w+O_\ell(1)\). At Poisson length of mean \(2L\) the variance is therefore \(2Lv_w+o(L)\) by conditional variance (the bounded boundary term costs at most \(O_\ell(\sqrt L+1)\)); the mean differs from \(2Lp_w\) by \(O_\ell(1)\).

For the normal limit take the infinite bit string independent of \(N\). The sum of \(I_i-p_w\) through \(\lfloor 2L\rfloor\), divided by \(\sqrt{2L}\), converges to a centered normal of variance \(\gamma\). Indeed, partition into independent blocks of length \(\lfloor L^{1/4}\rfloor\) separated by \(\ell\) omitted indices. The omitted terms have variance \(o(L)\) by finite dependence, and the block sums obey the Lindeberg condition by boundedness at the block scale; if \(\gamma=0\), use the variance bound directly. Changing the endpoint to \((N-\ell+1)_+\) adds a centered error of second moment \(O_\ell(1+\mathbb E|N-2L|)=O_\ell(\sqrt L)\). The independent Poisson fluctuation \(p_w(N-2L)/\sqrt{2L}\) supplies the other variance \(p_w^2\) in the limit. This proves (1), including second moments by the preceding variance computation and the coupling. Since \(k/(2L)\to1\) in probability, \(2^{-k}\to0\) also in mean square; (1) gives the stated literal-centering conclusions for Conjecture 3.

For (2), in a fixed string length \(m\sim2L\) count starts of \(0\,1^h\), ignoring an initial run of probability \(2^{-h}\). Starts within distance \(h\) cannot coexist, and more separated starts are independent. Thus for each fixed \(j\ge1\) the factorial moment is
\[
 (m^j+O_j((h+1)m^{j-1}))\,2^{-j(h+1)}.
\]
Bonferroni truncation, or the Poisson factorial moment criterion along subsequences, gives no-hit probability \(\exp(-L2^{-h})+o(1)\). The same follows at random length \(N\) by concentration and monotonicity. To transfer it, first fix a trimming bound \(M\le B\). Apart from the event that \(Z\) is shorter than \(h+2B\), a discrepancy of run events requires at least \(h-B\) ones at one end of the common middle. Union bound in the ideal word over the at most \(B+1\) possible trim positions per end costs \(2(B+1)2^{-h+B}\), without conditioning on the random trims. Then let \(B\to\infty\).

## 5. Failure of uniformity at central letter counts

For I let
\[
 \mathcal C=\{\max(|\Omega(n)-L|,|\Omega(n+1)-L|)<c\sqrt L\}
\]
with **any fixed** \(c>0\), and let \(E\) be the event that the first two letters agree. Then
\[
 \Pr(\mathcal C)\to (2\Phi(c)-1)^2,\qquad
 \Pr(E\mid\mathcal C)\to3/4,                                            \tag{7}
\]
where \(\Phi\) is the standard normal distribution function. For the first assertion use the coupling lemma: the counts of the two marks in \(Z\) are independent Poisson variables of mean \(L\), with only \(O_{\Pr}(1)\) changes to get the actual counts.

For the second assertion fix \(Y_0\ge5\). Determine agreement of the two leading letters from the residue modulo 12 and the marked primes \(5\le p\le Y_0\), declaring failure if this information does not suffice. Indeed the first bit is the side of 2; if the even member is divisible by 4 the second bit is the same. Otherwise it is the side of the first occupied odd prime. For fixed \(Y_0\) the local data match the independent model with probability tending to one by (3) at \(u=\lfloor\tfrac12\sqrt{\log x}\rfloor\). In that model the residue modulo 4 is independent of the odd-prime data, by CRT also for 3. The first occupied odd prime, when one occurs, has a fair label. Moreover the local model data are independent of the Poisson marks above \(Y_0\) **before** adjustment of \(\lambda_x\), by the construction in §3. These latter mark counts, centered at \(L\) and scaled by \(\sqrt L\), again tend to independent standard normals, and differ from the normalized arithmetic counts by \(o_{\Pr}(1)\) after scaling, since the adjustment and the low-prime counts are tight. Boundary probabilities of the Gaussian box vanish. This proves asymptotic independence of the local event and the box. The limiting probability of no occupied odd prime through \(Y_0\) is \(\prod_{3\le p\le Y_0}(1-2/p)\to0\), so (7) follows from \(1/2+(1/2)(1/2)=3/4\).

For any individual fiber with \(\Omega(n)=A,\Omega(n+1)=B\) in this box, a uniform word with \(A\) zeros and \(B\) ones has agreement probability
\[
 \frac{A(A-1)+B(B-1)}{(A+B)(A+B-1)}=\frac12+o(1)
\]
uniformly. The supremum of the word-count ratio errors in Conjecture 4 tending to zero would force this same agreement probability up to \(o(1)\) in every populated such fiber. A zero-count word in a populated fiber already violates uniformity by taking it as numerator. Averaging the fiber probabilities with the **actual** fiber weights contradicts (7). In fact for every large \(x\) some populated central fiber has total variation distance at least \(1/4-o(1)\) from uniform on its prescribed words. This does not assert failure in every single fiber.
