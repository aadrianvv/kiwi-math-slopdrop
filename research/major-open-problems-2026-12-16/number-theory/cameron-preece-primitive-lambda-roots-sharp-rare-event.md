# The sharp rarity of the Cameron–Preece primitive-\(\lambda\)-root equality

Let \(F(n)\) count the units modulo \(n\) of maximal possible order, and let \(R(x)=\#\{n\le x:F(n)=\varphi(\varphi(n))\}\). With \(\log_j\) the \(j\)-fold iterated natural logarithm,
\[
 \boxed{\displaystyle \log\frac{x}{R(x)}
       \sim \frac{\log_2 x\,\log_4 x}{\log_3 x}.}                       \tag{1}
\]
The question posed in [Cameron–Preece, BCC19.9 (2003), PDF p.6](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/bccp19.pdf#page=6) concerns the existence and value of the natural density. That question is already answered: [Müller–Schlage-Puchta, *Acta Arithmetica* 115 (2004), Theorem 2](https://www.impan.pl/shop/en/publication/transaction/download/product/83682#page=2) prove \(R(x)\ll_A x/(\log_2 x)^A\) for every fixed \(A\), in particular density zero. The new assertion is the matching sharp logarithmic count, not the original density-zero conclusion or a sharp multiplicative equivalent for \(R(x)\). Targeted searches for later bounds on this exact equality (as opposed to other distributions of primitive \(\lambda\)-roots) and direct repository searches found no matching rate.

## 1. Criterion and two prime estimates

By the unit-group decomposition (or [equation (1) of Müller–Schlage-Puchta](https://www.impan.pl/shop/en/publication/transaction/download/product/83682#page=1)), equality holds exactly when for every prime \(r\) dividing \(\varphi(n)\), the highest \(r\)-power occurring in the cyclic factors of the unit group occurs in exactly one factor. Indeed if it occurs in \(m_r\) factors, the \(r\)-part of a uniform unit has maximal possible order with probability \(1-r^{-m_r}\), independently for different \(r\). The totient ratio uses \(1-r^{-1}\) instead. For odd \(p\) the factor from \(p^e\Vert n\) is cyclic of order \(p^{e-1}(p-1)\); the factor for \(2^e\), \(e\ge3\), is \(C_2\times C_{2^{e-2}}\).

Put \(L=\log_2 x,\ M=\log L,\ J=\log M,\ H=LJ/M,\ y=x^{1/L^2}\). Constants below are absolute except for fixed \(\epsilon\) in the upper bound. Two standard prime estimates, whose precise ranges are useful, are
\[
 \sum_{\substack{p\le X\\p\equiv1\ (a)}}p^{-1}
       \ll \frac{1+\log_2 X}{\varphi(a)}\quad(X\ge3,\ a\ge2), \qquad
 \sum_{\substack{p\le y\\p\equiv1\ (a)}}p^{-1}
       =(1+o(1))\frac{L}{\varphi(a)}
       \quad(2\le a\le L^2),                                          \tag{2}
\]
uniformly in the displayed ranges. For the first, below \(2a\) there is at most one candidate; above \(2a\), partial summation of Brun–Titchmarsh integrates \(dt/[t\log(t/a)]\). If \(a\ge X\) the sum is empty. For the second, use that bound up to \(y_0=\exp((\log y)^{1/\sqrt M})\), a contribution \(O(L/(\sqrt M\varphi(a)))\), and apply Siegel–Walfisz above \(y_0\). The main integral is \((\log_2 y-\log_2 y_0)/\varphi(a)\) and the summed error is negligible uniformly since \(a\le L^2\). The usual prime reciprocal estimate \(\sum_{r\le v,\ r\ {\rm prime}}(r-1)^{-1}=\log_2 v+c+O(1/\log v)\) (omitting \(r=2\) if desired) follows by partial summation of the prime number theorem with a classical remainder. We also use \(\sum_{r>v,\ r\ {\rm prime}}(r-1)^{-2}\ll1/(v\log v)\) and the Mertens product estimate \(\prod_{p\le y}(1+1/p)\asymp\log y\).

## 2. Upper count: exceptional high powers do not repair the main band

Fix \(0<\epsilon<1\), and use the prime index set \(I=\{r:L/M^{1-\epsilon}\le r\le L\}\). If a qualifying \(n\) has two distinct prime divisors \(p\equiv1\bmod r\), then there must be a higher \(r\)-power to avoid a tied maximum: some \(p\mid n\) has \(p\equiv1\bmod r^2\), or \(r^3\mid n\). Call such an index rescued whenever either of these latter conditions holds, even if it did not need repair.

Let \(n\) be uniform over positive integers up to \(x\), \(u=\sqrt L\), and set \(X_1(n)=\sum_{p\mid n}\#\{r\in I:r^2\mid p-1\}\), \(X_2(n)=\sum_{r\in I}\mathbf1_{r^3\mid n}\). The number of rescued indices is at most \(X_1+X_2\). Expanding a product with nonnegative factors and using \(\Pr(b\mid n)\le1/b\) gives
\[
 \log\mathbb E u^{X_1}
 \le\sum_{p\le x}\frac{u^{\#\{r\in I:r^2\mid p-1\}}-1}{p}
 \ll L\left[\prod_{r\in I}\left(1+\frac{u-1}{\varphi(r^2)}\right)-1\right]
 =o(H).
\]
The middle bound expands the product over index subsets, applies (2) to the product modulus \(\prod r^2\), and uses the multiplicativity of \(\varphi\) on these coprime factors. For the last step the sum of the \(1/\varphi(r^2)\)'s is \(O(M^{1-\epsilon}/L)\), even summing over all integers in the range. Thus the product minus one is \(O(u M^{1-\epsilon}/L)\). Likewise \(\log\mathbb E u^{X_2}\le(u-1)\sum_{r\in I}r^{-3}=o(H)\). Markov's inequality and \(\log u=M/2\) show that more than \(\kappa=\lceil12H/M\rceil\) rescued indices has probability at most \(2\exp(-3H+o(H))\).

For any candidate set \(T\subset I\) of at most \(\kappa\) rescued indices, write \(\mathcal P_T\) for the primes \(p\le y\) with \(p\equiv1\bmod r\) for at least one \(r\in I\setminus T\). Its harmonic sum satisfies, uniformly in \(T\),
\[
 \mu_T=\sum_{p\in\mathcal P_T}p^{-1}\ge(1-\epsilon-o(1))H.            \tag{3}
\]
Indeed the sum over individual \(r\)'s in \(I\) is \((1-\epsilon+o(1))H\) by (2) and the prime reciprocal estimate; removing \(T\) loses \(O(\kappa M^{1-\epsilon})=o(H)\). The sum of pairwise overlaps is at most \(O(L(\sum_{r\in I}(r-1)^{-1})^2)=o(H)\) by the uniform bound of (2) with modulus \(rr'\). A qualifying integer with actual rescue set \(T\) has at most \(|I|\) distinct divisors from \(\mathcal P_T\): every such divisor can be assigned to an unrescued index that it marks, and each unrescued index has at most one such divisor. Here \(|I|\ll L/M=o(H)\).

For clarity, the transfer from these harmonic means to the required exponentially small probability can be done by elementary truncated inclusion–exclusion. For \(\mathcal P\subseteq\{p\le y\}\), \(N=\#\{p\in\mathcal P:p\mid n\}\), and \(0<v<1\), the product for \(\mathbb E v^N\) has factors \(1-(1-v)\mathbf1_{p\mid n}\). Truncate inclusion–exclusion at the largest even integer at most \(L^2/4\), obtaining an upper bound. Replacing each joint divisibility probability by \(\prod p^{-1}\) costs \(O((L^2+1)y^{L^2/4}/x)\); the truncated independent sum differs from its full product by at most the first omitted elementary symmetric term, bounded by \((CL)^{\lfloor L^2/4\rfloor-O(1)}/(\lfloor L^2/4\rfloor-O(1))!\). Both errors are \(o(e^{-10H})\), uniformly in \(\mathcal P,v\), using \(\sum_{p\le y}p^{-1}\ll L\). Hence
\[
 \mathbb E v^N\le\exp\left[-(1-v)\sum_{p\in\mathcal P}p^{-1}\right]+o(e^{-10H}).
\]
Use \(v=1/J\) for all large \(x\). The factor \(v^{-|I|}\) in the Markov bound for \(N\le|I|\) is \(e^{o(H)}\). There are at most \(2^{|I|}=e^{o(H)}\) candidate sets \(T\). Combining with (3) and the rescue tail gives \(R(x)/x\le \exp(-(1-\epsilon-o(1))H)\). Let \(\epsilon\downarrow0\) after \(x\to\infty\).

## 3. Lower count: enforce small-prime anchors, then append one large prime

Put \(Q=L/M\), \(U=LJ\). For every prime \(r\le Q\) choose \(a_r=\lceil3M/\log r\rceil\); thus \(r^{a_r}\ge L^3\). Let \(A\) contain \(r^{a_r+1}\) for every odd \(r\le Q\), and \(2^{a_2+2}\) for \(r=2\), with no other prime factors. Then \(\log A=O(Q)=o(H)\). The factor from \(r\)'s own prime power in \(A\) supplies a unique order-\(r^{a_r}\) part as long as no further \(p\equiv1\bmod r^{a_r}\) is used: no other anchor prime \(s\) has \(s-1\ge L^3\), and the secondary cyclic factor of the 2-part has order 2.

Allow small primes \(p\le y\) only if \(p>Q\), \(p\not\equiv1\bmod r^{a_r}\) for every \(r\le Q\), and \(p\not\equiv1\bmod r\) for every prime \(Q<r\le U\). For squarefree products \(m\) of these allowed primes use the probability proportional to \(1/m\), the product model with independent inclusion probabilities \(1/(p+1)\). Its normalization \(Z_0=\prod_{p\ {\rm allowed}}(1+1/p)\) satisfies
\[
 Z_0\ge c\log y\ \exp(-(1+o(1))H).
\]
In fact deleting \(p\le Q\) costs \(O(\log_2 Q)=o(H)\) in the logarithm; rejecting the anchor progressions costs \(O(L\sum_{r\le Q}\varphi(r^{a_r})^{-1})=o(1)\) by (2); and for the middle progressions the sum of their harmonic masses is at most \((1+o(1))L(\log_2 U-\log_2 Q+O(1/\log Q))=(1+o(1))H\).

Impose the decreasing event \(\mathcal D\) that for each prime \(r>U\), at most one prime factor of \(m\) is \(1\bmod r\). For each \(r\) the failure probability is at most \(C L^2/(r-1)^2\) by the first estimate in (2) and independent pairs. All these probabilities are \(o(1)\), and their sum is \(O(L^2/(U\log U))=o(H)\); only finitely many are nonzero. Harris positive association for decreasing events therefore gives \(\Pr(\mathcal D)\ge e^{-o(H)}\). Write
\[
 S(m)=\sum_{\substack{r>U,\ r\ {\rm prime}\\r\mid p-1\text{ for some }p\mid m}}\frac{1}{r-1}.
\]
The two increasing functions \(S(m)\) and \(\log m\) have unconditional expectations respectively \(O(L/(U\log U))=o(1)\) and \(O(\log y)\), by (2) and ordinary weighted prime summation. Conditioning on the decreasing event \(\mathcal D\) cannot increase either expectation, again by Harris. Thus all but \(o(1)\) of that conditional mass has \(Am\le x^{1/3}\) and \(S(m)\le1/100\), by Markov's inequality (one can require \(m\le x^{1/4}\)). Let \(\mathcal G\) be the resulting set of products; it has harmonic mass at least \(\log y\,e^{-(1+o(1))H}\), with a constant absorbed in the error.

For each \(m\in\mathcal G\) take one prime \(P\in[x/(2Am),x/(Am)]\), avoiding \(P\equiv1\bmod r^{a_r}\) at the small anchors, and avoiding \(P\equiv1\bmod r\) at all primes counted in \(S(m)\). Uniformly for \(X=x/(Am)\ge x^{2/3}\), the prime number theorem gives at least \(X/(3\log x)\) primes in \([X/2,X]\) for all large \(x\). Each forbidden modulus is at most \(y\): the large indices divide some \(p-1\) with \(p\le y\), and the anchor powers are at most \(QL^3\). Brun–Titchmarsh bounds the total excluded primes by
\[
  \frac{4X}{\log x}\left(S(m)+\sum_{r\le Q}\varphi(r^{a_r})^{-1}\right).
\]
This leaves \(\gg X/\log x\) choices. Each resulting \(n=AmP\) qualifies. For \(r\le Q\) the own-prime anchor is unique at its maximal power. For \(Q<r\le U\) the prime \(P\) is the only possible source, and for \(r>U\) there is at most one source by \(\mathcal D\) and the exclusions on \(P\). In the last two cases \(mP\) is squarefree and coprime to \(A\), so no additional \(r\)-power arises from exponentiation of its own prime. Distinct pairs \((m,P)\) give distinct integers, since \(P\) is their unique prime factor above \(y\). Consequently
\[
 R(x)\gg \frac{x}{A\log x}\sum_{m\in\mathcal G}\frac1m
       \ge x\,\exp(-(1+o(1))H),
\]
as \(\log y/\log x=L^{-2}\) and \(\log A=o(H)\). Together with §2 this proves (1).
