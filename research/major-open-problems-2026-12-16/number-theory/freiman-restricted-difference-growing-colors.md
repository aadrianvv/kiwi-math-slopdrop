# Logarithmically sharp deficit for a growing number of allowed sums

In the setting of [Freiman's restricted sum/difference question in Croot–Lev, §4.10](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=16), write \(M_k(n)\) for the maximum difference-set size over \(|A|=n\), \(G\subseteq A\times A\), \(|A+_G A|=k\). Write \(M_k^{\rm top}(n)\) for the analogue taking all pairs with the \(k\) most represented sums of \(A\), as in [Freiman–Stanchescu 2007, §4.2](https://www.math.tau.ac.il/~grisha/kakeya-type-5-12-06.pdf#page=17). This is a companion to the fixed-\(k\) sharp-power proof, not a second standalone result.

**Theorem.** If \(k=k(n)\to\infty\) and \(\log k\,\log\log k=o(\log n)\), then for either \(M=M_k(n)\) or \(M=M_k^{\rm top}(n)\),
\[
 \log\!\left(\frac{kn-M}{kn}\right)
 =-(\log2+o(1))\frac{\log n}{\log k}.
 \tag{1}
\]
This is a logarithmic equivalence for the *relative deficit*, not a relative asymptotic for the deficit itself. Its proof uses the following uniform estimates: for \(k\ge3\), \(q=\lceil k/2\rceil\), \(r=\lceil\log_2k\rceil\), and \(n^{1/r}\ge6\),
\[
 \frac1{32}(2n)^{-\log2/\log q}
 \ \le\ \frac{kn-M}{kn}
 \ \le\ 3r\,n^{-1/r}.
 \tag{2}
\]
The lower bound does not need the hypothesis \(n^{1/r}\ge6\), whenever the relevant extremum is defined. Neither inequality presumes an asymptotic jointly for larger \(k\).

## 1. Disjoint colors and radix-two words

As in the fixed-color proof, enlarge \(G\) to all pairs with sums in \(S=\{s_1,\ldots,s_k\}\); this can only reduce the deficit. Set \(A_i=A\cap(s_i-A)\), \(D_i=\{2a-s_i:a\in A_i\}\). Assign each element of \(\bigcup_iD_i\) to exactly one \(i\) to obtain disjoint \(D_i^*\subseteq D_i\). Take their preimages \(A_i^*\subseteq A_i\) under \(a\mapsto 2a-s_i\). Put \(e=1-|\bigcup_iD_i|/(kn)>0\), so \(\sum_i(n-|A_i^*|)=ekn\). Positivity follows since, if all \(k\) colors had zero losses, \(A\) would be invariant under two distinct reflections and hence a nonzero translation, which is impossible for a nonempty finite integer set.

At least \(q\) colors have \(n-|A_i^*|\le2en\); fix exactly \(q\) such colors and a reference \(s_0\) among them. Let \(u_i\) be a unit word in \(\mathbb Z^{q-1}\) for each of the other colors, with \(u_0=0\), and define \(\Phi(u_i)=s_i-s_0\). For \(b(x)=|A\setminus(A+x)|\), composition of the two corresponding reflections gives \(b(s_i-s_0)\le(n-|A_i|)+(n-|A_0|)\le4en\). Subadditivity and symmetry of \(b\) give \(b(\Phi(z))\le4en\|z\|_1\). If \(2\Phi(z)=s_i-s_j\) for distinct chosen colors, then
\[
 0=|D_i^*\cap D_j^*|=|A_i^*\cap(A_j^*+\Phi(z))|
 \ge n-4en(\|z\|_1+1),
\]
so such a word requires \(4e(\|z\|_1+1)\ge1\).

For \(e>1/32\) the lower bound in (2) is immediate. Otherwise set \(L=\lfloor\log_2(1/(16e))\rfloor\ge1\). Consider the \(q^L\) integer words
\[
 x=\sum_{a=0}^{L-1}2^a\Phi(u_{i_a}),\qquad i_a\text{ drawn from the chosen colors}.
\]
If two words agreed, cancel before their first differing position \(a_0\) and divide the equality by \(2^{a_0}\). The differences in all higher digits then make \(s_{j_{a_0}}-s_{i_{a_0}}=2\Phi(z)\) for an integral \(z\) of norm at most \(2(2^{L-1-a_0}-1)\le2^L-2\). This is forbidden since \(4e(2^L-1)\le1/4\). Thus the \(q^L\) shifts are all distinct. Each represented shift \(x\) has a word of norm at most \(2^L-1\), hence \(|A\cap(A+x)|\ge3n/4\). Summing these contributions and using \(\sum_x|A\cap(A+x)|=n^2\) gives \(q^L\le2n\). Finally \(1/(16e)<2^{L+1}\le2(2n)^{\log2/\log q}\). This proves the lower bound in (2) uniformly. The argument deliberately does not use the fixed-color rank-saturation bound whose constants deteriorate too much for this purpose.

## 2. Uniform lower examples and the log squeeze

Use the one-hole tensor construction of the same-package top-popularity note. Specifically take \(L_0\ge6\) even with \(L_0-1\) the largest odd integer at most \(n^{1/r}\) (the endpoint \(n^{1/r}=6\) has \(L_0=6\)). The set \(\{0,\ldots,L_0-1\}\setminus\{L_0/2\}\) has exactly two most represented sums \(L_0-1,L_0\), both of count \(L_0-2\). Taking its \(r\)-fold Cartesian power gives \(2^r\) tied top sums in distinct parity classes. After no-carry integer projection and padding with successively isolated large points, the top sums remain top and any \(k\) of them give \(k(L_0-2)^r\) distinct differences. As \(L_0-2\ge n^{1/r}-3\),
\[
 1-(L_0-2)^r/n\le 1-(1-3n^{-1/r})^r\le3r\,n^{-1/r}.
\]
This proves the upper bound in (2) for both formulations. In the asymptotic regime of (1), \(r=\log k/\log 2+O(1)\), \(\log q=\log k+O(1)\), and \(\log(3r)=o(\log n/\log k)\). Logs of the two bounds in (2) therefore have the same leading term, proving (1).

## 3. Priority boundary

The [1999 Katz–Tao arithmetic projection theorem, Thm. 1.1](https://www.intlpress.com/site/pub/files/_fulltext/journals/mrl/1999/0006/0006/MRL-1999-0006-0006-a003.pdf#page=1) concerns a much larger allowed-color scale, bounding the whole restricted difference set by \(n^{11/6}\) when the three projection bounds are all \(n\); it is vacuous compared even with \(kn=n^{1+o(1)}\) in (1). The further arithmetic-Kakeya questions reviewed by [Green–Ruzsa (2019)](https://doi.org/10.1007/s10998-018-0270-z) are not settled by this argument. Freiman–Stanchescu's [2011 four-center work](https://doi.org/10.1142/S1793042111004174) is about the fixed planar four-color maximum. Targeted comparisons found no prior logarithmic deficit asymptotic in the moving regime (1).
