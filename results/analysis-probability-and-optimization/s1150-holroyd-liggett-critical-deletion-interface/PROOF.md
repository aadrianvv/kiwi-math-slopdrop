# Critical color deletion in every stationary one-dependent four-coloring

December 18, 2026. [Holroyd and Liggett, *Finitely dependent coloring* (2016), Theorem 4 and following discussion, p. 5](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7779D64A2BF1BD4BE388D5DEEE1A3877/S205050861600007Xa.pdf/finitely-dependent-coloring.pdf#page=5) show that for their distinguished stationary one-dependent proper four-coloring the conditional law on a finite interval given avoidance of one color is the corresponding restriction of their two-dependent three-coloring. They indicate the increase of the dependence range was not understood structurally. They also conjecture uniqueness of the stationary one-dependent proper four-coloring. Here is a critical conditioning structure for **every** such process, and a reduction of its uniqueness to a three-color uniqueness question. This does not assume color symmetry or reversibility. The universal one-color marginal law is due to Holroyd–Liggett, not to this argument. The results below do not claim uniqueness of either coloring class, or exact finite-interval conditioning as in their item (v) for an arbitrary process.

Let \(X\) be a stationary one-dependent proper coloring of \(\mathbb Z\) with values in \(\{1,2,3,4\}\), and write \(P(w)\) for its interval cylinder probability. Fix one color \(a\). For a word \(w\) not using \(a\), of length \(k\), set
\[
 Q_L^a(w)=2^{k+1}\big(P(w)-2P(wa)\big),\qquad
 Q_R^a(w)=2^{k+1}\big(P(w)-2P(aw)\big).
 \tag{1}
\]
The subscripts identify the law seen to the left or the right of an interface in the conditioning described below.

**Theorem.** Each \(Q_L^a,Q_R^a\) is the interval law of a stationary two-dependent proper three-coloring. Specifically, these are the respective limits seen in a fixed window as the surrounding interval conditioned to contain no \(a\) grows predominantly to the right or to the left. More generally the jointly observed laws in fixed windows at finitely many distinct macroscopic positions \(s_i\in(0,1)\) have a single-uniform-interface limit. Draw \(U\) uniform on \([0,1]\); sample all windows independently given \(U\), with law \(Q_L^a\) at \(s_i<U\) and \(Q_R^a\) at \(s_i>U\). For one local window with asymptotic position fraction \(s\), this is \((1-s)Q_L^a+s Q_R^a\), not asserted to have two-dependent law if the two laws differ. The four laws \(Q_L^a\) together determine the original process \(X\). In particular uniqueness of the stationary two-dependent proper three-coloring on a labeled three-color alphabet would imply the Holroyd–Liggett uniqueness conjecture for four colors.

## 1. A critical two-sided cancellation

Let \(U_j\) be the probability that an interval of length \(j\ge0\) contains no \(a\). The proof of Theorem 4(ii) in [Holroyd–Liggett, §6](https://arxiv.org/pdf/1403.2448#page=23) gives, for every \(X\) under consideration, \(P(a)=1/4\) and
\[
 U_j=(j+2)2^{-j-1}.
\]
Equivalently, the indicator of \(a\) has the law of descents of fair independent bits. We also set \(U_{-1}=1,\ U_{-2}=0\) for two boundary conventions below.

For \(L,R\ge1\), the probability that \(w\) is flanked by left and right intervals of lengths \(L,R\) both avoiding \(a\) is exactly
\[
 U_{L-1}U_{R-1}P(w)-U_{L-2}U_{R-1}P(aw)
 -U_{L-1}U_{R-2}P(wa)+U_{L-2}U_{R-2}P(awa).
 \tag{2}
\]
To obtain this, expand the avoidance at the sites immediately adjacent to \(w\) as one minus the indicator of \(a\). A selected \(a\) forces the further adjacent site not to be \(a\), if that site is in the gap. The remaining avoidance pieces are now separated from the word (including its selected boundary \(a\)'s) by at least one site, so one-dependence factors them. Multiply by \(2^{L+R}\). The left side is at most \(2^{L+R}U_{L+R+k}=2^{-k-1}(L+R+k+2)\), since \(w\) itself avoids \(a\). The expression on the right is a bilinear polynomial in \(L,R\). Taking \(L=R\to\infty\) and using nonnegativity forces the quadratic coefficient to vanish:
\[
 P(w)-2P(aw)-2P(wa)+4P(awa)=0.
 \tag{3}
\]
For the empty word this holds directly, since \(P(a)=1/4\) and \(P(aa)=0\). This exact identity, not just a limiting independence heuristic, uses the linear prefactor in the critical avoidance probability.

Without a left gap, the analogous probability with a right avoidance gap of length \(R\) is \(U_{R-1}P(w)-U_{R-2}P(wa)\). Conditional on no \(a\) throughout the word and gap, its value is
\[
 \frac{R\,Q_L^a(w)+2^{k+1}P(w)}{R+k+2}.
 \tag{4}
\]
Thus the limit \(Q_L^a\) is nonnegative and is consistent under deleting the last letter, as it comes from a one-sided process conditioned on no \(a\) through time \(N\), with \(N\to\infty\). It gives zero weight to improper words, and has total mass one at each length. Consistency under deleting the first letter follows from (3): summing \(P(bw)-2P(bwa)\) over \(b\ne a\) gives
\[
 P(w)-P(aw)-2P(wa)+2P(awa)=\tfrac12P(w)-P(wa).
\]
The factors \(2^{k+1}\) in (1) then give exactly consistency on the left. Consequently these interval probabilities define a stationary proper three-coloring on the two-sided integers. The reflected argument gives \(Q_R^a\).

## 2. The finite window law and two-dependence

The following formula also describes how the two laws meet. Inside a single interval of \(N\) sites put \(r\ge1\) specified nonempty words \(w_1,\dots,w_r\), all avoiding \(a\), ordered from left to right. Write \(m_i\ge2\) for the number of gap sites between \(w_i,w_{i+1}\), and \(L,R\ge0\) for the two outer gap lengths. Here \(N=L+R+\sum_i |w_i|+\sum_{i<r}m_i\). In this section abbreviate
\[
 l_i=Q_L^a(w_i),\qquad r_i=Q_R^a(w_i),\qquad b_i=2^{|w_i|+1}P(w_i).
\]
Conditional on no \(a\) in the whole interval, the probability of this joint word specification is
\[
 \frac{1}{N+2}
 \left[
 L\prod_{i=1}^r r_i+R\prod_{i=1}^r l_i
 +\sum_{j<r}(m_j-2)\prod_{i\le j}l_i\prod_{i>j}r_i
 +\sum_{j=1}^r b_j\prod_{i<j}l_i\prod_{i>j}r_i
 \right].
 \tag{5}
\]
Empty products mean one.

For completeness here is the full collection calculation. In each gap expand avoidance at the end sites adjacent to its neighboring words. A selected end site carries color \(a\) and sign minus. For an internal gap of length \(m\ge2\), if selections at its two ends are \(e,f\in\{0,1\}\), its multiplier is \((-1)^{e+f}U_{m-2-e-f}\). The two end sites are removed from the remaining event, and each selected \(a\) additionally forces its inward neighbor not to be \(a\). If \(m=3\) and both ends selected, only the common center is forced and the multiplier is \(U_{-1}=1\); if \(m=2\) and both selected their adjacency is impossible and the multiplier is \(U_{-2}=0\). Other cases are just literal gap lengths. For an outer gap of length \(L\) with a selection \(e\) at its sole word end, its multiplier is \((-1)^e U_{L-1-e}\), equivalently allowing no selection only when \(L=0\). The remaining avoidance pieces and the enlarged words \(a^e w_i a^f\) are mutually one-dependent-separated, so the product of these multipliers and \(P(a^e w_i a^f)\) is exact. This can also be read directly by inclusion–exclusion over all gap sites: selected \(a\)'s at distances at least two from the enlarged words form ordinary one-color avoidance factors.

For explicit contraction put \(D=\operatorname{diag}(1,-2)\), \(u=(1,1)^T\), \(v=(1,0)^T\). An inner gap matrix is
\[
 2^{-(m-1)}D\big((m-2)uu^T+uv^T+vu^T\big)D.
\]
The outer coefficient vectors are \(2^{-L}D(Lu+v)\) and \(2^{-R}D(Ru+v)\). After applying the adjacent \(D\)'s to the word matrices, normalizing each word by \(2^{|w_i|+1}\), and passing to the \(u,v\) contraction basis, its matrix is
\[
 \begin{pmatrix}0&r_i\\ l_i&b_i\end{pmatrix},
\]
with the zero entry furnished by (3). All gap factors and word normalizations together are \(2^{-N-1}\), which after division by \(U_N\) gives \(1/(N+2)\). Each word matrix followed by its internal gap matrix in this basis is
\[
 \begin{pmatrix}0&r_i\\ l_i&b_i\end{pmatrix}
 \begin{pmatrix}m_i-2&1\\1&0\end{pmatrix}
 =\begin{pmatrix}r_i&0\\(m_i-2)l_i+b_i&l_i\end{pmatrix}.
\]
A product of lower triangular \(2\)-by-\(2\) matrices has at most one off-diagonal transition in each contributing monomial. The last word and the two outer vectors now give exactly (5).

Taking \(r=2\), fixed word sizes and fixed gap \(m_1\ge2\), \(L=0\), and \(R\to\infty\) in (5) proves independence of any two word cylinders separated by at least two intervening sites in \(Q_L^a\). The same for \(Q_R^a\) follows by reflection. This proves two-dependence in the full sigma-field sense: for two finite sets at distance greater than two, group their ordered sites into successive runs belonging to one set at a time. The enclosing intervals of successive runs have gaps of size at least two, so interval independence, applied inductively with the left aggregate and the next interval, gives joint independence across the runs. Marginalize unspecified sites and then extend from finite cylinders by a monotone class argument.

For windows at macroscopic fractions \(0<s_1<\cdots<s_r<1\), divide the numerator in (5) by its \(N\)-scale. The \(b_j\) terms vanish. The weights are \(s_1,1-s_r\), and \(s_{j+1}-s_j\) for the interface in the \(j\)-th gap. Thus (5) gives the stated uniform-interface limit with the independent window laws. The proof does not require \(Q_L^a=Q_R^a\), and does not claim their equality for arbitrary \(X\).

## 3. The four one-sided laws reconstruct \(X\)

Induct on the total word length and, within a fixed length, on the number of occurrences of the last color \(a\) before the last position. If none occurs, (1) directly obtains \(P(wa)\) from its shorter prefix and \(Q_L^a(w)\). If an earlier \(a\) exists, pick one such site \(i\) in the complete word. The sum over all colors at that one site is the product of the probabilities of the specified prefix to the left of \(i\) and suffix to its right, by one-dependence; if the prefix is empty use probability one. Both have smaller length. Fillings other than \(a\) have fewer earlier occurrences of the last color, and so their probabilities are already determined (improper words have probability zero). Subtraction recovers the original filling. This proves the claimed injectivity with labeled palettes and gives the uniqueness reduction.

The construction extends the **mechanism** behind Theorem 4(v): for the distinguished Holroyd–Liggett example both one-sided laws are its known three-color law by that theorem. For arbitrary input the two-dependent endpoint laws and the interface are guaranteed, not the allegedly stronger finite-interval or uniqueness assertions. No exact prior theorem for arbitrary stationary input was found in a focused search.
## Current prior-work qualification

A December 20, 2026 [Hexagon preprint](https://hexagonmath.org/pdf/2612.04621v1) (also aiXiv:2612.07542) claims nonuniqueness of two-dependent three-colourings. Consequently the uniqueness implication proved above remains a mathematical implication but, if the competing preprint holds, does not furnish a route to four-colouring uniqueness. The interface and reconstruction conclusions are the distinct scope here. A December 21 [no-block-factor result](https://hexagonmath.org/pdf/2612.05134v1) is a separate question.
