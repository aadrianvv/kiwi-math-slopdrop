# Every equilibrium on the line for a strictly decreasing integrable force is equally spaced

Research draft, 18 December 2026. Proposed proof, not externally refereed.

**Theorem.** Let \(F:(0,\infty)\to(0,\infty)\) be strictly decreasing, with \(\int_1^\infty F(r)\,dr<\infty\). Suppose a locally finite set \(X\subset\mathbb R\) with at least two points has finite and equal one-sided forces \(\sum_{y\in X:y<x} F(x-y)\) and \(\sum_{y\in X:y>x} F(y-x)\) at every \(x\in X\). Then \(X\) is an arithmetic progression. Conversely every such progression is in equilibrium. In particular \(F\) need not be continuous, and its actual values at its jumps are allowed.

This answers [Georgakopoulos–Kolountzakis, *On particles in equilibrium on the real line*, Proc. AMS 145 (2017), 3501–3511, Problem 1](https://wrap.warwick.ac.uk/id/eprint/86750/7/WRAP-particles-equilibrium-real-line-Georgakopoulos-2017.pdf#page=3): the published version explicitly requires finite one-sided force on the unit lattice, equivalent to the stated integral by monotonicity. Their Theorem 1 treats an attained extremal gap. [Ferudun, arXiv:2610.06944v1, Theorem 1.2](https://arxiv.org/pdf/2610.06944#page=2) proves the pure-power case \(F(r)=r^{-s}\) for \(1<s\le2\), including Benjamini's inverse-square question; the [November 2026 trureturing proof](https://the-omega-institute.github.io/trureturing-mdbook/Problems/op-ferudun2610s2.html) completes the pure-power range \(s>2\). The shifted equation and reciprocal gaps below are from that line of approach. The new step is to treat force flux at each radius as an asymptotic difference of bounded pressures. A targeted search located no prior proof for the stated general force class.

## 1. Shifted force equation and bounded cut flux

Neither endpoint of \(X\) can exist, since it would have strictly positive net force from the other side. Local finiteness thus gives an increasing enumeration \(a_i\), \(i\in\mathbb Z\), tending to the two infinities. Set \(g_i=a_{i+1}-a_i\). For \(i<j\) let \(D_{ij}=a_j-a_i\), \(D'_{ij}=a_{j+1}-a_{i+1}\), and put
\[
 A_{ij}=F(D_{ij})-F(D'_{ij}),\qquad A_{ji}=-A_{ij},\qquad A_{ii}=0.
\]
Then \(\operatorname{sgn} A_{ij}=\operatorname{sgn}(g_j-g_i)\) for \(i\ne j\). Subtract the net forces at \(a_i\) and \(a_{i+1}\) after aligning \(j\) with \(j+1\); the left-side minus sign gives exactly the above antisymmetry. The one-sided force assumptions give absolute convergence in
\[
 \sum_j A_{ij}=0.                                                     \tag{1}
\]

For \(v>0\) use the exact level function \(B_v(r)=1_{\{F(r)>v\}}\), and define \(A^v\) by replacing \(F\) with \(B_v\) above. Its positive set in \(r\) is an initial interval of radius \(R=R(v)<\infty\), empty (take \(R=0\)), open at \(R\), or closed at \(R\). Thus this layer representation keeps the original values of \(F\), including at discontinuities. For each pair, \(A_{ij}=\int_0^\infty A^v_{ij}\,dv\) and \(|A_{ij}|=\int_0^\infty |A^v_{ij}|\,dv\), by monotonicity of each layer.

Fix \(\epsilon>0\), select \(U_\epsilon=\{i:g_i>\epsilon\}\), and take any original-label cut \(k\) with left \(i\le k\) and right \(j>k\). For \(i,j\in U_\epsilon\), both \(D,D'\) exceed \(\epsilon\). In the orientation \(D<D'\), a nonzero \(A^v_{ij}\) forces \(D\le R\le D'\) and
\[
 a_j\le a_i+R<a_{j+1}.
\]
Indeed \(a_{j+1}\ge a_{i+1}+R>a_i+R\); this argument works for either step convention. Hence for each \(i\) there is at most one \(j\), and \(a_i\in[a_{k+1}-R,a_{k+1}]\). The left positions of selected gaps are \(\epsilon\)-separated, giving at most \(1+R/\epsilon\) candidates. For \(D>D'\), reflect \(a_\ell\) to \(-a_{-\ell}\) and gap \(i\) to gap \(-i-1\); this swaps \(D,D'\) and takes the original cut \(k\) to \(-k-2\). Thus
\[
 \sum_{i\le k<j,\ i,j\in U_\epsilon}|A^v_{ij}|
 \le C_\epsilon(v):=2(1+R(v)/\epsilon)\,1_{\{R(v)\ge\epsilon\}}.        \tag{2}
\]
This function is integrable in \(v\): \(R(v)\ge\epsilon\) implies \(v\le F(\epsilon/2)\), and \(\int_0^\infty(R(v)-\epsilon)_+\,dv=\int_\epsilon^\infty F(r)\,dr\) by the level-set formula, since inclusion of the radial endpoint has no effect on length. Consequently \(\sum_{i\le k<j;\ i,j\in U_\epsilon}|A_{ij}|\) is uniformly bounded by \(C_\epsilon=\int C_\epsilon(v)\,dv\).

## 2. Adjacent gaps synchronize locally at infinity

For \(i\in U_\epsilon\), let \(s_i^\epsilon=\sum_{j\in U_\epsilon}A_{ij}\). By (1), this equals \(\sum_{j\notin U_\epsilon}|A_{ij}|\), so is nonnegative and is strictly positive if the complement is nonempty. Sum over \(i\in U_\epsilon\cap[-L,L]\): by antisymmetry only flux across the two cuts at the ends remains. The bound (2), integrated in \(v\), gives
\[
 \sum_{i\in U_\epsilon}s_i^\epsilon\le 2C_\epsilon.                  \tag{3}
\]
In particular, for every \(0<\ell<h<\infty\) there are only finitely many adjacent pairs \(i,i+1\) with one gap at most \(\ell\) and one at least \(h\). Choose \(\ell<\epsilon<h\); each such pair contributes \(|F(g_i)-F(g_{i+1})|\ge F(\ell)-F(h)>0\) to the sum in (3), at its selected endpoint. The contribution for each unordered adjacent pair is counted separately.

Write \(G(g)=g/(1+g)\) for compactified gap length. The preceding barrier for every \(\ell<h\) implies
\[
 |G(g_{i+1})-G(g_i)|\longrightarrow0\quad (|i|\to\infty):
\]
otherwise a subsequence of the two compactified values converges to distinct limits and a fixed strict threshold pair separates them. By telescoping, for every fixed integer \(M\) the oscillation of \(G(g_{i+r})\) for \(|r|\le M\) around \(G(g_i)\) tends to zero as \(|i|\to\infty\). The same holds for every continuous function of compactified gap length.

## 3. The weighted flux of one radius is a difference of pressures

If the gaps are not equal, choose \(\epsilon>0\) so \(U=U_\epsilon\) is nonempty and proper, put \(b=1/\epsilon\), and define
\[
 w_i=(b-1/g_i)_+.
\]
Then \(w_i>0\) exactly on \(U\), is bounded by \(b\), and is a continuous function of \(G(g_i)\) on the compactified interval. Fix one level \(v>0\) and its \(R=R(v)\). Ignore the empty layer. Denote the full, unweighted pressure across the original cut \(k\) at this level by
\[
 P_k=\sum_{i\le k<j} B_v(a_j-a_i).
\]
This is finite at each cut by local finiteness. Moreover \(P_k\) is uniformly bounded over the selected cuts \(k\in U\): choose a fixed integer \(M\) with \(M\epsilon/2>R\), then for sufficiently large \(|k|\) with \(g_k>\epsilon\), the gaps in \([k-M-2,k+M+2]\) are at least \(\epsilon/2\) by Section 2. A pair contributing to \(P_k\) must then have both indices within \(M+2\) of \(k\), because its distance would otherwise contain at least \(M\) such gaps. The finitely many remaining selected cuts have finite pressure too. Put \(H_k=w_k P_k\), a bounded sequence on all of \(\mathbb Z\).

For the selected weighted flux write
\[
 \Phi_k^v=\sum_{i\le k<j;\ i,j\in U} A^v_{ij}(w_i+w_j)/2.
\]
We claim
\[
 \Phi_k^v=H_k-H_{k+1}+o(1)\qquad (|k|\to\infty),                    \tag{4}
\]
for this fixed level. Here are the two needed localization details. First every selected pair with \(i\le k<j\) and \(A^v_{ij}\ne0\) lies within a fixed number of original labels of \(k\), for large \(|k|\). If \(D\le R\), its selected left endpoint \(i\) must tend to infinity in absolute value with \(|k|\): \(i\le k\) handles \(k\to-\infty\), and \(D\ge a_{k+1}-a_i\) makes bounded \(i\) impossible as \(k\to+\infty\). Starting from \(i\), the next \(M\) gaps are at least \(\epsilon/2\), so \(j-i<M\). If \(D'\le R\), the analogous selected right endpoint \(j\) is far (use \(D'\ge a_{j+1}-a_{k+1}\) when \(k\to-\infty\)), and the \(M\) gaps ending at \(g_j\) give the same bound, because \(D'=\sum_{r=i+1}^j g_r\). Thus all such weights satisfy \(w_i=w_k+o(1)\), \(w_j=w_k+o(1)\), uniformly over the pairs, by the fixed-window oscillation of Section 2. With (2), this shows that \(\Phi_k^v\) differs by \(o(1)\) from \(w_k\) times the unweighted selected flux.

Second, along any sequence of cuts tending to infinity in absolute value on which \(w_k\) is bounded below by a positive number, all gaps within \(M+2\) of \(k\) are selected, by the same local oscillation. *Any* crossing pair with \(D\le R\) or \(D'\le R\) then lies in this window: \(D\) includes the gap at \(k\) while \(D'\) includes the one at \(k+1\), so extending at least \(M+2\) labels in either direction would include \(M\) gaps of length at least \(\epsilon/2\). Thus the selected unweighted flux equals the full signed flux \(P_k-P_{k+1}\), by shifting both labels in the second sum. Since \(k+1\in U\) and \(w_{k+1}=w_k+o(1)\), this yields (4) along that sequence. Along a sequence with \(w_k\to0\), also \(w_{k+1}\to0\), so both \(H\) terms vanish by the uniform pressure bound at their selected cuts; \(\Phi_k^v\to0\) by the first localization and (2). Taking a subsequence of the bounded \(w_k\) shows these two cases prove (4) on both tails.

## 4. Cutoff contradiction

Choose \(i_0\in U\) and use the cutoff on **original labels** \(f_i=(1-|i-i_0|/N)_+\). Set \(\Delta_k=f_k^2-f_{k+1}^2\). We have \(\sum_k|\Delta_k|\le2\), \(\sup_k|\Delta_k|\le2/N\), and \(\sum_k|\Delta_k-\Delta_{k-1}|=O(1/N)\): the first differences are monotone on each of the two quadratic pieces, with the single change at the center and finite endpoints. Testing \(s_i^\epsilon>0\) with \(w_i f_i^2\) gives
\[
 0<s_{i_0}^\epsilon w_{i_0}
 \le\sum_{i<j;\ i,j\in U} A_{ij}(w_i f_i^2-w_j f_j^2)
 \le\sum_{i<j;\ i,j\in U} A_{ij}(w_i+w_j)(f_i^2-f_j^2)/2.           \tag{5}
\]
In the last bound the omitted term from each pair is \(A_{ij}(w_i-w_j)(f_i^2+f_j^2)/2\le0\), since \(w_i\) is nondecreasing in \(g_i\) and \(A_{ij}\) has sign \(g_j-g_i\). The sums in (5) are absolutely convergent by the finite support and (1). Telescoping the cutoff differences over original cuts and using (2), the last expression is
\[
 \int_0^\infty \sum_k \Delta_k\,\Phi_k^v\,dv .
\]
For each fixed \(v\), this integrand tends to zero by (4): the bounded pressure difference contributes at most \(\|H\|_\infty\sum|\Delta_k-\Delta_{k-1}|\), while the residual tends to zero by \(\sup|\Delta_k|\to0\) on every fixed finite set and \(\sum|\Delta_k|\le2\) on the tails. The full integrand is bounded in absolute value by \(2b C_\epsilon(v)\), integrable by (2). Dominated convergence contradicts the fixed positive term in (5). This proves equal spacing. Finally \(\sum_{m\ge1}F(mg)<\infty\) for every fixed \(g>0\) by monotonicity and the integral assumption, so every progression has finite equal one-sided forces.
