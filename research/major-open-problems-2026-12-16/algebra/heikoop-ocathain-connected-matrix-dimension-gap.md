# The first allowed-parity gap for connected semisimple matrix algebras

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

Let \(H(n)\) be the first missing dimension among the integers \(n,n+2,n+4,\ldots\) for the **connected** semisimple subalgebras in [Heikoop–Ó Catháin, 2019, §3](https://arxiv.org/pdf/1905.03878#page=4): block diagonal sums of full matrix algebras with total block size \(n\). Over an algebraically closed field this is their literal connected definition, and the split block-diagonal formulation makes sense over any field. No conclusion here concerns the first gap when integers of the wrong parity are also allowed. Then, for every fixed \(J\ge1\),
\[
 n^2-H(n)=\sum_{j=1}^{J}2^{2-2^{-j}}n^{1+2^{-j}}+
                 o(n^{1+2^{-J}}).
\]
In particular the sharp constant is \(2\sqrt2\), improving the \(9/2\) one-sided coverage of their Theorem 14. This is the connected companion to the [resolution of their unrestricted §4 first-gap problem](heikoop-ocathain-semisimple-matrix-dimension-gap.md). Their Lemma 10 gives the partition-sets recursion and Theorem 14 already uses interval chaining; the matching first-gap exclusion and the recursive asymptotic are the additions.

Put \(T_a=a(a-1)/2\) and let \(h(n)\) be the least missing nonnegative integer among \(\sum_i T_{a_i}\) with \(\sum_i a_i\le n\). Padding with parts 1 gives \(H(n)=n+2h(n)\). Indeed \(\sum_i a_i^2=n+2\sum_i T_{a_i}\) after padding. We have \(h(0)=1\), \(h(n)\le T_n+1\), and \(h\) is nondecreasing.

**Coarse coverage.** For an integer \(m\ge1\), take the largest \(a\) with \(T_a\le m\); then \(m-T_a<a\), and \(a\le1+\sqrt{2m}\). Filling the remainder with parts 2 (each costs two and contributes \(T_2=1\)) gives cost at most \(3a\le3+3\sqrt{2m}\). Apply the latter bound to the remainder alone to get total cost \(\sqrt{2m}+O(m^{1/4}+1)\). Thus every integer \(0\le m\le T_n-Cn^{3/2}\) is representable at cost \(n\) for a sufficiently large fixed \(C\) and all sufficiently large \(n\).

**Eventual exact recurrence.** Let
\[
 r=r(n)=\max\{0\le j\le\lfloor n/2\rfloor: h(j)< n-j\}.
\]
The comparison is monotone in \(j\). The coarse coverage and \(h(j)\le T_j+1\), used at \(r\) and \(r+1\), give \(r=\sqrt{2n}+O(n^{1/4})<\lfloor n/2\rfloor\) for large \(n\): indeed \(T_r-O(r^{3/2})<n-r\) gives the upper bound and \(T_{r+1}+1\ge n-r-1\) the lower bound. Choose \(R=\lceil C'\sqrt n\rceil>r\) so \(T_{n-R}\) lies in the coarse complete interval. Each interval \([T_{n-j},T_{n-j}+h(j)-1]\) for \(r\le j\le R\) is filled by appending the part \(n-j\). For \(j>r\) it meets or abuts the next higher one, because \(h(j)\ge n-j=T_{n-j+1}-T_{n-j}\). This covers all integers below \(T_{n-r}+h(r)\).

That endpoint is impossible: largest part at least \(n-r+1\) already contributes more than it, largest part \(n-r\) would require the missing remainder \(h(r)\), and largest part at most \(n-r-1\) permits at most \(T_{n-r-1}+T_{r+1}\), strictly below the putative endpoint by \(n-O(r^{3/2})>0\). The cap bound is the same convex concentration as in the unrestricted proof, now with the convex sequence \(T_a\) (moving one unit from a smaller positive unsaturated part to a larger unsaturated part increases the sum). Thus eventually \(h(n)=T_{n-r(n)}+h(r(n))\).

**Asymptotics.** Set \(\Delta(n)=n^2-n-2h(n)\) and \(x=\sqrt{2n}\). The exact recurrence gives \(\Delta(n)=2nr+O(n)\), proving the initial \(2\sqrt2\,n^{3/2}\) term. The two threshold comparisons give \(r^2-\Delta(r)<x^2+O(x)\) and \((r+1)^2-\Delta(r+1)\ge x^2-O(x)\). If \(\Delta(u)=\sum_{j\le J} b_j u^{1+2^{-j}}+o(u^{1+2^{-J}})\), the argument shift \(u=r,r+1\) to \(x\) costs \(O(x)\), since both differ by \(O(x^{1/2})\). The inequalities sandwich
\(r^2-x^2=\sum_{j\le J}b_j x^{1+2^{-j}}+o(x^{1+2^{-J}})\). Dividing out \(2x\), with \((r-x)^2=O(x)\), and using \(\Delta(n)=2nr+O(n)\) proves the next coefficient \(b_{j+1}=2^{2^{-(j+1)}}b_j\). Starting from \(b_1=2^{3/2}\) gives the displayed expansion to every fixed depth.
