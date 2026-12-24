# Sharp second order for the Chalk–Moser coprime-square function

Research draft, December 18, 2026.

For \(H\in\mathbb N\cup\{\infty\}\), let \(f_H(x)\) be the least \(m\) such that each integer \(y\in[x,x+H]\) admits integers \(0\le i,j<m\) with \(\gcd(x+i,y+j)=1\), using all \(y\ge x\) for \(H=\infty\). Take \(x\) uniformly from the integers of \([X,2X)\) and set \(L=\log\log\min(X,H)\), with the usual convention for infinity.

**Theorem.** For every choice \(H=H(X)\to\infty\), including \(H=\infty\), with no restriction on relative rate,
\[
              \frac{L-f_H(x)}{\sqrt{2L\log L}}
                      \ \xrightarrow{\ \mathbb P\ }\ 1. \tag{1}
\]
In particular the unrestricted normal order includes the negative second-order term \(-\sqrt{2\log\log x\,\log\log\log x}\), in natural density. This strengthens the first-order correction to the printed density claim for \(f_\infty\) after (3) in [Erdős, CMB 1 (1958), p.5](https://www.renyi.hu/~p_erdos/1958-06.pdf#page=1), [DOI 10.4153/CMB-1958-002-9](https://doi.org/10.4153/CMB-1958-002-9). Erdős credits the original question to Chalk and Moser. The pointwise extremal bounds concern a distinct regime and are not claimed here. The two geometric CRT ingredients (prime per blocked grid cell, and bounded occurrence of large prime divisors) already occur separately in his pointwise arguments; the new step is the joint Poisson coupling of a growing list of shifted rows together with enough usable rough rows. [Erdős 1966, Part II §4](https://www.renyi.hu/~p_erdos/1966-20.pdf#page=15) and [Moshchevitin 2024, p.5](https://ntrg.math.unideb.hu/Moshchevitin2024Talk.pdf#page=5) restate only the extremal estimates; no second-order or growing-window normal-order result was found by targeted searches.

## 1. A growing list of jointly Poisson prime-factor counts

Put \(M=\lceil2L\rceil\), \(z=L^{3/4}\), \(Q=\prod_{p\le z}p\), and \(Y=\min(X,H)^{1/L^6}\). In particular \(Y>L^4>M\) eventually. For rows \(0\le i<M\), consider the integer count
\[
               N_i=\#\{p:L^4<p\le Y,\ p\mid x+i\}.
\]
We show that the joint law of \((x\bmod Q,(N_i)_{i<M})\) is \(o(1)\) away in total variation from **independent** uniform residue \(R\bmod Q\) and \(M\) iid Poisson variables of mean
\[
       \mu=\sum_{L^4<p\le Y}1/p
          =L-6\log L-\log\log(L^4)+O(1)=L+O(\log L), \tag{2}
\]
by Mertens' reciprocal-prime estimate. All errors below are uniform for the admissible \(X,H\).

Label a marked event by \((p,i)\) if prime \(p\) divides \(x+i\) in the indicated range. Let \(\mathscr S\) be the random set of all marked labels. For the auxiliary model \(\mathscr T\), independently for each prime assign no label with probability \(1-M/p\), and one label \((p,i)\) with probability \(1/p\) for each \(i\). Within either model two different labels at the same prime are incompatible, since \(p>M\).

Fix \(x\equiv r\bmod Q\). For any finite subset \(F\) of distinct labels with no repeated prime, CRT and counting the integers in this progression give
\[
 \left|\mathbb P(F\subset\mathscr S\mid r)
           -\mathbb P(F\subset\mathscr T)\right|\ll Q/X. \tag{3}
\]
Indeed the progression parameter is constrained to one residue class modulo the product of the primes in \(F\), since none divides \(Q\); that parameter is uniform on an interval of \(X/Q+O(1)\) integers. If there is a prime conflict both probabilities are zero, and (3) holds. Also \(Q\le z^z=X^{o(1)}\), and all residues \(r\) have nonzero sample probability for large \(X\).

For clarity, (3) implies total variation of the **entire labeled pattern**, not just of fixed-dimensional counts. Let \(J=\lceil L^3\rceil\), and let \(D\le MY\) denote the number of available labels. For a prescribed pattern \(F\) of size at most \(J\), truncate inclusion–exclusion for \(\mathbb P(\mathscr S=F\mid r)\) at subsets \(G\) of labels outside \(F\) of size \(J\). Its error is bounded by \(\sum_{|G|=J+1}\mathbb P(F\cup G\subset\mathscr S\mid r)\) by Bonferroni. The analogous assertion holds for \(\mathscr T\). Grouping the errors and termwise differences by \(B=F\cup G\), the total multiplicity of each \(B\) is at most \(2^{|B|}\) and only \(|B|\le2J+1\) occur. The sum of arithmetic discrepancies is thus at most
\[
       O(Q/X)(2J+2)(2\max(1,D))^{2J+1}=X^{-1+o(1)} .
\]
Indeed \(\log Y\le(\log X)/L^6\), \(J=O(L^3)\), and \(L\le\log\log X\). In the ideal process, writing \(\Lambda=M\mu=O(L^2)\), its factorial sums satisfy
\[
       \sum_{|B|=k}\mathbb P(B\subset\mathscr T)
                      \le \Lambda^k/k!
\]
by independence across distinct primes, with conflicting subsets contributing zero. Therefore the remaining total error from both truncated expansions is bounded, besides the arithmetic discrepancies, by \(2\sum_{k\ge J+1}(2\Lambda)^k/k!=o(1)\). For patterns of size \(>J\), the total probability in either law is bounded by the factorial sum at \(J+1\), again with at most \(X^{-1+o(1)}\) arithmetic error for \(\mathscr S\). This proves the total-variation comparison uniformly in \(r\).

For each prime the single-label categorical model differs from independent Bernoulli \(1/p\) marks at all \(M\) rows by \(O(M^2/p^2)\) in total variation, by bounding the multiple-hit event and the changes in no-hit and single-hit probabilities. Over all \(p>L^4\) the sum is \(O(M^2/L^4)=o(1)\). Each independent row Bernoulli sum can in turn be coupled to a Poisson of mean \(\mu\) with error \(O(\sum_{p>L^4}p^{-2})\), by coupling individual Bernoulli \(1/p\) variables to Poisson \(1/p\) at error \(O(p^{-2})\) and summing. Across all \(M\) rows this still tends to zero. Finally the actual distribution of \(x\bmod Q\) differs from uniform by \(O(Q/X)\) in total variation. Uniformity of all previous comparisons in \(r\) proves the desired joint assertion.

## 2. Rough-row count and the neighboring Poisson tail

Put \(U=\{i:0\le i<m,\ \gcd(x+i,Q)=1\}\) for any fixed choice \(m\sim L\) along this limit. Under uniform \(x\bmod Q\),
\[
              |U|\sim m a_z\quad\hbox{in probability},\qquad
              a_z=\prod_{p\le z}(1-1/p)\asymp1/\log L. \tag{4}
\]
Here is an elementary second-moment proof that also handles parity. For distinct \(i,j\) and \(h=|i-j|\), the normalized pair probability is
\[
 A_z(h)=\frac{\mathbb P(i,j\in U)}{a_z^2}
      =\prod_{p\le z}
        \frac{1-\nu_p(h)/p}{(1-1/p)^2},\qquad
 \nu_p(h)=\begin{cases}1&p\mid h,\\2&p\nmid h.\end{cases}
\]
The factor for \(p=2\) is zero for odd \(h\) and two for even \(h\). For fixed \(w\ge2\), its factor is included in \(A_w(h)\), whose maximum is at most \(\prod_{p\le w}(1-1/p)^{-1}\ll\log w\). The average of \(A_w(|i-j|)\) over ordered pairs \(i,j<m\), \(i\ne j\), normalized by \(m^2\), tends to 1: residues of \(i\) and \(j\) tend to independent uniforms modulo the fixed product of primes \(\le w\), and each local normalized factor has mean 1 (the probability \(p\mid i-j\) is \(1/p\)). Omitting the diagonal changes this fixed-\(w\) average by \(o(1)\).

For \(p>w\) the default normalized factor for \(p\nmid h\) is \(1-(p-1)^{-2}\le1\), while replacing it for \(p\mid h\) multiplies it by \(1+1/(p-2)\). For any \(d\), the fraction of ordered distinct pairs \(i,j<m\) with \(d\mid i-j\), still normalized by \(m^2\), is at most \(1/d\): for each \(i\) there are at most \(\lceil m/d\rceil-1\le m/d\) other \(j\)'s in its class. Expanding the product over divisors gives
\[
  m^{-2}\sum_{i\ne j}
  \left(\prod_{\substack{w<p\le z\\p\mid i-j}}\!\left(1+\frac1{p-2}\right)-1\right)
     \le \prod_{p>w}\left(1+\frac1{p(p-2)}\right)-1
     \ll 1/w .
\]
Hence the limsup of the average of \(A_z\) is at most \(1+O(\log w/w)\), and thus at most one. By the Mertens product estimate \(m a_z\to\infty\), so the same pair bound implies \(\operatorname{Var}|U|=o((m a_z)^2)\). This proves (4). By §1 the rough-row set, determined entirely by \(x\bmod Q\), can be considered jointly with independent Poisson counts at an overall cost \(o(1)\) in probability.

For \(P\sim\mathrm{Poisson}(\mu)\) with \(\mu=L+O(\log L)\), put \(b=\sqrt{2L\log L}\). For every fixed \(c>0\),
\[
                  \mathbb P(P\le L-cb)=L^{-c^2+o(1)}. \tag{5}
\]
Indeed set \(k=\lfloor L-cb\rfloor\), let \(I(v)=1-v+v\log v\), and use \(\mu I(k/\mu)=c^2\log L+o(\log L)\). Chernoff gives the upper bound. For the lower bound, Stirling gives \(\mathbb P(P=k)\asymp L^{-1/2}\exp[-\mu I(k/\mu)]\). Each of the \(\lfloor\sqrt{L/\log L}\rfloor\) consecutive masses immediately below \(k\) is a constant-factor multiple or more of the mass at \(k\), because the ratio is \(\prod_{j=0}^{s-1}(k-j)/\mu\) at distance \(s\), whose log has bounded absolute value over that range. Summing this block removes the \(L^{-1/2}\) loss at exponent scale, proving (5).

A final elementary estimate controls primes outside the modeled range. Let \(B=\min(3X,H+M)\) for finite \(H\), and \(B=3X\) otherwise. With probability tending to one, every row \(x+i\), \(i<M\), has \(O(\log L)\) distinct prime divisors in
\[
              \mathcal R=\{p\le L^4\}\ \cup\ \{Y<p\le B\}. \tag{6}
\]
Indeed the sum \(\beta=\sum_{p\in\mathcal R}1/p\) is \(O(\log L)\) by Mertens, since \(\log\log B\le L+O(1)\) and \(\log\log Y=L-6\log L\). For any \(k\), the expected \(k\)th binomial coefficient of the residual divisor count on one row is at most \(C\beta^k/k!\). To see this sum over distinct subsets of \(k\) primes in (6). Products exceeding \(3X\) cannot divide any row. For products \(n\le3X\), the divisor probability in an interval of length \(X+O(1)\) is at most \(C/n\), since the rounding term is also \(O(1/n)\) in this range. Choosing \(k=K\log L\) for sufficiently large fixed \(K\) makes this estimate \(O(L^{-3})\) by the factorial bound. Union over \(M=O(L)\) rows proves (6).

## 3. The two second-order inequalities

Fix \(0<\epsilon<1/2\), with \(b\) as in (5). For the lower inequality set \(m_-=\lfloor L-(1+\epsilon)b\rfloor\). By §1, (5) with \(c=1+\epsilon/2\), and the union bound over \(m_-\le M\) rows, with probability \(1-o(1)\) every such row has at least \(m_-\) prime factors in the modeled range. These primes exceed \(m_-\), so no one is shared by different rows. Choose one distinct prime for each grid cell, as in Erdős's CRT construction. Their product is at most \(Y^{m_-^2}\le H\) when \(H<\infty\), since \(m_-^2\le L^2\) and \(Y=\min(X,H)^{1/L^6}\). Choose a solution \(y\) with \(y\ge x\) and, if \(H\) is finite, \(y\le x+H\); then every grid gcd exceeds one. Thus \(f_H(x)>m_-\) with high probability.

For the upper inequality set \(m_+=\lceil L-(1-\epsilon)b\rceil\). By (4), there are \(\gg L/\log L\) rough rows \(i<m_+\) with high probability. For \(c=1-\epsilon/2<1\), the independent-model probability in (5) of \(N_i\le L-cb\) is \(L^{-c^2+o(1)}\). Its product with the rough-row count tends to infinity, so with high probability at least one rough row has \(N_i\le L-(1-\epsilon/2)b\). This transfers to the original joint law by §1. Simultaneously (6) holds for all rows.

In this row, for any allowed \(y\), a prime divisor common to the row \(x+i\) and a **different** column argument \(y+j\) is at most \(B\), since it divides the difference of the two arguments and is itself at most \(x+i\le3X\). Within the block of \(m_+\) columns, each prime divisor greater than \(m_+\) can block at most one column. Their useful number is at most \(N_i+O(\log L)\) by (6), while the smaller prime divisors are all greater than \(z\) by roughness. Their number is \(O(\log L)\) by (6), so they can block at most \(O((m_+/z+1)\log L)=o(b)\) columns. At most one column equals the row argument, which adds at most one more blocked column. In total at most \(L-(1-\epsilon/2)b+o(b)<m_+\) columns can be blocked, uniformly in \(y\). Thus \(f_H(x)\le m_+\) with high probability. Both inequalities for fixed \(\epsilon\) prove (1).

For \(H=\infty\), \(\log\log x=L+o(1)\) uniformly on the dyadic sampling block, and the result in natural density follows by dyadic decomposition as in the first-order note. The dependence on \(\min(X,H)\) does not assert any improved bound on worst-case \(x\).
