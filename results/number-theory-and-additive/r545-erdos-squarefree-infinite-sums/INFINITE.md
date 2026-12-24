# One infinite set with squarefree sums and \(\gg(\log x\log\log x)^2\) terms up to every large \(x\)

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r545.md). This is not peer review or formal verification.

Research draft, 14 December 2026. Construction-side progress on [Erdős #1103](https://www.erdosproblems.com/1103). We include the diagonal sums.

**Theorem.** There is one infinite \(A\subseteq\mathbb N\) with \(A+A\) contained in the squarefree integers and
\[
 |A\cap[1,x]|\gg (\log x)^2(\log\log x)^2
 \qquad\text{for all sufficiently large }x.
\]
Equivalently for existence, its increasing enumeration can be made to satisfy
\(a_n\le\exp(C\sqrt n/\log n)\) for all large \(n\).

[Erdős (1981), p. 179](https://users.renyi.hu/~p_erdos/1981-33.pdf#page=9) discussed exponential growth of an infinite squarefree-sum sequence and asked how fast it must grow. We do not decide polynomial growth or the optimum. [Konyagin (2004), Theorem 3 and §6](https://doi.org/10.1070/IM2004v068n03ABEH000486) gives a finite construction of size \(\gg(\log x)^2\log\log x\), using random orientations of residue pairs and a signed second moment. [Van Doorn and Tao, arXiv v1, Theorem 7](https://arxiv.org/html/2512.01087v1#S1.SS3) prove a subexponential infinite construction, and [their §1.3 in v2](https://arxiv.org/html/2512.01087v2#S1.SS3) suggests the one-set Konyagin scale. [Hu, July 2026](https://github.com/hxypqr/squarefree-pairwise-sums/blob/main/paper/Xiyu_Hu_squarefree_pairwise_sums.tex), gives an infinite construction at the \((\log x)^2\) scale. [Y. Zhang's note of 1 December 2026, §§1–3](https://github.com/mxym/math/blob/4dfa93754826d4951657d1b243ea0e52679f1577/research/euclidean-tensor-geometry/theoretical-cryptography/erdos1103-one-infinite-set-with-squarefree-sums.md) states and gives a proof of the one-set Konyagin scale, including the local law at oriented primes dividing a progression modulus.

The gain here is **one additional factor \(\log\log x\)** in the counting lower bound for one infinite set. Taking \(A\cap[1,x]\) also gives the corresponding finite lower bound for [Erdős #1109](https://www.erdosproblems.com/1109); it is a direct consequence, not a separate result. The [finite selection argument](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/erdos-1109-squarefree-sums/LOWER.md) motivates the weighted selection and residue-class barriers, but is not an input. For one set the proof below uses signed unit anchors, activates future pools for a long window of simultaneous selections, and budgets the exceptional prime conflicts over the entire window. No lower-bound sieve is needed to fill the next interval.

## 1. Parameters and common small-prime choices

Let \(N_j=2^{2^j}\), \(L_j=\log N_j\),
\[
 I_j=(N_j/2,N_j]\cap\mathbb N,\quad
 Y_j=10^{-6}L_j,\quad P_j=Y_j\log L_j,\quad
 R_j=N_j^{1/10},\quad \rho_j=(P_j\log P_j)^{-1}.
\]
Begin at a sufficiently large \(j_0\). We want \(m_j=\lfloor c P_j^2\rfloor\) choices in \(I_j\) for a sufficiently small absolute \(c>0\). Take \(c\le1\); later restrictions on \(j_0\) may depend on this fixed \(c\). Here and below \(p,r\) denote primes. We use the prime number theorem, and
\[
 \sum_{p>P}(p/P)^a p^{-h}\ll_{a,h} P^{1-h}/\log P
 \qquad(h-a>1)
 \tag{1}
\]
by dyadic summation.

For every odd prime \(p\), independently allow one residue of each pair \(\{z,-z\}\) of nonzero residues modulo \(p^2\), using independent fair coins. The allowed member of the pair \(\{1,-1\}\) is denoted \(r_p\in\{1,-1\}\), the same throughout the construction. Form a preliminary pool \(U_j\subset I_j\) by requiring
* \(v\equiv1\pmod4\);
* \(v\equiv r_p\pmod{p^2}\) at odd \(p\le Y_j\);
* an allowed residue at \(Y_j<p\le P_j\).

We may fix the coins simultaneously so that for all \(j\ge j_0\),
\[
 |U_j|\ge N_j^{1-1/3000},\qquad
 \frac{|\{v\in U_j:v\equiv a\bmod q^2\}|}{|U_j|}
 \le 8\cdot2^{\omega(q)}/q^2
 \tag{2}
\]
for every squarefree \(q\le R_j\) with prime factors \(>Y_j\), every residue \(a\), and \(\omega(q)\) the number of prime factors.

Indeed, suppress \(j\), and let \(s\) count primes in \((Y,P]\), \(d\) count those also dividing \(q\), and \(\beta=\tfrac14\prod_{2<p\le Y}p^{-2}\). Condition on the anchors up to \(Y\) and the orientations at primes dividing \(q\). Incompatible classes are empty. In a compatible class the expected count \(T\) is
\[
 2^{-s+d}\left(\frac{|I|\beta}{q^2}
 \prod_{\substack{Y<p\le P\\p\nmid q}}(1-1/p^2)+O(2^s)\right).
\]
The same formula with error \(O(4^s)\) inside the parentheses holds conditional also on one eligible member \(x\) of that class surviving. To see both statements, expand the remaining local factors \(1-1_{v\equiv0}\), adding \(1_{v\equiv x}-1_{v\equiv -x}\) in the conditional count, all modulo the corresponding \(p^2\); count each term by CRT with rounding error at most one. Summing the conditional expectation against the survival probabilities gives \(\operatorname{Var}T\ll\mathbb E T\cdot2^{-s+d}4^s\), still under the initial conditioning. The chance that some count differs from its main term by more than half that term is \(\ll 4^s R^5/(N\beta)\), by Chebyshev and summation over \(q,a\). This also holds without conditioning. Since \(s\le2\cdot10^{-6}L\) and \(\beta\ge N^{-4\cdot10^{-6}}\) eventually, these failure probabilities are summable in \(j\). The main term at \(q=1\) and the ratio to it give (2), so we fix a successful common orientation.

## 2. When to start a pool

We work up to any finite last stage \(J\ge j_0\). Put
\[
 h_j=\max(j_0,\lfloor j/3\rfloor).
\]
The pool for \(j\) starts immediately **before** the selections of stage \(h_j\), stays active through the selections of stage \(j\), then retires. Pools starting at the same time are initialized from the same earlier history. At initialization discard from \(U_j\)
* \(v\equiv0\) or \(-r_p\bmod p^2\) for any \(p>P_j\);
* any \(v\) with \(v+x\) not squarefree for an already chosen \(x\) from stages \(i<h_j\).

Thus every candidate is 1 modulo 4, is squarefree, and avoids \(-r_p\) for **every** odd prime. These assertions hold at smaller primes by the initial orientation. They ensure squarefree doubles and, for every earlier \(x\), automatic compatibility at all odd \(p\le Y_j\). This is the point of anchoring. The count of earlier \(x\)'s is
\[
 \sum_{j_0\le i<h_j}m_i\ll L_j^{2/3}j^2,
\]
also when the sum is empty. For each \(x\) the proportion discarded is at most
\[
 O\left(\sum_{Y_j<p\le R_j}p^{-2}
  +\frac{N_j/R_j+\sqrt{2N_j}}{|U_j|}\right)
 \ll\frac1{Y_j\log Y_j},
\]
using (2) and trivial counting up to \(\sqrt{2N_j}\). The first discard rule costs at most twice this bound, since \(r_p=\pm1\) and \(v>1\). The combined loss is \(o(1)\), uniformly over the history.

Give the remaining vertices equal weights of total 1. For the active pool \(j\) write \(w_j(v)\) for the current weights, \(W_j\) for their total, \(M_{j,q,a}\) for their sum in a class \(a\bmod q^2\). At initialization we have
\[
 \max_v w_j(v)\le N_j^{-1+1/2000},\qquad
 M_{j,q,a}\le 16\cdot 2^{\omega(q)}/q^2
 \tag{3}
\]
in the range of (2).

## 3. Selection and moving bounds

At each of the \(m_i\) steps of stage \(i\), sample \(X\) from pool \(i\) with probabilities \(w_i(x)/W_i\). Condition throughout a step on the entire pre-sampling history. In each active pool \(j\) (\(h_j\le i\le j\)), define the monitored primes
\[
 \mathcal P_{ij}=\{p:\max(P_i,Y_j)<p\le R_i\}.
\]
Smaller primes are harmless: those \(\le Y_j\) by the anchor and the condition modulo 4, and the remaining ones \(\le P_i\) by the common orientation. Notice \(Y_j<R_i\) for large \(j_0\), since \(j\le3i+2\). Put
\[
 d_{j,v}=\Pr\big(\exists p\in\mathcal P_{ij}:p^2\mid X+v\big).
\]
For every active pool first update to
\[
 \widehat w_j(v)=w_j(v)
 \frac{1_{\forall p\in\mathcal P_{ij},\ p^2\nmid X+v}}{1-d_{j,v}},
 \tag{4}
\]
then set the weight to zero also if \(v=X\) or if \(p^2\mid X+v\) for some \(p>R_i\). These last kills are **not** compensated. This distinction avoids needing a uniform sieve for the small sampled variable against an arbitrarily large future vertex. With the estimates below, (4) is well-defined and has conditional mean \(w_j(v)\).

Put \(b=1/16,\ \gamma=1/4+b,\ B_{i,p}=\max(1,p/P_i)^\gamma\). For squarefree \(q>1\) with prime factors \(>Y_j\), set
\[
 k=\omega(q),\quad u=\sum_{p\mid q}\log\max(1,p/P_j),\quad g=k+u,\quad
 \Delta_{i,q}=\sum_{\substack{p\mid q\\p>P_i}}B_{i,p}/p^2.
\]
Start its barrier at
\[
 H_{j,q}(0)=\frac{64\cdot 2^k}{q^2}P_j^{(k-2)_+/4}e^{u/4}.
\]
At each step of stage \(i\) multiply this barrier by \(e^{s_{ijq}}\), with
\[
 s_{ijq}=\frac{bg}{j m_i}+D_1\Delta_{i,q}.
 \tag{5}
\]
Here \(D_1\) is a sufficiently large absolute constant fixed before taking \(c\) small. Track the moduli \(q\le R_j\) in this definition. Stop at the first exit: some active \(W_j\notin[1/2,2]\) or \(M_{j,q,a}\ge H_{j,q}\) for some tracked \(q,a\). Test after each step, before retiring a pool. Initially the ratios are at most \(1/4\).

For any fixed \(p\) the accumulated exceptional drift is controlled:
\[
 \sum_{i:P_i<p}m_i B_{i,p}/p^2
 \le c\sum_{i:P_i<p}(P_i/p)^{2-\gamma}\le 3c
 \tag{6}
\]
by geometric growth. We impose \(3cD_1\le1\). Thus the barrier grows by at most \(\exp(bg+k)\) in its entire active window, with this bound multiplicative in prime factors; in particular the growth multiplier for \(qp\) divided by the one for \(q\) is at most \(\exp(1+b) \max(1,p/P_j)^b\) for a new prime \(p\).

Here are the pre-exit bounds we use, all with constants independent of \(D_1,c\) subject to the preceding restrictions:
\[
 \begin{split}
 M_{j,p,a}&\ll B_{j,p}/p^2,\qquad
 M_{j,pr,a}\ll B_{j,p}B_{j,r}/(pr)^2\quad(p\ne r),\\
 M_{j,qp,a}&\ll H_{j,q}\,P_j^{1/4}B_{j,p}/p^2\quad(p\nmid q).
 \end{split}
 \tag{7}
\]
Here \(Y_j<p,r\le R_j\), and \(q\) in the last estimate is tracked. For tracked products these follow from the barriers, including the ratio just noted. Single-prime control in pool \(i\) and (1) give \(d_{j,v}\le D\rho_i\) for an absolute \(D\). Consequently (4) is well-defined and
\[
 \max_v w_j(v)\le N_j^{-1+1/1000}
 \tag{8}
\]
up to and including the first exit, by (3) and the weight growth bound \(\exp(2D\sum_{i\le j} m_i\rho_i)\le \exp(O(D c L_j))\) with \(c\) sufficiently small. For \(R_j<q'\le R_j^2\), the mass of any class is at most \(2N_j^{1/1000}/(q')^2\) by (8), whereas the initial barrier has numerator at least \(64(q')^{1/4}/P_j^{1/2}\). This proves (7) also for untracked products, without assuming an estimate at a deeper level.

## 4. Total weights

In pool \(j\) the mass removed by monitored conflicts before normalization is deterministically \(O(\rho_i)\) by (7), since \(B_{j,p}\le B_{i,p}\). Thus the sum of (4) changes \(W_j\) by a conditionally mean-zero amount bounded by \(O(\rho_i)\). The uncompensated loss is at most
\[
 \ll N_j^{-1+1/1000}
    + \sum_{R_i<p\le R_j}B_{j,p}/p^2
    + N_j^{-1+1/1000}(N_j/R_j+\sqrt{2N_j})
 \ll N_i^{-1/20}.
 \tag{9}
\]
Here we used (7) above \(R_i>Y_j\), the trivial count above \(R_j\), (8), and the fact that the normalization factor is at most 2. The loss over a window is \(o(1)\), even deterministically.

For fixed pool \(j\) sum its mean-zero changes, stopped at global exit and padded by zeros when inactive. The sum of squared increment bounds is
\[
 \ll\sum_{i=h_j}^j m_i\rho_i^2\ll c/j
\]
because \(\log P_i\asymp i\) and \(i\ge\lfloor j/3\rfloor\). The maximal Azuma inequality and (9) give \(O(\exp(-c'j))\) for the probability of global exit through this \(W_j\), with \(c'>0\). In particular these bounds are summable.

## 5. A fiber through its active window

Fix \(j,q,a\) tracked, and a step of stage \(i\) before exit during its window. Suppress indices and write \(M,H\) for the current fiber mass and barrier. For an upper estimate, form \(\widetilde M'\) from (4) ignoring the numerator kills via primes dividing \(q\), keeping the denominators unchanged, and ignoring the extra uncompensated kills. It dominates the actual next mass \(M'\). The unmodified (4) has mean \(M\), so by (7) in pool \(i\)
\[
 0\le\mathbb E(\widetilde M'-M)\le D_0 M\Delta_{i,q},\qquad
 \widetilde M'-M\le 2D\rho_i M
 \tag{10}
\]
for an absolute \(D_0\). Indeed a given dividing prime has just one killing residue of \(X\) on the whole fiber.

For \(p\in\mathcal P_{ij}\), \(p\nmid q\), write \(F_p(z)\) for the weight in the fiber at residues \(v\equiv-z\bmod p^2\). Then \(\sum_z F_p(z)=M\), and (7) bounds \(\max_z F_p(z)\ll H P_j^{1/4} B_{j,p}/p^2\). Applying the one- and two-prime estimates of (7) to the law of \(X\) in pool \(i\) yields
\[
 \begin{split}
 \mathbb E F_p(X)^2&\ll H^2 P_j^{1/4}B_{i,p}^2/p^4,\\
 \mathbb E F_p(X)F_r(X)&\ll H^2 B_{i,p} B_{i,r}/(pr)^2\qquad(p\ne r).
 \end{split}
\]
In the latter estimate sum \(F_p(z)F_r(z')\) over both residues, using CRT and the pointwise upper bound on their joint probability. Thus by (1),
\[
 \mathbb E(\widetilde M'-M)^2
 \ll H^2\left(\rho_i^2+\frac{P_j^{1/4}}{P_i^3\log P_i}\right)
 \ll H^2\rho_i^2 .
 \tag{11}
\]
Indeed the removed mass is at most \(\sum F_p(X)\), the normalization alone costs \(O(\rho_i H)\), and \(P_j^{1/4}\le P_i^{4/5}\) for large indices since \(j\le3i+2\).

For \(Z=M/H,\ s=s_{ijq},\ \widetilde Z'=\widetilde M'/(He^s)\), a step with \(s\ge4D\rho_i\) cannot increase \(Z\). Otherwise, for \(1/2\le Z<1\) and \(D_1\ge4D_0\), (10)–(11) give
\[
 \mathbb E(\widetilde Z'-Z)\le -s/8,\quad
 \mathbb E(\widetilde Z'-Z)^2\ll\rho_i^2,\quad
 \widetilde Z'-Z\le2D\rho_i.
 \tag{12}
\]
Indeed \(1-e^{-s}\ge s/2\), and \(D_0\Delta_{i,q}\le s/4\). The constant \(D_0\) was bounded independently under \(3cD_1\le1\), so we fix \(D_1\) now and take \(c\) sufficiently small.

Use the **same** \(\lambda=90jg\) for the whole window. On steps with \(s<4D\rho_i\) we have
\[
 \frac{\lambda\rho_i^2}{s}\le \frac{90 j^2 m_i\rho_i^2}{b}\ll c,\qquad
 \lambda\rho_i\ll c .
\]
Taking \(c\) smaller if necessary and using \(e^z\le1+z+2z^2\) for \(z\le1\) in (12), we have \(\mathbb E e^{\lambda(Z'-Z)}\le1\) for the actual next ratio in that range of \(Z\). The same holds in the nonincreasing steps without a size condition on \(\lambda\rho_i\).

Every entry into \(Z\ge1/2\) is at most \(2/3\) by (10). During that excursion stop at the first return below \(1/2\), global exit, or window end. Bounded optional stopping for \(e^{\lambda Z}\) gives conditional probability \(\le e^{-\lambda/3}\) of reaching 1 in the excursion, including at global exit. A jump from below \(1/2\) straight to 1 is impossible. The number of possible entry steps in the entire window is \(O(P_j^2)\le e^{3j}\) eventually. Since \(\log q\le k\log P_j+u\le jg\) for large \(j\), the chance of any fiber of pool \(j\) producing global exit is at most
\[
 e^{3j}\sum_{q\ \mathrm{tracked}}q^2 e^{-30jg(q)}
 \le e^{-12j}\sum_{q\ge2} q^{-13},
\]
using \(g\ge1\) and splitting the exponential into two halves.

## 6. Completion

The fiber and total-weight bounds are summable and their joint tail from \(j_0\) onward is less than 1 for \(j_0\) large, uniformly in \(J\). Thus there is a choice through every finite horizon without exit. All selections are distinct, and all pairs are compatible: against terms chosen before activation by the initial filtering, and against selections during activation by (4), the common small-prime constraints, and the uncompensated deletions. The initial rules guarantee squarefree doubles.

Each interval has finitely many possible blocks. Passing to a diagonal subsequence of finite constructions gives a single infinite sequence of mutually compatible blocks, of the required sizes. For \(N_j\le x<N_{j+1}\) the full block \(j\) contributes \(\gg P_j^2\gg(\log x\log\log x)^2\). Inverting this estimate gives the claimed enumeration bound.
