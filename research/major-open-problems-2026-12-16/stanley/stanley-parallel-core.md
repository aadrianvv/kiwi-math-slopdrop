# Quadratic cogirth for a spanning parallel-pair core

This is a sufficient condition for Stanley's 1977 matroid conjecture. The conclusion also controls the entire first-difference sequence, not merely its first half.

## 1. Statement

Let \(M\) be a finite matroid of rank \(r\ge2\), with loops deleted. Suppose some spanning restriction \(M|U\) admits a partition into parallel pairs and has cogirth
\[
 c(M|U)\ \ge\ 512(r+1)^2 .
 \tag{1}
\]
Several pairs can be in the same parallel class. There are no restrictions on the other elements of \(M\) or on representability. In particular, (1) holds if a spanning restriction of cogirth at least \(768(r+1)^2\) has every parallel class of size at least two: retain the largest even number in each class. This keeps at least two thirds of every hyperplane complement since it preserves the simplification.

**Theorem.** Under (1), writing \(H_M(z)=(1-z)^r\sum_{I\text{ independent in }M}(z/(1-z))^{|I|}\), the coefficients of \((1-z)H_M(z)\) through degree \(r\) form an O-sequence. Consequently the coefficients of \(H_M\) form a pure O-sequence.

**Context.** We use the shifted-series, Mason and compression methods of Cinna Davis's [cogirth](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/cogirth/) and [dense-flat](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/flat/) proofs. Her [half-weight criterion](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/half/) can use far smaller supports, but requires small simultaneous weights on proper cyclic flats. For a paired restriction every flat thereof is cyclic; the half-weight condition is not automatic. For instance, take any direct sum of two positive-rank, sufficiently highly doubled matroids: the two complementary proper cyclic flats cannot both have weight below half. This example only explains the distinction of hypotheses; direct sums themselves may have easier proofs. The general polynomial cogirth result in this project has threshold \((2r)^{256}\) with no pairing assumption. Here we pay only a quadratic threshold on the specified core, by comparing adjacent logarithmic remainders rather than bounding the two shifted series separately. We do not obtain a quadratic threshold for simple matroids.

## 2. A Macaulay margin

For \(j\ge2\) and a positive integer \(H\), put \(T=(j!H)^{1/j}\). If \(T\ge500j^2\), then the Macaulay bound satisfies
\[
 \frac{(j+1)H^{\langle j\rangle}}{H}
 \ \ge\ T+\frac{j-1}{2}-.34.
 \tag{2}
\]
In fact write the Macaulay expansion \(H=\sum_{\ell=b}^j\binom{k_\ell}{\ell}\), with \(k_j>\cdots>k_b\ge b\). Here \(H^{\langle j\rangle}=\sum_{\ell=b}^j\binom{k_\ell+1}{\ell+1}\) and, for \(m=k_j+1\), \(H<\binom mj\). The arithmetic-geometric mean inequality gives \(T\le m-(j-1)/2\). The left hand side in (2) is a weighted average of \((j+1)(k_\ell+1)/(\ell+1)\), the leading entry being \(m\).

Bound the losses below \(m\) against the leading weight \(\binom{m-1}j\), a lower bound for \(H\). For \(\ell=j-1\), put \(y=(k_{j-1}+1)/m\) if this term is present. The relative weight is at most \(j y^{j-1}/(m-j)\) by factorwise comparison with \(\binom{m-1}{j-1}\). The loss is therefore at most
\[
 \frac{mj}{m-j}\ \max_{0\le y\le1} y^{j-1}(1-(j+1)y/j)_+
 =\frac{m}{m-j}\left(\frac{j-1}{j+1}\right)^{j-1}
 \le\frac{m}{3(m-j)}.
\]
The remaining terms together cost at most \(m\rho^2/(1-\rho)\) for \(\rho=j/(m-j)\), by successive binomial ratios at upper index \(m-1\). Since \(m\ge500j^2\), these losses sum to less than \(.34\). This proves (2).

## 3. Contraction counts

For any independent \(A\subseteq E(M)\setminus U\), put \(q=r-|A|\) and \(P_A=(M/A)|U\), of rank \(q\) because \(U\) spans. Write \(F_i\) for its number of independent \(i\)-sets, and set
\[
 G_{A,i}=[z^i] (1-z)^{r+1}\sum_{h=0}^q F_h(z/(1-z))^h
 =\sum_{h=0}^i(-1)^{i-h}\binom{r+1-h}{i-h}F_h,\quad 0\le i\le q.
 \tag{3}
\]
We write \(G_i=G_{A,i}\) while \(A\) is fixed. Each independent \(h\)-set in \(P_A\) with \(h<q\) has at least \(\lambda=512(r+1)^2\) possible extensions: its closure there lies in a proper flat of \(M|U\), by taking the closure in \(M\) together with \(A\) and intersecting with \(U\).

Thus \((h+1)F_{h+1}\ge\lambda F_h\). The same inequality holds for the differences \(D_h\) of the counts for \(P_{A'}\) minus those for \(P_A\), if \(A'\subseteq A\) and \(h<q\). Indeed every independent set in \(P_{A'}\) lost in \(P_A\) stays lost under extension. In (3) the unsigned term at \(h-1\) is at most \(h(r+2-h)/((i-h+1)\lambda)\) times the term at \(h\), for either sequence, also when a term is zero. Consequently
\[
 0<G_{A,i}\le G_{A',i}\quad(0\le i\le q).
 \tag{4}
\]

After contraction each pair consists of two loops or two parallel nonloops. Retain one element of each surviving pair to form a matroid on \(p\) elements, still allowing parallels. Its independent counts are \(2^{-i}F_i\). For \(0\le \ell<q\) define
\[
 A_\ell=(\ell+1)F_{\ell+1}/F_\ell.
\]
The indexed numbers \(A_\ell\) are distinct notation from the set \(A\). By [Mason's ultra-log-concavity theorem](https://arxiv.org/abs/1811.01600), \(A_\ell/(p-\ell)\) is nonincreasing. In particular \(A_0=2p\), \(A_\ell\ge\lambda\), and for \(1\le j<q\) we have, with \(x=A_j\),
\[
 \Lambda=\log\frac{(j!F_j)^{1/j}}{x}
 =\frac1j\sum_{\ell=0}^{j-1}\log\frac{A_\ell}{x}
 \ge \frac1j\sum_{\ell=0}^{j-1}\frac{j-\ell}{p}
 =\frac{j+1}{2p}.
\]
It follows that
\[
 x\Lambda\ge .99(j+1).
 \tag{5}
\]
Indeed if \(x\ge.99A_0\) this is direct, and otherwise \(x\Lambda\ge x\log(100/99)/j\ge .01\lambda/j\).

## 4. Adjacent corrections

Fix \(1\le j<q\), keep the notation in (5), and define
\[
 a_0=0,\quad a_i=\frac{i(r+2-i)}{A_{i-1}}\quad(1\le i\le j+1),
 \qquad D=\frac{r+1}{x},\quad \delta=(j+1)D\le1/512 .
\]
Then \(0\le a_i\le\delta\). Directly from (3),
\[
 \theta_i=\frac{G_i}{F_i}
 =\sum_{k=0}^i\frac{(-1)^k}{k!}\prod_{v=0}^{k-1}a_{i-v},
 \qquad 1-a_i\le\theta_i\le1.
\]
Write \(u_i=\theta_i-1+a_i\), \(R_i=\log\theta_i+a_i\). The alternating estimate and the logarithmic series give \(0\le u_i\le\delta^2/2\), \(|R_i|\le2\delta^2\).

For \(0\le v\le j\),
\[
 |a_{j+1-v}-a_{j-v}|\le D+\delta(v+1)\Lambda .
 \tag{6}
\]
The change in numerator costs at most \(D\). For \(v<j\) the reciprocal change costs at most \(\delta\log(A_{j-1-v}/A_{j-v})\), since \(1-1/t\le\log t\) for \(t\ge1\). This logarithm is at most \(\log(A_{j-1-v}/x)\le j\Lambda/(j-v)\le(v+1)\Lambda\) by monotonicity and the sum defining \(\Lambda\). When \(v=j\) use \(a_0=0\).

Compare the products defining \(u_{j+1},u_j\) one factor at a time; the final missing product at \(k=j+1\) for \(u_j\) can be included as zero using \(a_0\). By (6),
\[
\begin{aligned}
 |u_{j+1}-u_j|
 &\le\sum_{k\ge2}\frac{\delta^{k-1}}{k!}
   \left(kD+\tfrac12 k(k+1)\delta\Lambda\right)\\
 &=(e^\delta-1)D+\delta((1+\delta/2)e^\delta-1)\Lambda\\
 &\le 2\delta D+2\delta^2\Lambda .
\end{aligned}
\]
On \([1-\delta,1]\), the derivative of \(\log t-t\) is at most \(\delta/(1-\delta)\) in absolute value. Since \(|\theta_{j+1}-\theta_j|\le(1+2\delta)(D+\delta\Lambda)\), we obtain
\[
 |R_{j+1}-R_j|\le 4\delta D+4\delta^2\Lambda .
 \tag{7}
\]
In particular the correction to adjacent ratios is much smaller than the crude separate errors in (3).

## 5. Macaulay transitions and the ideal

For \(T'=(j!G_j)^{1/j}\), \(x'=(j+1)G_{j+1}/G_j\),
\[
\begin{aligned}
 \log(T'/x')
 &=\Lambda+a_{j+1}-(1+1/j)a_j+(1+1/j)R_j-R_{j+1}\\
 &\ge (1-4\delta^2)\Lambda-\frac{j+1}{x}-4\delta D-2\delta^2/j\\
 &\ge (1-4\delta^2)\Lambda-
 \left(1+\frac8{512}\right)\frac{j+1}{x}
 \ge -.026\frac{j+1}{x}.
\end{aligned}
\]
Here the leading \(a\)-terms cancel up to \(-(j+1)/x\) because \(A_{j-1}\ge x\). The other bounds use (7), \(x\ge512(r+1)^2\) and (5). As \(x'\le x/(1-\delta)\), this gives \(x'-T'\le .027(j+1)\). Also \(T'\ge(1-\delta)x\ge500j^2\). For \(j\ge2\), \(.027(j+1)\le(j-1)/2-.34\), so (2) gives \(G_{j+1}\le G_j^{\langle j\rangle}\). For \(j=1\), use \(F_2\le\binom{F_1}2\) in (3) to obtain \(G_2\le\binom{G_1+1}2\) directly.

By Macaulay's theorem the \(G_{A,i}\), beginning at 1 and truncated at \(q\), are realized by a colex-compressed monomial order ideal \(V_A\). For \(q=0\) take just 1. Use one common ordered alphabet of \(G_{\varnothing,1}=|U|-r-1\) letters. By (4), \(V_A\subseteq V_{A'}\) for \(A'\subseteq A\). Adjoin one distinct letter for each element outside \(U\), and take all
\[
 v\prod_{e\in A} x_e^{k_e},\qquad v\in V_A,\quad k_e\ge1,\qquad
 \deg v+\sum_{e\in A}k_e\le r,
\]
over all independent \(A\subseteq E(M)\setminus U\). These are disjoint by outside support, and divisor-closed by nesting. Their degree counts through degree \(r\) come from
\[
 \sum_A (z/(1-z))^{|A|}\sum_{i=0}^{r-|A|}G_{A,i}z^i
 \equiv (1-z)H_M(z)\pmod {z^{r+1}},
\]
by (3) and partitioning independent sets by their outside part. Finally allow all powers of one fresh letter subject to total degree at most \(r\); the counts telescope to the coefficients of \(H_M\), and every monomial extends to degree \(r\). This proves the theorem.
