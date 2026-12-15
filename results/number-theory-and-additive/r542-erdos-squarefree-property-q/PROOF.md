# A fast admissible sequence with no squarefree-prefix shifts

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r542.md). This is not peer review or formal verification.

Research draft, 14 December 2026. Throughout, \(d\ge2\) is fixed; the historical case is \(d=2\). Call a positive integer \(d\)-free if it is divisible by no prime \(d\)-th power. An increasing infinite sequence \(A=(a_n)\) of positive integers is \(d\)-admissible if it misses at least one residue modulo \(p^d\) for each prime \(p\). Write \(Q_d\) for the property that there are infinitely many positive integers \(t\) with \(t+a_n\) \(d\)-free for every \(a_n<t\).

**Theorem.** There is one sequence \(A\) entirely of \(d\)-free integers, hence \(d\)-admissible, without \(Q_d\), and with
\[
 \lim_{n\to\infty}\frac{\log a_n}{n^{1/d}}=d .
\]
Moreover, \(a_{n+1}/a_n\to1\). For every sufficiently large prime \(p\) all nonzero residue classes modulo \(p^d\) occur among its first \((1+o(1))p^d\) terms.

Together with the existing [uniform tuple result, Theorem 2](../r298-power-free-prefix-returns/PROOF.md), this gives the **order**, not the optimal constant, of growth forcing \(Q_d\) under admissibility. In fact if \(\log a_n\ge C_d n^{1/d}\) infinitely often for a sufficiently large constant then \(Q_d\) holds. Apply the uniform tuple theorem with \(X=a_n\) and shifts \(a_i\), \(i<n\). Its count is asymptotic to \(X\prod_p(1-\nu_p/p^d)\), where \(\nu_p\) is the number of occupied classes. The product is \(\ge \exp(-O_d(n^{1/d}))\): for \(p\le(2n)^{1/d}\) use \(p^{-d}\), and beyond use \(\log(1-n/p^d)\ge-2n/p^d\). Thus the count tends to infinity for large \(C_d\), and all counted \(t\le a_n\) test every \(a_i<t\). This implication and the finite obstruction in the uniform tuple theorem are not new claims here. The new point is a single counterexample for **all** large shifts, with a regular asymptotic for its terms.

For \(d=2\), [Erdős (1981), p. 179](https://users.renyi.hu/~p_erdos/1981-33.pdf#page=9) defines \(Q\) using \(a_i<t\) and asks about the growth needed to force it. The modern admissibility convention and prior bounds are in [van Doorn and Tao, §1.2 and Theorems 4–6](https://arxiv.org/html/2512.01087v2#S1.SS2) ([Acta Arithmetica, 2026](https://doi.org/10.4064/aa251207-28-5)). Theorem 4 obtains sufficiency from \(\log a_n\ge C n/\log n\) infinitely often; Theorem 6 constructs a squarefree counterexample with \(\log a_n\gg\sqrt{n/\log n}\). Their maximum-density result for \(Q\) and the separate property \(P\) are not new claims here, and this is not a new solution of all of [Erdős #1102](https://www.erdosproblems.com/1102). The constant \(d\) is the prime-product scale for forcing all nonzero classes up to \(p\approx n^{1/d}\); we have not ruled out different obstructions at larger constants.

The squarefree **sumset** questions are separate: [Erdős #1103](https://www.erdosproblems.com/1103) asks about one infinite \(A\) with \(A+A\) squarefree, and [Erdős #1109](https://www.erdosproblems.com/1109) is its finite extremal analogue. Such an infinite sumset construction would give \(Q\), by taking every \(t\in A\), not an obstruction to \(Q\).

## 1. Almost simultaneous injections

We first prove the construction step. Put
\[
 \alpha=1/100,\quad \ell_j=\log j,\quad
 \delta_j=\ell_j^{-\alpha},\quad e_j=\delta_j/100,\quad
 X_j=\exp((d-\delta_j)j^{1/d}).
\]
At all sufficiently large indices \(j\) we can choose \(d\)-free integers
\[
 x_j\in I_j=[X_j,(1+1/j)X_j]
 \tag{1}
\]
such that for every prime \(p\) the \(x_j\)'s in its active range
\[
 \delta_p p^d\le j\le (1-\delta_p)p^d
 \tag{2}
\]
are distinct modulo \(p^d\). Here and below the subscript \(p\) on \(\delta,e\) means substituting \(p\), not \(p^d\), in the preceding definitions.

The proof uses weighted sampling with residue-class bounds, as in the construction of large sets with squarefree pair sums. Here the forbidden relation is **equality** of residues, and a fixed prime operates through almost \(p^d\) choices. Keeping merely an unspecified constant times the original marginal at that prime would not give the needed near-saturation. Instead we track the reciprocal of a slightly accelerated number of unused classes.

Let \(S_j\) be the primes for which (2) holds. For all sufficiently large \(j\),
\[
 p\in S_j\ \Longrightarrow\quad
 j^{1/d}<p<j,\qquad p^d\le j\ell_j^\alpha,\qquad e_j\le e_p .
 \tag{3}
\]
Indeed \(p^d/(\log p)^\alpha>p\) eventually. Start at a large \(j_0\) and work up to an arbitrary finite \(J\ge j_0\). Initialize the candidate pool for \(j\) just before choice number
\[
 h_j=\max(j_0,\lfloor j\ell_j^{-\alpha}\rfloor),
\]
and keep it active through choice \(j\). If \(p\in S_j\), every earlier choice at this prime occurs within that window by (3).

Start the pool with uniform weights on the \(d\)-free members of \(I_j\), total 1. Track each squarefree \(q>1\) made from primes in \(S_j\), with \(q\le R_j=X_j^{1/(4d)}\). Denote the current total weight by \(W_j\) and the mass of a class \(a\bmod q^d\) by \(M_{j,q,a}\). For \(k=\omega(q)\) the initial masses satisfy
\[
 M_{j,q,a}\le(1+e_j)^k/q^d,\qquad
 \max_v w_j(v)\ll j/X_j.
 \tag{4}
\]
Indeed a fiber zero modulo any \(p^d\) for \(p\mid q\) is empty. Otherwise Möbius inversion counts the \(d\)-free members as
\[
 \frac{X_j}{j q^d\zeta(d)}\prod_{p\mid q}(1-p^{-d})^{-1}
       +O_d(X_j^{1/d}).
\]
For each inversion variable coprime to \(q\) use CRT and \(O(1)\) rounding; the tail of the main sum above \((2X_j)^{1/d}\) is absorbed by the same error. Apply this also at \(q=1\). In our range \(q^d\le X_j^{1/4}\) the relative error is exponentially small in \(j^{1/d}\), and \(p^{-d}<1/j\) for \(p\in S_j\).

## 2. Weights and the remaining-class bound

At step \(i\), choose \(x_i\) from its own pool with probabilities \(w_i(x)/W_i\). All one-step expectations and probabilities are conditional on the entire past. In every active pool \(j\ge i\), kill \(v\) if
\[
 v\equiv x_i\pmod{p^d}\quad\text{for some }p\in S_j\cap S_i .
\]
If the conditional chance of this event is \(d_{j,v}\), use the update
\[
 w'_j(v)=w_j(v)\frac{1_{v\ {\rm not\ killed}}}{1-d_{j,v}} .
 \tag{5}
\]
Then retire pool \(i\) after the step. The common update, including for the pool just used, simplifies the estimates. All choices are in disjoint intervals, by the mean value theorem applied to \((d-\delta_j)j^{1/d}\) for large \(j\).

At the start of step \(i\) put
\[
 \tau_p(i)=\#\{t:j_0\le t<i,\ p\in S_t\},\qquad
 D_p(i)=p^d-(1+16e_p)\tau_p(i).
\]
By (2), \(D_p(i)\ge\delta_p p^d\) for all relevant (sufficiently large) primes, since \(\tau_p(i)\le (1-2\delta_p)p^d+1\). For a pool \(j\) and a product \(q\) as above define
\[
 H_{j,q}(i)=
 j^{(k-2)_+/(4d)}\exp\{e_j k(i-h_j)/j\}
 \prod_{p\mid q}\frac{1+4e_p}{D_p(i)} ,
 \qquad (z)_+=\max(z,0).
 \tag{6}
\]
Use the same formula at \(i+1\) after the update. Stop at the first exit through
\[
 |W_j-1|\ge e_j\quad\text{or}\quad M_{j,q,a}\ge H_{j,q}
\]
for any active pool and tracked fiber; test after each step, before retirement. Initially all relevant \(\tau_p(h_j)=0\), and by (4) each normalized fiber mass is \(\le 1-2e_j\) for large \(j_0\).

In the estimates that follow constants may depend on \(d\), fixed throughout. Put \(B_j=\ell_j^\alpha\) and \(\rho_j=j^{-1+1/d}\ell_j^{-1+\alpha}\). Before exit we have
\[
 \begin{split}
 M_{j,p,a}&\ll B_j/p^d,\qquad M_{j,pr,a}\ll B_j^2/(pr)^d\quad(p\ne r),\\
 M_{j,qp,a}&\ll H_{j,q}\,j^{1/(4d)} B_j/p^d\quad(p\nmid q)
 \end{split}
 \tag{7}
\]
for \(p,r\in S_j\) and tracked \(q\). For tracked products these are immediate from (6). Single-prime control in pool \(i\) and (3) give \(d_{j,v}\ll\rho_i\), by
\(\sum_{p>y}p^{-d}\ll y^{1-d}/\log y\), a consequence of the prime number theorem. Thus (5) is well-defined, and over its whole window the largest vertex weight in pool \(j\) is at most
\[
 O(j/X_j)\exp\left(O\left(\sum_{i=j_0}^j \rho_i\right)\right)=X_j^{-1+o(1)}
\]
because the sum is \(O(j^{1/d}\ell_j^{-1+\alpha})\). Consequently (7) also holds when \(q'=qp>R_j\). Indeed \(q'\le R_j^2\), and the mass in a class is at most \(X_j^{o(1)}/(q')^d\) by counting integers. The numerator of its formal barrier (6), after multiplying by \((q')^d\), is at least \(j^{(\omega(q')-2)_+/(4d)}\ge X_j^{1/(20d)}\) eventually: use \(\log p\le (1/d+o(1))\log j\) from (3) and \(q'>X_j^{1/(4d)}\). This supplies the next level without any induction past the cutoff.

We also need the sharp version for the sampled vertex. At an active prime \(p\in S_i\), the chance that \(x_i\) lies in any one prescribed class is at most
\[
 \frac{(1+4e_p)\exp(e_i)}{(1-e_i)D_p(i)}
 \le \frac{1+8e_p}{D_p(i)}
 \tag{8}
\]
by (3), (6), and the control on \(W_i\).

## 3. Simultaneous estimates

For \(h_j\le i\le j\) write \(R_*^2=j^{-1}\ell_j^{-2+3\alpha}\); we have
\[
 \rho_i^2\ll R_*^2
 \tag{9}
\]
by \(i\ge j/(2\ell_j^\alpha)\), \(\log i\sim\ell_j\), and \(d\ge2\). In pool \(j\) the mass killed before reweighting is \(O(\rho_i)\) deterministically by the first estimate of (7), since \(B_j\ll B_i\) and every monitored \(p>i^{1/d}\). The reweighting changes the total by at most the same order. Thus \(W_j\) is a martingale with jumps \(O(\rho_i)\). The maximal Azuma inequality for this martingale stopped at global exit, with zero increments when inactive, gives probability
\[
 \ll\exp(-c_d e_j^2/(j R_*^2))=\exp(-\Omega_d(\ell_j^{2-5\alpha}))
 \tag{10}
\]
of exit through this \(W_j\). The bound is summable in \(j\).

Fix an active tracked fiber \(j,q,a\); suppress indices and write \(M,H\) for its current mass and barrier, \(Z=M/H\). For an upper estimate on the updated mass, compute \(\widetilde M'\) by (5) ignoring the numerator kills by primes dividing \(q\), without altering the denominators. It dominates the actual \(M'\). For every \(p\mid q\) in \(S_i\), a single residue of \(x_i\) would kill the entire fiber. Since the unmodified update has mean \(M\), by (8)
\[
 \mathbb E\widetilde M'\le M
 \left(1+\sum_{\substack{p\mid q\\p\in S_i}}\frac{1+10e_p}{D_p(i)}\right).
 \tag{11}
\]
Indeed restoring a killed vertex costs at most a factor \(1+O(\rho_i)\) of its weight, and \(\rho_i=o(e_p)\) uniformly in \(p\in S_i\).

Put \(\beta=e_j k/j\) and denote the next barrier by \(H'\). Its ratio to \(H\) is exactly
\[
 \frac{H'}{H}=\exp(\beta)
 \prod_{\substack{p\mid q\\p\in S_i}}
 \left(1-\frac{1+16e_p}{D_p(i)}\right)^{-1}.
\]
Thus for \(\widetilde Z'=\widetilde M'/H'\), (11) yields \(\mathbb E\widetilde Z'\le e^{-\beta}Z\). Here we use \(\prod(1-y_p)^{-1}\ge1+\sum y_p\) for \(0\le y_p<1\). This is the role of the accelerated clock.

For the remaining monitored primes \(p\in S_j\cap S_i,\ p\nmid q\), let \(F_p(z)\) be the mass within the fiber in the class \(z\bmod p^d\). Then \(\sum_z F_p(z)=M\) and (7) gives
\(\max_z F_p(z)\ll H j^{1/(4d)} B_j/p^d\).
From the single and joint class bounds in the sampling pool \(i\), using \(W_i\ge1/2\) and CRT for different primes,
\[
 \begin{split}
 \mathbb E F_p(x_i)^2 &\ll H^2 j^{1/(4d)}B_j B_i/p^{2d},\\
 \mathbb E F_p(x_i)F_r(x_i)&\ll H^2 B_i^2/(pr)^d\quad(p\ne r).
 \end{split}
\]
In the second line sum \(F_p(z)F_r(z')\) over both residues after bounding their joint probability. Hence
\[
 \mathbb E(\widetilde M'-M)^2
 \ll H^2\left(\rho_i^2+
       \frac{j^{1/(4d)} B_j B_i\, i^{-2+1/d}}{\log i}\right)
 \ll H^2\rho_i^2.
 \tag{12}
\]
Indeed the raw removed mass is at most \(\sum_pF_p(x_i)\), the normalization alone changes \(M\) by \(O(\rho_i H)\), and \(\sum_{p>i^{1/d}}p^{-2d}\ll i^{-2+1/d}/\log i\). The ratio of the extra term to \(\rho_i^2\) is \(O(j^{1/(4d)}i^{-1/d}\log i)=o(1)\).

The deterministic upper increment for \(\widetilde M'\) is \(O(\rho_i M)\). If \(H'/H\) exceeds \(1+C\rho_i\) for sufficiently large fixed \(C\), the normalized mass cannot increase. Otherwise (9), (11)–(12) and the drift computation imply, whenever \(1-e_j\le Z<1\),
\[
 \mathbb E(\widetilde Z'-Z)\le-\beta/4,\qquad
 \mathbb E(\widetilde Z'-Z)^2\ll\rho_i^2,\qquad
 \widetilde Z'-Z\ll\rho_i .
\]
Here \(\beta\le C\rho_i\). Take \(\lambda=k\ell_j^{3/2}\) for the entire window. Then
\[
 \lambda\rho_i^2/\beta\ll\ell_j^{-1/2+4\alpha}=o(1),
 \qquad \lambda\rho_i=o(1)
\]
Here the first bound uses (9), and for the second one may use \(k\le d\log R_j/\log j=O_d(j^{1/d}/\log j)\) by (3). This gives \(\lambda\rho_i\ll j^{-1/2+1/d}\ell_j^{-1/2+3\alpha/2}=o(1)\), including when \(d=2\). By \(e^z\le1+z+2z^2\) for \(z\le1\), we have \(\mathbb E e^{\lambda(Z'-Z)}\le1\) for the actual next normalized mass \(Z'\). The same holds trivially on the nonincreasing steps.

By the upper increment bound, each entry into \(Z\ge1-e_j\) starts below \(1-e_j/2\), since \(\rho_i=o(e_j)\). Stop the exponential supermartingale at the end of this excursion, global exit, or the end of the window. Conditional on entry, the chance of reaching 1, including at global exit, is at most \(\exp(-\lambda e_j/2)\) by bounded optional stopping. A single jump from below the entry level to 1 is impossible. There are at most \(j\) possible entry times, and for a given \(k\ge1\) at most \(j^{(d+1)k}\) choices of fiber (by \(p<j\)). Hence the exit probabilities summed over fibers and times are bounded by
\[
 j\sum_{k\ge1} j^{(d+1)k}\exp(-k\ell_j^{3/2-\alpha}/200),
\]
summable in \(j\).

Together with (10) this gives positive probability of success through every finite \(J\) if \(j_0\) is fixed sufficiently large, uniformly in \(J\). By (5) and the activation times, no two chosen terms in the same active range (2) agree modulo its \(p^d\). A diagonal subsequence over finite constructions gives a single choice (1) at all indices \(j\ge j_0\) with the asserted simultaneous injections.

## 4. Sparse completion and exclusion of all large shifts

For each sufficiently large prime \(p\), at most \(2\delta_p p^d+2\) nonzero classes modulo \(p^d\) are missing from its active range: none of the chosen classes is zero and there are at least \((1-2\delta_p)p^d-1\) distinct ones. We can fill all missing classes without disturbing the choices already made.

In addition to the main term \(x_j\), use an extra term \(y_j\) at indices \(j\) where
\[
 \lfloor 100d^\alpha j/(\log j)^\alpha\rfloor>
 \lfloor 100d^\alpha (j-1)/(\log(j-1))^\alpha\rfloor .
\]
Only sufficiently large \(j\) are used. Eventually the displayed jump is at most one. These indices have density zero, but there are
\((25+o(1))\delta_p p^d\) in \([3p^d/4,p^d)\). For each sufficiently large \(p\) assign its missing classes to different such indices in this interval, one per index for that prime. Different primes may use the same index.

At index \(j\), prescribe all the assigned classes simultaneously. Their modulus \(M\), the product of their \(p^d\)'s, satisfies
\[
 \log M\le d\sum_{j^{1/d}<p\le(4j/3)^{1/d}}\log p
      \le \big(d((4/3)^{1/d}-1)+o(1)\big)j^{1/d}
\]
by the prime number theorem. All prescriptions are nonzero modulo their prime powers. Choose \(y_j\) in
\([(1+2/j)X_j,(1+3/j)X_j]\)
in the prescribed class and \(d\)-free. This is possible by the same Möbius count as in (4): its main term is \(\gg X_j/(jM)\), versus error \(O_d(X_j^{1/d})\), and \((4/3)^{1/d}-1<1-1/d\). There is no interaction condition with the main terms or other extra terms. All intervals used are disjoint and in the prescribed order eventually.

Let \(A\) be the union of the main and extra terms. There is one main term at **every** row \(j\ge j_0\); omit no later main row, take no terms in earlier rows, and start the extra terms only after their floor differences are 0 or 1 and the intervals are disjoint as above. In particular no supposition about finitely many seed terms is needed. The number of terms through row \(j\) is \(j-j_0+1+O_d(j/\ell_j^\alpha+1)\). Thus the position \(n\) of either term of row \(j\) satisfies \(n/j\to1\), and that term differs from \(X_j\) by a factor between 1 and \(1+3/j\). Consequently \(\log a_n/n^{1/d}\to d\). Furthermore, for \(F(t)=(d-(\log t)^{-\alpha})t^{1/d}\), we have \(F'(t)=(1+o(1))t^{1/d-1}\). In particular \(X_{j+1}>(1+3/j)X_j\) eventually and \(X_{j+1}/X_j\to1\). Consecutive terms either share a row or lie in adjacent rows. In either case
\[
 1<a_{n+1}/a_n\le(1+3/j)X_{j+1}/X_j\longrightarrow1.
\]

Fix a prime cutoff beyond which (2) lies wholly in the selected main rows and the patch count and assignments hold for **every** prime. This is one fixed cutoff, not a cutoff depending on the shift: all the preceding estimates for the active range, its missing residues, and the number of available indices hold as \(p\to\infty\) without restriction to a subsequence. For a large positive integer \(X_j\le t<X_{j+1}\) and every sufficiently large prime \(p\le j^{1/d}\), all nonzero classes modulo \(p^d\) are represented in rows **strictly before** \(j\), since both the active indices and the assigned extra indices are \(<p^d\). Therefore \(t+a\) being \(d\)-free for all \(a\in A,\ a<t\) forces \(p^d\mid t\) for all those primes. In particular, taking \(j=p^d\) and using the row count proves the asserted \((1+o(1))p^d\) prefix bound. For the exclusion of shifts we require the product over **all** primes above the fixed cutoff through \(j^{1/d}\), not just a subsequence. The logarithm of this product of prime powers is
\[
 d\, j^{1/d}+O_d(j^{1/d}/\log j)
\]
by the classical prime number theorem with remainder; omitting the fixed initial primes costs \(O_d(1)\) with the starting point fixed. This exceeds \(\log X_{j+1}\), since \(\delta_j=(\log j)^{-1/100}\). The product cannot divide \(t\). This excludes every sufficiently large shift and proves the theorem.
