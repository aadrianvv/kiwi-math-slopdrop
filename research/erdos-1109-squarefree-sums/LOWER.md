# Squarefree pair sums: a construction of size \((\log N\log\log N)^2\)

Research draft, 14 December 2026. Partial result on [Erdős–Sárközy's finite question](https://www.erdosproblems.com/1109). All logarithms are natural. The lower bound is meant up to an absolute positive constant.

**Theorem.** For all sufficiently large \(N\), there is a set \(A\subseteq[1,N]\cap\mathbb N\) with
\[
 |A|\gg (\log N)^2(\log\log N)^2
\]
such that every sum of two members, **including each double**, is squarefree.

Erdős and Sárközy, [Acta Math. Hungar. 50 (1987), 117–122](https://doi.org/10.1007/BF01903370), studied the maximum. Konyagin, [Izv. Math. 68 (2004), 493–520](https://www.mathnet.ru/eng/im486), [Theorem 3 and §6](https://www.mathnet.ru/links/0363d4033e1f57ee0a0a2eb13092c375/im486_eng.pdf#page=3), proved the lower bound \(\gg(\log N)^2\log\log N\). We use his small-prime random orientations and signed second moment; the new step is a weighted selection and a simultaneous system of bounds on residue-class masses, instead of a final lower-bound sieve for one vertex at a time. [Zhang's 1 December note](https://doi.org/10.5281/zenodo.24711180) states the Konyagin-scale bound for **one infinite set**; the theorem here needs only a finite set chosen separately for each \(N\). The [11 August computational work](https://www.erdosproblemaday.com/day/1109-squarefree-sumset) is about finite transition points, and [the 12 December slicing note](https://itsdavis.com/solved-conjectures/results/erdos-1109-squarefree-sumsets/slicing/) concerns the upper bound. No upper bound, optimality, or answer to either subpower or polylogarithmic upper-bound question is asserted here.

## 1. Orientation and initial mass

Put
\[
 L=\log N,\quad P=10^{-6} L\log L,\quad \rho=(P\log P)^{-1},
 \qquad R=N^{1/10}.
\]
Primes are denoted by \(p,r\). We use the prime number theorem and its elementary dyadic consequence
\[
 \sum_{p>P}\frac{(p/P)^a}{p^h}\ll_{a,h}
 \frac{1}{P^{h-1}\log P}\qquad(h-a>1).
 \tag{1}
\]
Let \(\mathcal Q\) be the squarefree positive integers \(q\le R\) all of whose prime factors exceed \(P\), including 1.

Start with integers congruent to 1 modulo 4 in \([1,N]\). For each odd prime \(p\le P\), forbid residue zero modulo \(p^2\); partition the remaining residues into pairs \(\{z,-z\}\) and permit one member of each pair by a fair independent choice, independently also across primes. Retain vertices permitted everywhere. Write \(s=\#\{2<p\le P:p\text{ prime}\}\), \(\delta=2^{-s}\), \(c_*=\tfrac14\prod_{2<p\le P}(1-p^{-2})\gg1\). For \(q\in\mathcal Q\) and a class \(a\bmod q^2\), write \(T\) for its number of retained vertices. Then
\[
 \mathbb E T=\delta(c_*N/q^2+O(2^s)),\qquad
 \mathbb E(T\mid x\text{ retained})=\delta(c_*N/q^2+O(4^s))
 \tag{2}
\]
for every initially eligible \(x\) (1 modulo 4 and not zero modulo the small prime squares). Indeed, in the conditional expectation the factor for \(y\), apart from \(\delta\) and the restriction to 1 modulo 4, is the product over these odd primes of
\[
 1-1_{y\equiv0}+1_{y\equiv x}-1_{y\equiv -x}
 \qquad\pmod{p^2}.
\]
Each expanded term is counted by CRT with error at most one. Its signed main terms sum to the displayed product in \(c_*\). The unconditional version just omits the last two indicators.

Summing the conditional identity over possible retained \(x\) in the fiber gives
\(\operatorname{Var}T\ll\mathbb E T\cdot\delta4^s\).
Consequently, with probability \(1-o(1)\), **all** these counts are between \(1/2\) and \(3/2\) times their main terms: Chebyshev and the union bound cost \(O(4^s R^5/N)=o(1)\), since \(s\le2\cdot10^{-6} L\) eventually. The expected number of retained vertices divisible by some \(p^2\) for \(p>P\) is \(O(\delta N\rho)\) by (1). By Markov we can simultaneously delete all of them and lose at most \(c_*\delta N/4\) vertices. Fix such an outcome; put equal weights on the survivors \(V\), of total mass 1. We have
\[
 w_0(v)\le N^{-1+1/2000},\quad
 \sum_{v\equiv a\bmod q^2}w_0(v)\le 8/q^2\quad(q\in\mathcal Q).
 \tag{3}
\]
All doubles in \(V\) are now squarefree. All pair sums avoid small prime squares, including 4 since both summands are 1 modulo 4.

## 2. The weighted process and barriers

Join \(x,y\in V\) when \(x=y\) or \(p^2\mid x+y\) for some \(p>P\). Use
\(m=\lfloor cP^2\rfloor\) steps, where the absolute \(c>0\) will be sufficiently small. At time \(t\), with weights \(w_t\), put
\[
 W=\sum_v w_t(v),\quad
 d_v=\frac1W\sum_{x\sim v}w_t(x).
\]
Choose \(X=x\) with probability \(w_t(x)/W\). Replace every weight by
\[
 w_{t+1}(v)=w_t(v)\frac{1_{X\not\sim v}}{1-d_v}.
 \tag{4}
\]
Thus there is no replacement of a selected vertex, and the surviving positive weights lie on vertices compatible with all choices so far. Each weight is a martingale whenever (4) is used. All probability estimates below for a single step are conditional on the full history through time \(t\), before sampling \(X\).

Write \(M_{q,a}(t)\) for the weight in the class \(a\bmod q^2\). For squarefree \(q>1\) with all primes \(>P\), put
\[
 k=\omega(q),\quad u=\log(q/P^k),\quad g=k+u,\quad
 H_q(t)=\frac{32}{q^2}\,P^{(k-2)_+/4}
 \exp\{u/4+bg t/m\},\qquad b=1/16 .
 \tag{5}
\]
Here \(z_+=\max(z,0)\). Stop on the first exit, meaning \(W\notin[1/2,2]\) or some \(M_{q,a}\ge H_q\) for \(1<q\in\mathcal Q\), and freeze after the exit. At time 0 there is no exit and \(M_{q,a}/H_q\le1/4\).

We verify the estimates making (4) well defined up to the stop. Put \(\gamma=1/4+b\), \(B_p=(p/P)^\gamma\). Before exit (5) gives
\[
 M_{p,a}\ll B_p/p^2,\qquad
 M_{pr,a}\ll B_p B_r/(pr)^2\quad(p\ne r)
 \tag{6}
\]
when the moduli are tracked (i.e. \(p,pr\le R\)). Universally, for some absolute \(D\),
\[
 d_v\le D\rho,\qquad w_t(v)\le N^{-1+1/1000}.
 \tag{7}
\]
Indeed, assuming the weight bound at a given pre-exit time, the chance of equality or a conflict via \(p>R\) is
\[
 \ll N^{-1+1/1000}\left(1+\sum_{R<p\le\sqrt{2N}}(N/p^2+1)\right)
 \ll N^{-1/12}.
 \tag{8}
\]
The single-prime estimate (6) and (1) handle all other conflicts. This gives \(D\) independent of \(0<c\le1\). The growth factor for any weight over at most \(m\) such steps is at most \(\exp(2D m\rho)\). Since \(m\rho\le cP/\log P\), taking \(c\) small gives (7) by induction from (3), also giving the weight bound at an exit step.

For any rough squarefree \(R<q'\le R^2\) (all prime factors \(>P\)), every fiber still satisfies \(M_{q',a}\le H_{q'}(t)\): by (7) it is at most \(2N^{1/1000}/(q')^2\), whereas the numerator of (5) is at least \(32(q')^{1/4}/P^{1/2}\). Thus (6) holds up to \(p,r\le R\), even when \(pr>R\). Moreover, for tracked \(q>1\), \(P<p\le R,\ p\nmid q\), (5) gives
\[
 M_{qp,a}\le H_{qp}(t)\ll H_q(t)\,P^{1/4} B_p/p^2.
 \tag{9}
\]
The extra depth allowance \(P^{1/4}\) does not occur in either estimate of (6).

## 3. Conditional second moment

Fix a tracked fiber with \(q>1\); abbreviate its mass by \(M\) and its barrier by \(H\). To upper-bound its next mass, disregard the deletions via primes dividing \(q\), **without** altering the denominators \(1-d_v\) in (4). Precisely, let \(\widetilde M'\) be computed by (4) on this fiber with equality and conflicts via \(p\nmid q\) still killing. It dominates the true next mass. As the actual next mass has mean \(M\), and the probability of any disregarded kill on this fiber is at most
\[
 \sum_{p\mid q}O(B_p/p^2)\ll k/P^2,
\]
we have
\[
 0\le\mathbb E(\widetilde M'-M)\ll Mk/P^2,\qquad
 \widetilde M'-M\le 2D\rho M.
 \tag{10}
\]
For each \(P<p\le R,\ p\nmid q\) let
\[
 F_p(z)=\sum_{\substack{v\text{ in the fiber}\\v\equiv-z\bmod p^2}}w_t(v).
\]
Then \(\sum_zF_p(z)=M\), and (9) bounds \(\max_z F_p(z)\) by \(O(H P^{1/4} B_p/p^2)\). By the single and double marginal estimates (6) for \(X\), using \(W\ge1/2\),
\[
 \begin{split}
 \mathbb E F_p(X)^2 &\ll H^2 P^{1/4} B_p^2/p^4,\\
 \mathbb E F_p(X) F_r(X)&\ll H^2 B_p B_r/(pr)^2\quad(p\ne r).
 \end{split}
\]
In the second line the preimages of any two classes intersect in a single class modulo \((pr)^2\); one sums the product of their masses \(F_p(z)F_r(z')\), not the largest such product. Therefore
\[
 \mathbb E\left(\sum_p F_p(X)\right)^2
 \ll H^2\left(\frac{P^{1/4}}{P^3\log P}+\rho^2\right)
 \ll H^2\rho^2 .
 \tag{11}
\]
The weight killed by equality or by primes \(>R\), before normalization, is at most \(H\) and has expectation \(O(H N^{-1/12})\) by (8). All denominators in (4) have reciprocals at most 2, and the normalization alone changes \(M\) by \(O(\rho H)\). We conclude
\[
 \mathbb E(\widetilde M'-M)^2\ll \rho^2 H^2.
 \tag{12}
\]

## 4. Simultaneous control

For the fixed fiber let \(Z=M/H\), \(s_0=bg/m\), and \(\widetilde Z'=\widetilde M'/(H e^{s_0})\). For \(s_0\ge 4D\rho\) there can be no increase. Otherwise (10)–(12) give, as long as \(1/2\le Z<1\) before exit,
\[
 \mathbb E(\widetilde Z'-Z)\le -s_0/8,\qquad
 \mathbb E(\widetilde Z'-Z)^2\ll\rho^2,\qquad
 \widetilde Z'-Z\le 2D\rho .
 \tag{13}
\]
Indeed \(1-e^{-s_0}\ge s_0/2\) for large \(N\), and the \(O(k/P^2)\) error is at most \(s_0/4\) on choosing \(c\) small, since \(m\le cP^2,\ g\ge k\). These choices depend only on absolute constants already fixed.

Take \(\lambda=\kappa g(\log P)^2\) for a sufficiently small absolute \(\kappa>0\). In the only nontrivial case \(s_0<4D\rho\) we have \(\lambda\rho\ll\kappa m\rho^2(\log P)^2\le O(\kappa)\), and \(\lambda\rho^2\le\kappa s_0/b\). The elementary inequality \(e^z\le1+z+2z^2\) for \(z\le1\) in (13) gives
\[
 \mathbb E\exp\{\lambda(Z'-Z)\}\le 1
\]
for the actual next normalized mass \(Z'\). This requires only an upper bound on the jumps.

Every excursion into \(Z\ge1/2\) starts at \(Z\le2/3\) for large \(N\), by the deterministic positive increment bound in (10). Conditional on such an entry before the global exit, stop the exponential supermartingale when \(Z<1/2\), any exit occurs, or time \(m\) is reached. Its chance of hitting \(Z\ge1\) at or before the global exit is at most \(e^{-\lambda/3}\) by bounded-time optional stopping. A direct jump from below \(1/2\) to 1 is impossible. Union over at most \(m\) entry times, then all fibers, costs at most
\[
 m\sum_{1<q\in\mathcal Q} q^2
       \exp\{-\kappa g(q)(\log P)^2/3\}=o(1).
\]
Indeed \(\log q=k\log P+u\le g\log P\) and \(q>P\).

Finally \(W\) is a martingale starting at 1 with jumps \(O(\rho)\): by symmetry the mass killed by the sampled \(X\) is \(W d_X\), and normalization adds at most \(2D\rho W\). Thus its stopped variance is \(O(m\rho^2)=o(1)\). The probability of an exit through \(W\) is \(o(1)\) as well. With positive probability all \(m\) choices succeed. Their distinctness, the graph rule, and the initial orientation and double check prove the theorem.
