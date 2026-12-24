# Stanley's pure O-sequence conjecture: polynomial cogirth and paving-factor trees

This package gives two separate sufficient conditions; neither asserts the unrestricted conjecture of [Stanley (1977), p.59](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9).

1. For a finite matroid of rank r≥2, if its cogirth is at least (2r)^256, its sequence of first differences of the independence h-vector is an O-sequence. Consequently the h-vector is a pure O-sequence. This is a polynomial asymptotic improvement over [Davis's 12 December 2026 large-cogirth theorem](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/cogirth/), whose threshold is exponential in r log r. Her exterior-complex and complete-layer estimates are essential credited prior work; compare [Peng–Wu, rank five, 11 December 2026](https://hexagonmath.org/2612.01255v1). The bound is not an improvement at small r. The full proof is in [the polynomial manuscript](#polynomial-cogirth-proof).
2. Take a finite tree of loopless coloopless paving factors, with distinct incident 2-sum ports forming a coindependent set of size at most each factor's rank minus one. Its independence h-vector is a pure O-sequence. This includes nonrepresentable Vámos-factor trees. The basic paving theorem [Merino et al. (2012)](https://arxiv.org/abs/1008.2031) is prior. [Wu–Peng, 11 December 2026](https://aixiv.online/abs/2612.03592) explicitly claim pointed pure ideals and network substitution for graphic/binary hosts, including 2-sum chains. Their full PDF was unavailable in the present review; no first-priority claim is made for pointed trace gluing, and the scope claimed here is the coindependent paving-factor tree, including nonbinary factors. The proofs are in [the initial bridge](stanley-two-sum-bridge.md) and [the general tree theorem](stanley-two-sum-coindependent-ports.md).

Earlier campaign simple-dual stripe cases are not included as new ranked results: [Daitch, version 2.0, 28 November 2026](https://github.com/alandaitch/stanley-corank3), Theorem A, publicly claims all corank-three matroids with simple dual (independent AI review, no human verification), covering those subsets. Also see Liu, Zenodo 23569812, October 2026, for a claimed general simple-dual theorem. Weighted-corank, interval-tightening, dual-paving and other intermediate drafts are outside this review and excluded from this ranked package.

## Polynomial cogirth proof

# A polynomial cogirth threshold for Stanley’s matroid h-vector conjecture

Research note, 16 December 2026. A partial theorem for unrestricted rank, not a solution of the full conjecture. This is the strongest cogirth bound in this campaign.

## 1. Statement and outline

Write \(M\) for a finite rank-\(r\) matroid, \(r\ge2\), deleting its loops, with \(n\) elements, cogirth \(c\) (minimum cocircuit size), \(f_i\) independent \(i\)-sets and
\[
 H(z)=\sum_{i=0}^r f_i z^i(1-z)^{r-i},\qquad
 h_i=[z^i]H(z),\qquad g_i=[z^i] (1-z)H(z).
\]

**Theorem.** If \(c\ge (2r)^{256}\), then \(g_0,\ldots,g_r\) is an O-sequence. In particular \(h(M)\) is a pure O-sequence. There is no simplicity or representability hypothesis.

This addresses Stanley’s 1977 conjecture [Cohen–Macaulay complexes](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf). The method for common dependence and very small flats in §2 is due to **Cinna Davis**, [cogirth proof](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/cogirth/), including its credits to Wu and Peng. Her project’s [overview](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/) gives the unrestricted sufficient threshold \(4r^4\max_{2\le t\le r}(r+2-t)^t\), with logarithm asymptotic to \(r\log r\). The improvement here is asymptotic, not for small ranks. We make no claim of priority clearance.

The new argument treats rare dependent tuples. We successively remove the effect of all circuits of small sizes by counting a background order ideal. A triple count and circuit elimination control the probability of extending a residual dependent tuple, on average rather than for every tuple (§§3–4). At the first substantial residual deficit, an orthogonal product-space decomposition and a greedy disjoint assignment of conditional events bound the probability that deleting a position destroys dependence (§§5–6). A relative shadow bound works inside *any* background order ideal (§7).
 
We use Macaulay’s theorem: given a feasible number of monomials in one degree, the largest feasible next layer under divisibility is attained by the first monomials in colex order. Thus to show that nonnegative counts are an O-sequence it suffices, separately for each consecutive pair, to exhibit *some* two layers whose upper-layer divisors are all present in the lower layer. The individual witnesses need not agree between pairs. We use \(m=n-r-1\) variables and write \(B_a(m)=\binom{m+a-1}{a}\). The first two counts are \(1,m\). Once all transitions are proved, take an order ideal \(U\) so obtained, and a new variable \(w\); then
\[
 \{u w^b:u\in U,\ 0\le b\le r-\deg u\}
\]
is closed under division, every member extends to degree \(r\), and its counts telescope to \(h_i\).

We will use the following generous numerical margins:
\[
 R=2r,\qquad l=256,\qquad n\ge c\ge R^l,\qquad
 K=\lfloor 3j/l\rfloor+2
 \quad\text{in the transition from } j\text{ to }s=j+1 .
 \tag{1}
\]

## 2. Two earlier criteria and the remaining transition

Fix \(1\le j<r\) and put \(s=j+1\). Write \(p_i=i!f_i/n^i\) for the probability that \(i\) independent uniform draws, with replacement, form a distinct independent tuple. As in Davis’s cogirth proof, with \(\eta=r^2/c\),
\[
 (1-\eta)f_i\le g_i\le f_i \quad(0\le i\le r).
 \tag{2}
\]
Indeed each independent set of size below \(r\) extends by at least \(c\) elements since its closure is contained in a hyperplane. In the alternating expansion for \(g_i\), the ratio of consecutive unsigned terms, from the one involving \(f_h\) to \(f_{h-1}\), is at most \(h(r+2-h)/c\le\eta\).

**Common dependence.** If \(1-p_s\ge c^{-1/2}\), this transition follows by Davis’s complete-layer argument. To recall it, \(A_i=p_{i+1}/p_i\) is nonincreasing by [Mason’s inequality](https://arxiv.org/abs/1811.01600) for \(f_i/\binom ni\) and log-concavity of \((n)_i/n^i\). We have \(A_0=1,\ A_i\ge c/n,\ p_j\ge A_j^{j-1},\ p_s\ge A_j^j\), whence
\[
 A_j/p_j^{1/j}\le p_s^{1/j^2}\le 1-\kappa,\qquad
 \kappa=c^{-1/2}/r^2 .
\]
Put \(T=(j!g_j)^{1/j}\). Then \(T\ge(1-\eta)c\), \(\eta\le\kappa/4\), so
\[
 (j+1)g_s/g_j\le T(1-\kappa)/(1-\eta)^2\le T-j .
\]
The saving in the last inequality is at least \(c\kappa/2\). For the largest \(u\) with \(B_j(u)\le g_j\), one has \(T<u+j\), so \(g_s\le uB_j(u+1)/(j+1)=B_s(u)\). This gives the two layers, as \(g_j\le B_j(m)\) by (3) below.

**Small flats on a support.** For \(U\subseteq E(M)\), \(|U|\ge n/2\), it suffices that
\[
 |H\cap U|< |U|/[j(r+2-j)]\quad\text{for every rank-}(j-1)\text{ flat }H .
\]
Here is the short verification of the support version of Davis’s estimate. Over \(\mathbb C\), quotient the polynomial ring on \(x_i,\ i\in E(M)\) by monomials with dependent support. Next quotient by \(L_a=\sum_i w_i t_i^a x_i,\ 0\le a<r\), for distinct \(t_i\), nonzero \(w_i\). These are parameters by Vandermonde on every basis; the resulting Artinian graded algebra has dimensions \(h_i\) by Stanley’s Cohen–Macaulay theorem. Further quotient by \(L_r\) to obtain an algebra \(Q\) on \(m\) degree-one generators. In every degree,
\[
 B_i(m)\ge \dim Q_i\ge g_i\qquad(0\le i\le r).
 \tag{3}
\]
If the small-flat test holds, one can arrange \(\dim Q_j=g_j\). For completeness, let \(V_b\) be the span of squarefree exterior monomials of independent \(b\)-sets, with dependent monomials set to zero. With \(d=r+2-j\), \(u_a=(w_i t_i^a)_i,\ 0\le a<d\), the complex
\[
 V_{j-b}\otimes\mathbb C[y_0,\ldots,y_{d-1}]_b,\qquad
 D=\sum_{a<d}(u_a\wedge-)\partial_{y_a},\qquad b\downarrow0
\]
squares to zero. First set weights outside \(U\) to zero, and on \(U\) take \(|U|^{-1/2}\) and the distinct \(|U|\)-th roots of unity. The \(u_a\) are orthonormal. On all exterior monomials the differential \(D_0\), with exterior monomials orthonormal and \(\|y^\alpha\|^2=\alpha!\), satisfies \(D_0^*D_0+D_0D_0^*=bI+\sum_a(u_a\wedge-)(u_a\wedge-)^*\succeq bI\) by exterior anticommutation. On independent coordinates the adjoint is unchanged. In the lost part of \(D_0 X\) each target has at most \(j\) contributions, each source can lose at most \(\max_H|U\cap H|\) nonzero terms, and each lost term from a polynomial \(P\) has squared norm at most \(db\|P\|^2/|U|\) by Cauchy–Schwarz. Thus exactness holds at \(b>0\), and persists under sufficiently small nonzero outside weights by nonvanishing minors. Take outside \(t_i\) distinct from one another and from the roots.

The degree-zero-position cokernel has dimension \(\sum_b(-1)^b\binom{d+b-1}b f_{j-b}=g_j\). It surjects onto \(Q_j\) by mapping an increasing \(e_I\) to \(x_I\) times the Vandermonde in \(t_i,\ i\in I\): wedging a \((j-1)\)-set \(J\) by \(u_a\) contributes a linear combination of forms through \(L_r\) via the polynomial \(t^a\prod_{i\in J}(t-t_i)\), up to a common sign and factor. Repeated factors in degree \(j\) can be eliminated in favour of larger supports using the first \(r\) forms restricted to the old support, proving surjectivity. Hence \(\dim Q_j=g_j\), and standard monomials of \(Q\) witness the transition by (3).

From now on
\[
 1-p_s<c^{-1/2}\le R^{-l/2}.
 \tag{4}
\]
If the small-flat test fails on \(U=E(M)\), a rank-\((j-1)\) flat contains at least \(n/r^2\) points since \(j(r+2-j)\le r^2\). The probability that \(j\) draws are inside this flat is at least \(R^{-2j}\), and all such tuples fail independence. For \(j<l/6\) this contradicts (4). We may henceforth assume \(j\ge l/6\), so \(j\ge43,\ K\le15j/l,\ K-1\le9j/l\). In particular
\[
 2\le K<j,\qquad 16(K-1)/(s-K)\le144/(l-15)< 2/3.
 \tag{5}
\]

## 3. The background and the averaged extension bound

Consider a stage \(2\le k\le K\). Let \(\mathcal P\) consist of **all** circuits of size less than \(k\), called peeled circuits. We will maintain
\[
 N=|\mathcal P|\le 2n/3.
\]
At \(k=2\) there are none. A background face is a subset containing no peeled circuit; it need not be independent. A residual set is a dependent background face, so all its circuits have size at least \(k\). Write \(A_i\) for the number of residual \(i\)-sets, \(F_i\) for the indicator that an ordered \(i\)-tuple has distinct entries with residual underlying set, and \(\alpha_i=\mathbb E F_i=i!A_i/n^i\) under independent uniform draws with replacement.

**Background counts.** There is an order ideal in \(m\) variables with degree-\(i\) counts \(g_i+d_i\), \(0\le i\le r\), where
\[
 d_i=\sum_{h=0}^i(-1)^{i-h}\binom{r+1-h}{i-h}A_h.
 \tag{6}
\]
Indeed quotient \(\mathbb C[x_e:e\in E]\) by the \(N\) squarefree products of the peeled circuits. By exact support its series is \(\sum_h(f_h+A_h)(z/(1-z))^h\), taking \(f_h=0\) for \(h>r\). The quotient has depth at least \(n-N\). To recall the standard argument, the Taylor resolution of the quotient has one free generator per subset of the \(N\) products, of homological degree the size of that subset and multidegree its least common multiple. Its differential is the simplicial differential weighted by the ratios of least common multiples; on each multidegree it gives the augmented simplex on products dividing that multidegree, or the surviving quotient monomial if none divide. This verifies the free resolution of length at most \(N\); the depth bound follows by the depth lemma or [Auslander–Buchsbaum](https://library.slmath.org/books/Book51/files/04eisenbud.pdf#page=22). Thus one may divide successively by \(r+1\le n-N\) regular linear forms, since at each positive-depth step the finitely many associated primes miss some common linear form over the infinite field. The resulting Hilbert series is multiplied by \((1-z)^{r+1}\), giving (6). Standard monomials in the remaining \(m\) variables realize these counts. The argument counts all overlaps exactly; it does not require the union of the peeled circuits to miss any point of \(E\).

Put
\[
 \tau=\frac{(j)_{k-1}}{n^{k-1}},\qquad
 \Gamma=\max\{\alpha_j,\tau\},\qquad
 \theta=R^{-8},\qquad \epsilon=R^{-32},
 \tag{7}
\]
where \((j)_u=j!/(j-u)!\). For a distinct residual tuple \(Z\) of length \(i\le j\), let \(B(Z)\) consist of points outside \(Z\) whose addition creates a peeled circuit. Call \(Z\) bad if \(|B(Z)|\ge\theta n\). A nonbad residual tuple stays residual after one independent draw with probability at least \(1-2\theta\), including the cost \(i/n\) of repetitions. We need a bound for the other tuples, **unconditional over the uniform \(i\)-tuple**, not a uniform bound on each fibre.

**Averaged extension lemma.** At every stage with \(N\le 2n/3\), for every \(i\le j\),
\[
 \Pr[F_i(Z)=1,\ Z\text{ bad}]\le\epsilon\Gamma.
 \tag{8}
\]

*Proof.* For each \(y\in B(Z)\) select one peeled circuit \(C_y=T_y\cup\{y\}\) with \(\varnothing\ne T_y\subseteq Z\), using the underlying set of \(Z\) in subset notation. In a bad tuple, at least \(\theta n/r\) choices of \(y\) share a point \(e\in T_y\), by choosing one point per witness and using pigeonhole. This yields at least \((\theta n/r)(\theta n/r-1)\) ordered distinct pairs \(y,z\) with a common point \(e\).

If \(|T_y\cup T_z|\le k-2\), that union is independent because \(Z\) avoids all circuits below size \(k\). Circuit elimination at \(e\) gives a circuit in \((T_y\cup T_z\cup\{y,z\})\setminus\{e\}\), of size at most \(k-1\). It must contain both \(y,z\): adjoining only \(y\) to the independent union gives the unique circuit \(C_y\), which contains \(e\), and likewise for \(z\). As there are at most \(Nr^2\le nr^2\) ordered pairs lying in a peeled circuit, at least \((\theta n/r)^2/2\) ordered pairs satisfy
\[
 |T_y\cup T_z|\ge k-1 .
\]
Here and below the constants follow from \(n\ge R^{256}\). If there is no bad tuple the conclusion is immediate, including the stage with no peeled circuits.

There are at most \(nr\) possible marked witnesses \((C_y,y)\). The chance that any prescribed \(u\) distinct points appear in \(Z\) is at most \((j)_u/n^u\) for \(u\le j\), by an injection of positions, and zero for \(u>j\). Therefore the expected number of possible ordered marked pairs whose old supports have union of size at least \(k-1\) inside \(Z\) is at most \((nr)^2\tau\). Dividing by the per-bad-tuple bound yields
\[
 \Pr[F_i=1,\ Z\text{ bad}]\le 2r^4\theta^{-2}\tau .
 \tag{9}
\]

If some flat of rank at most \(k-1\) has size \(b\ge\theta n/2\), then
\[
 \alpha_j\ge \tfrac12(\theta/2)^k\ge R^{-10k}.
 \tag{10}
\]
Indeed condition the first \(k\) of the \(j\) draws to be in this flat. The tuple is dependent. Each individual draw now has maximum atom at most \(1/b\); the draws remain independent. Repetition has probability at most \(\binom j2/b\), and a union bound over at most \(n\) peeled circuits gives probability at most \(n(j/b)^2\) of containing one, since their sizes are at least two. The sum is less than \(1/2\). This proves (10). Since \(\tau\le R^{-255(k-1)}\), inequality (9) implies (8) in this case.

Otherwise every flat of rank at most \(k-1\) has fewer than \(\theta n/2\) points. For each good ordered pair above with union of size exactly \(k-1\), take any third point \(w\in B(Z)\) outside that union’s closure. There are at least \(\theta n/2\) choices; \(y,z\) themselves lie in the closure. Then \(T_w\) cannot lie inside that union since \(w\in\operatorname{cl}(T_w)\). If the pair’s union already has size at least \(k\), take any third distinct point of \(B(Z)\), again at least \(\theta n/2\) choices. Each bad tuple thus gives at least \(\theta^3 n^3/(4r^2)\) ordered marked triples with old support union of size at least \(k\). Their expected number is at most \((nr)^3(j)_k/n^k\). Thus
\[
 \Pr[F_i=1,\ Z\text{ bad}]
 \le 4r^5\theta^{-3}\frac{(j)_k}{n^k}
 \le R^{32}\tau/n\le\epsilon\Gamma .
\]
This proves (8). \(\square\)

## 4. Moving between stages

By (8), \(\alpha_{i+1}\ge(1-2\theta)(\alpha_i-\epsilon\Gamma)\) for \(i\le j\). Iterating backwards from \(j\) gives \(\alpha_i\le2\Gamma\) for every \(i\le j\), since \((1-2\theta)^{-r}(1+r\epsilon)\le2\). In particular (6) gives
\[
 \left|\frac{i!}{n^i}d_i-\alpha_i\right|\le \epsilon\Gamma\qquad (i=j,s).
 \tag{11}
\]
Indeed after normalizing, the sum of absolute values of terms with \(h<i\) is bounded by \(2\Gamma\sum_{q\ge1}((r+1)r/n)^q\le\epsilon\Gamma\). This error is absolute on the scale \(\Gamma\), even if a residual count vanishes.

Set \(a=s-k\ge1\). Stop at this stage if
\[
 d_j\ge 8 B_a(m).
 \tag{12}
\]
We have \(j!B_a(m)/n^j=\tau\prod_{u=0}^{a-1}((m+u)/n)\), in \([(1-r(r+1)/n)\tau,\tau]\). It follows from (11) that at a stop \(\alpha_j\ge7\tau\) and hence \(\Gamma=\alpha_j\). If (12) fails, then \(\alpha_j\le9\tau\).

**Peeling step.** If (12) fails, the number \(N_k\) of \(k\)-circuits satisfies
\[
 N_k\le16n/(s-k).
 \tag{13}
\]
First, no flat of rank at most \(k-1\) can have size at least \(\theta n/2\), by (10) and \(\alpha_j\le9\tau\). Select any family of \(L=\min(N_k,n)\) distinct \(k\)-circuits. For each chosen \(C\), prescribe its points in any injection into \(k\) slots of \(j\) uniform draws and expose the other positions independently. With conditional probability at least \(3/4\), the tuple is distinct, contains no peeled circuit, and contains **no other selected circuit**. To verify this, repetitions cost at most \(r^2/n\). An unwanted circuit entirely inside \(C\) is impossible. If it adds just one point, that point must be in \(\operatorname{cl}(C)\), so the probability of any such unwanted circuit is at most \(r\theta/2\). For unwanted circuits adding at least two points, a union bound costs at most \(2n(r/n)^2\), using \(N+L\le2n\). This proves the claim, irrespective of unselected circuits.

Successes are disjoint across selected circuits and injections. Every success is residual, so
\[
 (3/4)L(j)_k/n^k\le\alpha_j\le9\tau,\qquad
 L\le12n/(s-k)<n .
\]
Thus the selection included all \(k\)-circuits and (13) follows. When we add these to the peeled family, the total through any failed stage is at most \(16n(K-1)/(s-K)\le2n/3\) by (5), as required. We then recompute the background and residual probabilities with the new family. All averaged bounds were proved for **any** such stage separately.

If (12) fails even at \(k=K\), then \(\alpha_j\le9\tau\le9 R^{-255(K-1)}<\tfrac12 R^{-2j}\), using \(K-1>3j/256,\ j\ge43\). Failure of the small-flat test on \(E\) produces a rank-\((j-1)\) flat of size \(b\ge n/r^2\). Conditional on all \(j\) draws there, the probability of a repetition or any peeled circuit is at most \(\binom j2/b+n(j/b)^2<1/2\) as in (10). Hence \(\alpha_j\ge\tfrac12 R^{-2j}\), impossible. This settles the transition if no stage stops.

## 5. A greedy assignment of conditional events

Fix a stopping stage. Put \(q=\alpha_j=\Gamma>0,\ p=\alpha_s\), and use independent uniform draws \(X=(X_1,\ldots,X_s)\). We seek
\[
 \frac{d_s}{d_j}\ge\frac{n}{a+1/4}.
 \tag{14}
\]
If \(p>2s q\), this follows directly from (11), since \(d_s/d_j\ge(n/s)(p-\epsilon q)/((1+\epsilon)q)\). Assume \(p\le2s q\). We have
\[
 (1-2\theta)(1-\epsilon)q\le p < R^{-16k}.
 \tag{15}
\]
The lower bound follows from (8). For \(k=2\) the upper bound follows from (4). For \(k\ge3\), at the preceding failed stage the residual probability at length \(j\) was at most \(9(j)_{k-2}/n^{k-2}\). Peeling more circuits only decreases it, so \(p\le18r(r/n)^{k-2}<R^{-16k}\).

Call \(i\) pivotal on a true \(F_s\) tuple if deleting it restores independence, and put
\[
 \gamma=\sum_{i=1}^s\Pr[F_s(X)=1,\ F_j(X_{-i})=0].
\]
Deletion cannot create a repetition or a peeled circuit, so this is precisely the expected number of pivotal indices on true tuples, with zero on false ones. On a tuple with exactly one circuit, the pivotal indices are that circuit, numbering at least \(k\). On a tuple with multiple circuits no index is pivotal: either a circuit not containing it survives, or circuit elimination at that index gives one.

For \(0\le t<k\) set \(b_t=R^{-8(2k-t)}\). Start with the event \(G_1=\{F_s=1\}\). If some cylinder \(C_h=\{X_{T_h}=x_{T_h}\}\) specified on \(t=|T_h|<k\) coordinates has
\[
 \Pr(G_h\mid C_h)\ge b_t,
\]
choose such a cylinder with inclusion-minimal specified restriction, i.e. no proper subrestriction passes its own test. Assign to this step the event \(D_h=G_h\cap C_h\), and let \(G_{h+1}=G_h\setminus C_h\). The empty restriction never passes by (15). Each step removes positive mass in a finite space, so the process stops, leaving an event \(G\). All \(D_h\) are disjoint; the **cylinders themselves need not be**. Write \(p_H=\sum_h\Pr(D_h)\), \(p_L=\Pr(G)\), so \(p=p_H+p_L\).

We bound the nonpivotal assigned incidences
\[
 U=\sum_h\sum_{i\in T_h}\Pr[D_h,\ F_j(X_{-i})=1].
\]
The desired estimate is
\[
 U\le 9k R^{-8}p+s\epsilon q.
 \tag{16}
\]

First let \(P_{h,i}(Z)=\Pr[G_h\mid X_{-i}=Z]\) be the current density along an \(i\)-fibre. For \(i\in T_h\), conditioning on \(C_h\) gives
\[
 \mathbb E[P_{h,i}(X_{-i})\mid C_h]
 =\Pr[G_h\mid X_{T_h\setminus\{i\}}=x_{T_h\setminus\{i\}}]< b_{t-1}.
\]
Indeed \(P_{h,i}\) ignores \(X_i\), and the inequality is minimality at the time of selection. By Markov’s inequality and \(\Pr(D_h)\ge b_t\Pr(C_h)\),
\[
 \Pr[D_h,\ P_{h,i}(X_{-i})\ge1/3]\le 3R^{-8}\Pr(D_h).
 \tag{17}
\]

Next fix \(i\) and a distinct, residual, nonbad \(Z=X_{-i}\). Here \(P_{1,i}(Z)\ge1-2\theta\ge2/3\). Along this fibre a cylinder whose specified positions omit \(i\) either misses the whole fibre or covers it completely. Thus if a step with \(i\in T_h\) assigns positive mass along the fibre, every earlier step assigning positive mass there also specified \(i\): an earlier covering step would have exhausted the fibre. If such a step first occurs with \(P_{h,i}(Z)<1/3\), the earlier steps specifying \(i\) with densities at least \(1/3\) already assigned more than \(1/3\) of the entire fibre. If none occurs below \(1/3\), all the specified-\(i\) assignments were at high density. In either case their total mass on the fibre is at most three times the mass of such assignments made at density at least \(1/3\). Integrate this comparison over nonbad residual \(Z\), use (17) and sum over \(i\). For bad residual \(Z\) the conditional assigned mass is at most one by disjointness, so their whole contribution is bounded by \(s\epsilon q\) using (8). This proves (16). In particular there is no factor counting all possible overlapping choices of coordinates in (16).

Every assigned tuple with multiple circuits has a nonempty specified set and is nonpivotal there, so its probability is at most \(U\). Therefore the assigned contribution to \(\gamma\) is at least \(k(p_H-U)\).

## 6. The residual product-space inequality

Put \(f=1_G\), and write \(P_i\) for the orthogonal projection averaging \(X_i\). The projections commute. Their product-space components \(f_T=\prod_{i\in T}(I-P_i)\prod_{i\notin T}P_i f\) are pairwise orthogonal with sum \(f\), so
\[
 \sum_i\|f-P_i f\|_2^2=\sum_T |T|\|f_T\|_2^2 .
\]
At termination, for \(|T|=t<k\), \(0\le\mathbb E[f\mid X_T]\le b_t\) everywhere. Consequently
\[
 \sum_{|T|<k}\|f_T\|_2^2
 \le\sum_{|T|<k}\|\mathbb E[f\mid X_T]\|_2^2
 \le R^k R^{-8(k+1)}p_L\le R^{-8}p .
\]
The variance sum is at least \(k(p_L-R^{-8}p)\).

For the upper bound, let \(f_{-i}\) indicate that \(F_j(X_{-i})=1\) and the shorter tuple does not meet any chosen cylinder **whose specified positions omit \(i\)**, using the original slot labels. This ignores \(X_i\). Orthogonal projection gives
\[
 \|f-P_i f\|_2^2\le\mathbb E[(f-f_{-i})^2].
\]
The case \(f=1,\ f_{-i}=0\) counts exactly an unassigned pivotal index, since a cylinder ignoring \(i\) cannot be newly met by deletion. For \(f=0,\ f_{-i}=1\), either \(F_s=0\), costing at most \((2\theta+\epsilon)q\) per coordinate by (8), or \(F_s=1\) was assigned at some step \(h\). In the latter case the assigning cylinder must specify \(i\), so the sum of these costs over all coordinates is at most \(U\). Combining with the assigned contribution proves
\[
 \gamma\ge k p-(k+1)U-kR^{-8}p-s(2\theta+\epsilon)q
 \ge(k-1/10)p .
 \tag{18}
\]
For the last inequality use (15), (16), \(q\le2p,\ s\le r,\ k\le r,\ R=2r\) and \(\theta=R^{-8},\ \epsilon=R^{-32}\); the relative error is at most \(40r^2 R^{-8}<1/10\).

On the other hand (8) gives \(\gamma\le s(p-(1-2\theta)(1-\epsilon)q)\). By (11) and (18),
\[
 \frac{d_s}{d_j}\ge\frac{n}{s}\frac{p/q-\epsilon}{1+\epsilon}
 \ge\frac{n}{a+1/10}\frac{(1-2\theta)(1-\epsilon)-\epsilon}{1+\epsilon}
 \ge\frac{n}{a+1/4}.
\]
This proves (14); \(a+1/10\le s\) and \(2\theta+3\epsilon<1/(10r)\) suffice.


## 7. Shadow inside an arbitrary background

Order monomials of each degree as nondecreasing words of variable indices, lexicographically with smaller indices first. From the allowed degree-\(j\) background monomials of §3 remove the first \(d=d_j\). Write \(L\) for the number of allowed degree-\(s\) monomials having a removed divisor. We show
\[
 L\le \frac{n}{a+1/2}\,d .
 \tag{19}
\]
No order on the background variables is required, and this estimate works inside any order ideal on \(m\) variables.

The lexicographically first degree-\(j\) divisor of an allowed degree-\(s\) word is obtained by deleting its last letter, and that divisor is allowed. Thus count shadow words by this unique prefix. Partition the removed list by its first \(k-1\) letters. All but possibly the final nonempty block contain every allowed word with their prefix. For a complete block, the permitted suffixes of lengths \(a\) and \(a+1\) are two layers of an order ideal on at most \(m\) letters: fix the prefix and use only letters at least as large as its last letter. If their counts are \(U_a,U_{a+1}\), then
\[
 (a+1)U_{a+1}\le (m+a)U_a .
\]
Indeed count deletion of one occurrence with multiplicity; a lower monomial of exponents \(e_i\) can contribute at most \(\sum_i(e_i+1)\). The complete block’s shadow contribution is exactly \(U_{a+1}\).

The one partial block has at most \(B_a(m)\) removed words. Split it into subblocks by the next letter; all complete subblocks have the same estimate with \(a-1\) instead of \(a\), while the one residual subblock contributes at most \(m B_{a-1}(m)\). Since the increase in ratio on complete subblocks is \((m-1)/(a(a+1))\), this gives
\[
 \frac Ld\le \frac{m+a}{a+1}
 +\frac{m-1}{a(a+1)}\frac{B_a(m)}d
 +\frac{mB_{a-1}(m)}d
 \le\frac n{a+1}+\frac n{8a(a+1)}+\frac a8
 \le\frac n{a+1/2},
\]
using (12), \(m+a\le n\), and \(n\ge R^{200}\). For the last inequality,
\[
 \frac1{a+1/2}-\frac1{a+1}-\frac1{8a(a+1)}
 =\frac{3a-1/2}{8a(a+1)(a+1/2)}
 \ge\frac1{8(a+1)^2}\ge \frac{a}{8n}.
\]
This proves (19).

By (14) and (19), \(L\le d_s\). Delete that entire shadow and, if needed, arbitrary additional allowed degree-\(s\) monomials up to \(d_s\) total. This is possible by (2) and (6). We now have \(g_j\) and \(g_s\) monomials with every degree-\(j\) divisor retained, as required. All transitions have been proved, completing the theorem.

