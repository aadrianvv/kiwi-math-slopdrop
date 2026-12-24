# Stanley’s matroid conjecture at subexponential cogirth

Research note, 16 December 2026. Partial theorem in unrestricted rank; not the full conjecture.

The later [polynomial threshold](stanley-polynomial-cogirth.md) gives the best bound in this packet. The intermediate [sharpening](stanley-sqrt-cogirth.md) lowers the sufficient threshold further, to \((2r)^{50\sqrt r}\) for all sufficiently large ranks.

## 1. Statement and sources

Write \(M\) for a finite rank-\(r\) matroid, \(r\ge2\), deleting its loops, with \(n\) elements, cogirth \(c\) (minimum cocircuit size), \(f_i\) independent \(i\)-sets and
\[
 H(z)=\sum_{i=0}^r f_i z^i(1-z)^{r-i},\qquad
 h_i=[z^i]H(z),\qquad g_i=[z^i] (1-z)H(z) .
\]

**Theorem.** For all sufficiently large \(r\), if
\[
 c\ \ge\ (2r)^{8r^{2/3}},
\]
then \(g_0,\ldots,g_r\) is an O-sequence. In particular \(h(M)\) is a pure O-sequence. Parallel classes of arbitrary sizes and nonrepresentable matroids are allowed.

This addresses Stanley’s 1977 conjecture [Cohen–Macaulay complexes](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf). The new step is handling rare dependent tuples by conditional densities, a product-space variance decomposition and a relative monomial shadow estimate. The method of treating common dependence by complete colex layers and very small flats by exterior algebra is from **Cinna Davis’s** [cogirth proof](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/cogirth/), including its credits to Wu and Peng. That project’s [overview](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/) and [half-weight refinement](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/half/) give the unrestricted sufficient threshold \(4r^4\max_{2\le t\le r}(r+2-t)^t\), with logarithm asymptotic to \(r\log r\). The threshold here has logarithm \(O(r^{2/3}\log r)=o(r)\); this is an asymptotic comparison, not an improvement in small ranks. We do not claim priority clearance.

We use Macaulay’s theorem: given a feasible number of monomials in one degree, the largest feasible next layer under divisibility is attained by the first monomials in colex order. Thus to show that nonnegative counts are an O-sequence it suffices, separately for each consecutive pair, to exhibit *some* two layers whose upper-layer divisors are all present in the lower layer. The individual witnesses need not agree between pairs. We use \(m=n-r-1\) variables and write \(B_a(m)=\binom{m+a-1}{a}\). The first two counts are \(1,m\). Once all transitions are proved, take an order ideal \(U\) so obtained, and a new variable \(w\); then
\[
 \{u w^b:u\in U,\ 0\le b\le r-\deg u\}
\]
is closed under division, every member extends to degree \(r\), and its counts telescope to \(h_i\).

Set \(R=2r\), \(l=\log_R c\). Only the following numerical conditions on \(l\) are needed:
\[
 l\ge 200,\qquad
 K_j=\lfloor 3j/l\rfloor+2,\qquad
 40K_j^2\le l,\quad 256K_j^2\le j
 \quad\text{for every integer } l/6\le j<r .
 \tag{1}
\]
They hold for all sufficiently large \(r\) with \(l\ge 8r^{2/3}\): the limsup of \(K_j^2/l\) is at most \(9/512<1/40\), and \(K_j^2/j\le 9r/l^2+12/l+24/l\to0\) uniformly there.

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
 1-p_s<c^{-1/2}=R^{-l/2}.
 \tag{4}
\]
If the small-flat test fails on \(U\), a rank-\((j-1)\) flat contains at least \(n/(2r^2)\) members of \(U\), since \(j(r+2-j)\le r^2\). The probability that \(j\) draws are distinct and all belong to that intersection is at least \(R^{-2j}\), using \(n/(2r^2)-j\ge n/(4r^2)\). All are dependent. For \(j<l/6\) and \(U=E\) this contradicts (4). We may thus assume \(j\ge l/6\), put \(K=K_j\), and use both bounds on \(K\) in (1).

## 3. Peeling and the exact residual deficit

An elementary consequence of (4) is that any flat \(H\) of rank \(<K\) has
\[
 |H|/n\le R^{-l/(2K)} .
\]
Indeed \(K\) draws inside it force failure among the \(s\) draws. Given any fixed prefix of fewer than \(s\) distinct elements, an independent uniform extra draw repeats an old element or completes a new circuit of size at most \(K\) with conditional probability bounded by
\[
 \beta:=R^{-16K}.
 \tag{5}
\]
To see this, take the union over all at most \(R^K\) old subsets of size at most \(K-1\), and avoid their closures. Singletons cover repetitions. Now use \(l\ge40K^2\). The prefix may already be dependent.

At stage \(2\le k\le K\), declare **all** circuits of size less than \(k\) peeled, none larger. Let \(S\) be their union. We maintain \(|S|\le n/2\). A background face is just a subset of \(E\) containing no peeled circuit, not necessarily an independent set of \(M\). An \(i\)-set is residual if it is a dependent background face. Write \(A_i\) for their number, \(F_i\) for the indicator that \(i\) draws are distinct with residual underlying set, and \(\alpha_i=i!A_i/n^i=\mathbb E F_i\). Adding one draw preserves a true \(F_i\) with probability at least \(1-\beta\) by (5). In particular \(\alpha_{i+1}\ge(1-\beta)\alpha_i\) for \(i<s\).

Use \(m\) variables, one for each point in \(S\) and the rest free, and allow monomials containing no squarefree product of a peeled circuit. This background order ideal has degree-\(i\) counts \(g_i+d_i\) for \(i\le r\), where
\[
 d_i=\sum_{h=0}^i(-1)^{i-h}\binom{r+1-h}{i-h} A_h .
 \tag{6}
\]
Indeed on all \(n\) variables the generating series is \(\sum_h(f_h+A_h)(z/(1-z))^h\) by exact support, taking \(f_h=0\) for \(h>r\). Erasing \(r+1\) free variables multiplies it by \((1-z)^{r+1}\). This is possible because \(|S|\le n/2<m\). The calculation counts every overlap among peeled circuits exactly; no inclusion-exclusion truncation is used. Each change of stage **recomputes** this background.

We have
\[
 (1-2r^2/n)A_i\le d_i\le A_i\qquad(0\le i\le s).
 \tag{7}
\]
For \(A_i=0\), every preceding \(A_h\) vanishes by extension. Otherwise \(A_{h-1}/A_h\le h/[n(1-\beta)]\) whenever \(A_h>0\). Consecutive unsigned terms of (6) therefore have ratio at most \(h(r+2-h)/(n(1-\beta))\le 2r^2/n\), proving (7).

Set \(a=s-k\ge1\). Stop for the shadow construction at any stage where
\[
 d_j\ge 8 B_a(m).
 \tag{8}
\]
If (8) fails, let \(N_k\) be the number of \(k\)-circuits. For each such circuit \(C\) fix its \(k\) members in any injection to \(k\) slots of the \(j\) draws, and fill the rest independently. Reveal the fixed slots first. By (5), with probability at least \(1-r\beta\) the result is distinct and \(C\) is the only circuit of size at most \(K\); other circuits of larger size are harmless. These successes are disjoint across circuits and injections. Thus
\[
 (1-r\beta)N_k(j)_k/n^k\le\alpha_j
 < 16\, j! B_a(m)/n^j
 \le 16\,j!n^{a-j}/a!,
 \qquad N_k\le 32n/(s-k).
 \tag{9}
\]
Here \((j)_k=j!/(j-k)!\). After peeling all such circuits, the union of supports through any failed stage has size at most \(32n K^2/(s-K)\le n/2\) by (1). This justifies the invariant inductively from the empty support.

If (8) fails even at \(k=K\), use the support \(U=E\setminus S\) at this stage. The preceding bound gives
\[
 \alpha_j<16(r/n)^{K-1}< R^{-2j},
\]
by \((K-1)>3j/l\), \(l\ge200,\ j\ge l/6\). Failure of the small-flat test would force at least \(R^{-2j}\) probability of distinct dependent \(j\)-tuples entirely on \(U\), all residual, by §2. Thus this transition is settled in that case. We henceforth fix a stage satisfying (8).

## 4. Conditional anchors and a pivotal inequality

Take \(s\) independent uniform draws \(X=(X_1,\ldots,X_s)\). Set \(F=F_s\), \(p=\alpha_s>0\). Deleting a coordinate of a true \(F\) cannot create a peeled circuit or a repetition. Call \(i\) pivotal on this tuple if deleting it leaves an independent set. If the tuple has a unique circuit, its pivotal indices are precisely that circuit and number at least \(k\). If it has more than one circuit, there are no pivotal indices: a circuit not containing \(i\) survives, or two through \(i\) yield a surviving one by circuit elimination. Write
\[
 \gamma=\sum_{i=1}^s\Pr[F(X)=1,\ F_{s-1}(X_{-i})=0].
\]
We claim
\[
 \gamma\ge (k-1/10)p .
 \tag{10}
\]

For a coordinate subset \(T\) of size \(t<k\), put \(\rho_T(x_T)=\mathbb E[F(X)\mid X_T=x_T]\), and \(b_t=R^{-6K(k-t)}\). Call the specified values on \(T\) heavy if \(\rho_T\ge b_t\). The empty restriction is not heavy by (4) and (1). A tuple is heavy if it contains a heavy restriction and light otherwise. Heavy restrictions on shorter tuples are tested by exactly the same tables for \(s\) draws on the remaining positions; the definitions are permutation invariant. A heavy restriction is minimal if none of its proper subrestrictions is heavy. Write \(p_H,p_L\) for the probabilities of a true \(F\) that is heavy or light, respectively.

Here is the estimate that handles **all overlapping choices** of minimal heavy restrictions. For a fixed nonempty \(T\), \(t<k\), and \(i\in T\), let \(E_T\) denote the event that \(X_T\) is minimal heavy. Then
\[
 \Pr[E_T,F(X)=1,F_{s-1}(X_{-i})=1]\le
 \frac{b_{t-1}}{(1-\beta)b_t}\,p.
 \tag{11}
\]
In fact, conditional on any \(x_T\) in \(E_T\), the event \(F_{s-1}(X_{-i})=1\) has the same conditional probability as given just \(x_{T\setminus\{i\}}\), by independence. With the missing value resampled independently, (5) ensures \(F\) with conditional probability at least \(1-\beta\) on this event. Thus the displayed shorter event has conditional probability at most \(\rho_{T\setminus\{i\}}/(1-\beta)< b_{t-1}/(1-\beta)\). On the other hand \(\Pr[E_T]\le p/b_t\). Dropping \(F(X)=1\) on the left gives (11) already. Summing (11) over all \(T,i\) costs at most
\[
 \epsilon p,\qquad \epsilon=R^{-3K},
 \tag{12}
\]
because there are at most \(R^{K+1}\) pairs and \(b_{t-1}/b_t=R^{-6K}\). No disjointness is needed here. In particular heavy true tuples with more than one circuit have probability at most \(\epsilon p\): take any minimal heavy restriction and any of its entries. The heavy contribution to \(\gamma\) is at least \(k(p_H-\epsilon p)\).

For the light contribution use the orthogonal product-space decomposition of \(f=F\,1_{\rm light}\) by sets of coordinates. Explicitly, write \(P_i\) for averaging coordinate \(i\), and \(f_T=\prod_{i\in T}(I-P_i)\prod_{i\notin T}P_i f\). These commuting orthogonal projections sum to the identity, and
\[
 \sum_i\|f-P_i f\|_2^2=\sum_T |T|\|f_T\|_2^2.
\]
If \(|T|=t<k\), then \(0\le\mathbb E[f\mid X_T]\le b_t\) pointwise since a heavy restriction forces \(f=0\). Consequently
\[
 \sum_{|T|<k}\|f_T\|_2^2
 \le\sum_{|T|<k}\|\mathbb E[f\mid X_T]\|_2^2
 \le R^K R^{-6K}p\le\epsilon p.
\]
The total variance sum is therefore at least \(k(p_L-\epsilon p)\).

For the reverse comparison let \(f_{-i}\) indicate that \(F_{s-1}(X_{-i})=1\) and the shorter tuple contains no heavy restriction. Orthogonal projection gives \(\|f-P_i f\|_2^2\le\mathbb E[(f-f_{-i})^2]\). A transition \(f=1,\ f_{-i}=0\) counts exactly a light pivotal occurrence: deleting a position of a light tuple cannot reveal a heavy restriction. For the reverse transition \(f=0,\ f_{-i}=1\), either \(F=0\), costing at most \(s\beta\alpha_{s-1}\) in total by (5), or \(F=1\) is heavy. In the latter case every minimal heavy restriction must contain \(i\), since the shorter tuple is light. Hence (11)–(12) bound the latter total **summed over \(i\)** by \(\epsilon p\). As \(\alpha_{s-1}\le p/(1-\beta)\), adding heavy and light contributions gives
\[
 \gamma\ge k p-\left((2k+1)\epsilon+s\beta/(1-\beta)\right)p
 \ge (k-1/10)p .
\]
This proves (10).

Finally, \(\gamma\le s(p-(1-\beta)\alpha_j)\) by (5). Using (7), (8) and \(s-k=a\) gives
\[
 \frac{d_s}{d_j}\ge(1-2r^2/n)\frac{n}{s}\frac{\alpha_s}{\alpha_j}
 \ \ge\ (1-2r^2/n)(1-\beta)\frac{n}{a+1/10}
 \ \ge\ \frac{n}{a+1/4}.
 \tag{13}
\]
The last inequality uses \(a\le r,\ n\ge R^{200}\) and (5).

## 5. Shadow inside an arbitrary background

Order monomials of each degree as nondecreasing words of variable indices, lexicographically with smaller indices first. From the allowed degree-\(j\) background monomials of §3 remove the first \(d=d_j\). Write \(L\) for the number of allowed degree-\(s\) monomials having a removed divisor. We show
\[
 L\le \frac{n}{a+1/2}\,d .
 \tag{14}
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
using (8) and \(m+a\le n\). For the final step, \(1/(a+1/2)-1/(a+1)-1/[8a(a+1)]\ge 1/[4(a+1)^2]\) for \(a\ge1\), which absorbs \(a/(8n)\) since \(a\le r\) and \(n\ge R^{200}\). This proves (14).

By (13)–(14), \(L\le d_s\). Delete that entire shadow and, if needed, arbitrary additional allowed degree-\(s\) monomials up to \(d_s\) total. This is possible by (2) and (6). We now have \(g_j\) and \(g_s\) monomials with every degree-\(j\) divisor retained, as required. All transitions have been proved, completing the theorem.

## 6. Numerical scope

One explicit all-rank exponential corollary is \(c\ge\exp(10^6 r)\). Indeed \(l=\log_{2r} c\ge10^6r/\log(2r)\), \(\log(2r)\le 3r^{1/3}\), and hence \(l\ge 300000r^{2/3}\). This implies (1) by \(K_j\le15j/l\) at \(j\ge l/6\), so \(K_j^2/j\le225r/l^2\) and \(K_j^2/l\le225r^2/l^3\). The same reasoning gives the stronger all-rank subexponential corollary \(c\ge (2r)^{300000r^{2/3}}\); the asymptotic factor \(8\) from §1 is far smaller. These are intentionally nonoptimal numerical safety margins. The useful improvement is the change in asymptotic scale.
