# A trimmed portable-forest certificate at the two-dimensional supercritical threshold

**Theorem.** For every fixed \(c>c_2\) in the two-dimensional Linial–Meshulam model, the actual integral \(H_1(Y_2(n,c/n);\mathbb Z)\) torsion is elementary abelian two with high probability and converges in law to
\[
  (\mathbb Z/2)^{\operatorname{Pois}(\Lambda_2(c))},
  \qquad
  \Lambda_2(c)=\tfrac12\left(\operatorname{atanh}g-g-g^3/3\right)+z^3g^3/6,
  \quad z=c\,t_c(1-t_c),\quad g=z/(1-z),
\]
where \(t_c\) is the smallest fixed point of \(t=e^{-c(1-t)^2}\). The [subcritical theorem](linial-meshulam-subcritical-all-field.md) already gives trivial torsion for each fixed \(c<c_2\). No \(c=c_2\), shrinking onset-window, or path law is asserted here. We give a new sparse certificate for the missing fixed range \(c_2<c<3.12\); apply the [higher-density packet](linial-meshulam-d2-poisson-3-12.md) beyond it. The imported arithmetic input is [Xu v3, Theorem 7.1](https://zenodo.org/records/25005834) and the existing dimension-two pair-contrast architecture. The new points are trimming three-row branches to the singleton pool, and estimating all-incident absence by three label types rather than a full portable-codegree loss.

## 1. Exact numerical slack and the portable background

Use \(c_0=27537/10000\), \(\beta=117/1000\), \(y_0=82/625\), \(y_1=1/5\), \(y_2=31/100\). The following inequalities are strict:
\[
\begin{gathered}
 c_0<c_2,\qquad
 e^{-c_0(1-\beta)^2}<\beta,\qquad 2c_0\beta<0.645,\\
 e^{-c_0(1-2y_0)}<y_0,\qquad
 e^{-c_0(1-\beta/2-y_0-y_1)}<y_1,\qquad
 e^{-c_0(1-\beta-2y_1)}<y_2,\\
                 2e c_0\exp[-c_0(1-y_0^2)]<1.                   \tag{1}
\end{gathered}
\]
For explicit rational verification, run the [exact integer replay](linial-meshulam-d2-poisson-rate-replay.py). In the proof, \(E_{14}(x)=\sum_{j=0}^{14}x^j/j!\) bounds \(e^x\) below at positive \(x\). For the four exponential row/portable inequalities and the rate inequality respectively, \(E_{14}\) minus the required inverse threshold \(1/\beta,1/y_0,1/y_1,1/y_2,2c_0\), at the sign-reversed exponent (for the rate, \(c_0(1-y_0^2)-1\)), exceeds \(0.012,0.0007,0.368,0.555,0.0011\), respectively. These are rational comparisons. To check \(c_0<c_2\), use [Linial–Peled, Thm. 1.1](https://arxiv.org/abs/1410.1281): \(t^*\) is the unique interior zero of \(3(1-t)+(1+2t)\log t\) and \(c_2=-\log t^*/(1-t^*)^2\). For \(t=.11658,.11660\), set \(u=(t-1)/(t+1)\); the log sum \(2\sum_{j=0}^{60}u^{2j+1}/(2j+1)\) with error bound \(2|u|^{123}/[123(1-u^2)]\) gives opposite signs (less than \(-.0000197\) and more than \(.0000457\)). The threshold map decreases on this interval, since \((1-t)/t>-2\log t\), and its lower bound at \(t=.11660\) exceeds \(2.75373\). Thus (1) holds without an assumed rounded value of \(c_2\). All base margins hold uniformly on \(c\in[c_0,3.12]\): the three pure exponential tests decrease, as does \(2ec e^{-c(1-y_0^2)}\).

Fix \(c>c_2\) with \(c\le3.12\). The local portable wave process of the portable-elimination note has full portable component offspring mean \(2ct_c\). Its proof uses the Poisson thinning law and only needs this mean below one, not below one-half. Here \(t_c<\beta\) and
\[
   2ct_c \le 2c e^{-c(1-\beta)^2}\le 2c_0 e^{-c_0(1-\beta)^2}<0.645.
\]
Thus the full component size has an exponential tail, uniformly for the local finite-size-\(K\) masks: each such component is contained in the full one in the limiting Poisson tree. For \(c\) in this compact range one can also take uniform exponential bounds, by the offspring formula with this bounded mean and bounded exponential moments. For each fixed \(L,K\), the same capped local rare-query argument in that note, summed over the \(O(n)\) roots at each vertex, gives with high probability uniformly in the vertex:
1. the size-\(K\) portable mask \(P_K\) has degree at most \(\beta n\);
2. the rows of \(P_K\) left after deleting all its whole acyclic components of size \(\le L\) have degree at most \(\epsilon_L n\), where \(\epsilon_L\le C e^{-\kappa L}\) for constants independent of fixed \(K\), after choosing a sufficiently large degree cap for that \(K,L\).

In the second assertion one can use twice an exponential upper bound for the Poisson component tail, then the cap error less than that bound and a concentration deviation of the same size. This gives fixed-\(K,L\) high probability, not a simultaneous limit for growing \(K\) or \(L\). The integral splitting of deleted rows and their sampled columns is unchanged (unit leaf pivots). Write \(P\) for the deleted rows.

## 2. Supports, marks, and the many-singletons exception

Let \(S\) be the support of a character on the retained matrix, minimized to detect a specified integral torsion element. Work over an arbitrary prime field (nonzero evaluation), or modulo four (odd evaluation). It is connected by retained columns and has full rational row rank by component restriction and subtracting a primitive integer row-null vector. Each retained triangle that meets it uses at least two support edges. In this section assume \(\Delta_S\le\delta n\), write \(s=|S|,v=|V(S)|\), and choose a rational basis of \(s\) triangles on these rows. An alternating witness tree discovers all new support children of each chosen triangle. Denote the number of tree triangle nodes with one and two children by \(t_1,t_2\), so
\[
      t=t_1+t_2,\quad s=1+t_1+2t_2,\quad j=s-t=1+t_2
\]
extra basis columns are needed. Repeated third-vertex choices in a plane encoding of the tree number \(h=2+t-v\). At least \(m=2\) repeats-or-extras can be marked: \(h+j=2+s-v\ge2\). Indeed if \(s=v-1\), the support graph is a tree and its edges can be oriented bipartitely so all restricted columns are differences, contrary to full rational row rank. For odd primes or modulo four with odd evaluation, \(m=3\) marks are available: if \(s=v\) the support graph is unicyclic. With no three-edge triangle every relative component's signed pair relations have only free or order-two factors. If a triple exists it is the unique circuit's triangle; start there, and every later support edge introduces a new vertex. For odd \(p_*\), multiplicative sign normalization makes its three rows incompatible as pairs (two cancelling contributions would leave the third nonzero); for mod four its two odd rows have the same normalized triangle coefficient sign, so they are incompatible along their common vertex. At any ear its compatible earlier neighbors all meet the same old vertex with the same normalized value and induced vertex sign, hence already form a clique. Thus in the triple case there are at least three, respectively two (odd-only), rational compatibility components, and a single triple equation cannot give full row rank. This is the deterministic \(s=v\) argument of the scalar Poisson manuscript; it applies to the present **basis** just as to the full retained family.

Let \(D\) denote all potential triangles with exactly one \(S\)-edge. Then
\[
              |D|\ge ns(1-2/n-2\delta),\qquad |D|\le ns.          \tag{2}
\]
Indeed each unordered pair of supported edges meeting at a vertex contributes one possible overlap, and at most twice the pair-incidence count upper bounds all incidences on triangles with two or three supported edges. If a triangle of \(D\) is sampled, it must have been deleted, since the nonzero single character value cannot otherwise vanish. Its sole \(S\)-edge is retained and both other edges belong to the same deleted component. This remains true if some edges of \(S\) are themselves in an unremoved portable component: a sampled triangle cannot meet two distinct components of the full \(P_K\) incidence graph. Therefore a sampled singleton cannot meet such an unremoved component and a deleted one.

Fix a large constant \(K_0\) (e.g. 100). The case of more than \(K_0s\) sampled singleton faces has a summable spare exponential factor. To check it, code only the witness tree plus the \(m\) available repeat-or-extra marks, keeping just the marked extra triangles. Root labels and marks cost \(n^{2-m}\operatorname{poly}(s)\) times constants, since marked extra choices among old vertices are at most \(s(s+2)\) each and each repeat saves a factor \(n\). The remaining tree weight before any absence charge is bounded by \(A^s\) for an absolute \(A\) in \(c\le3.12\): plane tree shapes on \(s+t\le2s\) nodes cost at most an absolute multiple of \(16^s\), child subsets at most \(3^{t}\), and presence factors at most \(4^{t+m}\) after unrestricted label choices. All such required faces have at least two \(S\)-edges and are disjoint from \(D\). Conditional on this **fixed labeled** code's faces being present, the number of sampled \(D\) faces is binomial of mean \(\le c s\); its \(K_0s\) tail is \(\le(ec/K_0)^{K_0s}\). This beats \(A^s\) with fixed slack. Thus after the marked prefactor, the large-singleton case has a bound \(O(n^{2-m}\operatorname{poly}(s)e^{-\kappa_0s})\). No conditioning on a selected support or on the portable mask was used.

## 3. Trimmed singleton forests and heterogeneous incidence loss

For a fixed \(S\) and fixed required retained faces, consider the remaining case with \(k\le K_0 s\) sampled singleton faces. Inside each deleted portable component reached by any sampled singleton, keep an inclusion-minimal subset of its rows which:
* contains both deleted rows of each sampled \(D\)-triangle belonging to that component;
* has at least two retained-in-the-subset rows at every sampled top face meeting the subset.

The entire deleted component is available, so minimizing is possible. Denote the union of the kept rows by \(U\), and all sampled top faces touching \(U\) by \(W\). The incidence graph of \(U,W\) is a forest, each \(W\)-face has two or three \(U\)-rows, \(|W|\le |U|\), and every sampled \(D\)-face is in \(W\). Components of the trimmed forest with no sampled singleton can be removed, so each has a distinguished **primary** sampled \(D\)-face (select one in a fixed order); each such face uses exactly two \(U\)-rows and serves as the tree's top root with two row subtrees. Each piece still has size at most \(L\), and \(|U|\le L K_0 s\).

A nonprimary top node with two child rows would have total \(U\)-degree three. Both child subtrees must contain a (nonprimary) sampled \(D\)-face: otherwise remove the child subtree lacking it, leaving the branch face with its parent and other child and changing no other top that still touches \(U\). This is permitted because every **sampled** incident face is in the recorded forest, so a deleted subtree has no crossing top other than its parent. Thus the number of two-child branch nodes is at most the number of nonprimary \(D\)-faces. To see the bound formally, take the minimal rooted subtree connecting the primary and all marked \(D\)-faces. Every two-child branch just described survives as a split in this subtree; its nonroot terminal nodes all have marks. The number of binary splits is at most the number of marked nonroot nodes. A face with only one selected child may have a further portable row outside \(U\); it is counted as a one-child face, and no absence condition is improperly put on that outside row.

Choose a small fixed \(\sigma>0\). Put \(H=\{x:\deg_U(x)>\sigma n\}\), \(h_H=|H|\). Then \(h_H\le2|U|/(\sigma n)\), so
\[
 \frac{h_H}{n}\le \omega:= LK_0\delta/\sigma,\qquad
 |D_H|\le 3LK_0\delta\,ns/\sigma,                                \tag{3}
\]
where \(D_H\) is the set of singleton candidates with any vertex in \(H\). To see the second bound, its \(S\)-edge can meet \(H\) in at most \(h_H\Delta_S\) choices (then at most \(n\) third vertices); otherwise its third label is in \(H\) and there are at most \(s h_H\) choices. Use \(h_H\le2LK_0 s/(\sigma n)\) and \(s\le\delta n^2/2\) to obtain (3). No disjointness of original vertex labels across components, or from endpoint labels of \(S\), is assumed; only \(U\)-rows themselves lie outside \(S\). In particular a code may freely reuse an old \(S\) label in any child choice that respects the tested triangle class.

Charge absence on **all** potential triangles incident to \(U\), except for the known \(W\)-faces and \(D\). The loss from overlaps among \(U\)-edge stars is at most \(\sum_x\binom{\deg_U(x)}2\). The non-\(H\) contribution is at most \(\sigma n|U|\), while for \(x\in H\), \(\deg_U(x)\le\beta n\) on the structural event, giving loss at most \(\beta n/2\) per \(H\) endpoint of a kept row. The further removal of the pool \(D\) costs at most \(2\delta n\) per row: a triangle of \(D\) incident to a row of \(U\) has another edge in \(S\) sharing one endpoint, and \(S\cap U=\varnothing\). Known \(W\)-faces cost at most \(|U|\). Thus the number of charged absent potential faces is at least
\[
 n(1-\sigma-2\delta-3/n)|U|
               -(\beta n/2)\sum_{e\in U}|e\cap H|.              \tag{4}
\]
Absence on \(D\setminus W\) is charged separately. The required retained basis does not meet \(U\) (it is off deleted rows), and has no singleton face. All compatible codes therefore have genuinely distinct presence and absence requirements. We may count relaxed codes only **after** applying the probability bound for compatible ones.

To sum over the actual label set \(H\), charge per kept row \(e^{a_n}\), \(a_n=4\log n/(\sigma n)\). Since \(|U|\ge \sigma n h_H/2\), this inflated code weight pays \(n^{2h_H}\) for every truly possible choice. Within each fixed \(H\) sum inflated codes ignoring that lower bound, then put back a factor \(n^{-2h_H}\) and sum over at most \(n^{h_H}\) choices; the result costs at most \(\sum_h n^{-h}\le2\). The label size bounds (3) are retained for actual codes and used uniformly by all the relaxed sums. This avoids an \(n\)-dependent combinatorial prefactor.

## 4. The three-type tree mass and the resulting singleton cost

Let \(p=c/n,\ C=c/(1-p)\) and \(\nu=\delta^{-1/2}\). For each row \(e\in U\) of type \(i=|e\cap H|\in\{0,1,2\}\) its absence/entropy factor from (4) is at most
\[
           x_i=\exp[-c(1-\sigma-2\delta-3/n)+c\beta i/2+a_n].
\]
First factor \((1-p)^{|D|}\) from the absence of the whole singleton pool, so a sampled pool top now pays \(p/(1-p)\) and any other sampled top pays \(p\); we can upper-bound either nonprimary by \(C/n\). Multiply nonprimary \(D\)-nodes by \(\nu\) and double-child branch nodes by \(\nu^{-1}\). The product is at least one for every actual trimmed code, by §3. Given a parent row outside \(S\), a nonprimary \(D\)-face has at most \(2\delta n\) possible third labels and just one chosen child (two choices allowed for overcount). The nonprimary **unmarked** one-child choices from third labels outside \(H\) are at most \(n\), and from third labels in \(H\) at most \(\omega n\). Their two possible child types are obtained by adding the new label's \(H\)-indicator to one of the parent's endpoint indicators. The double-child terms use both of those types and their branch charge \(\nu^{-1}\).

Here is a precise upper recursion. For a type-\(i\) parent take endpoint indicators \(\epsilon_1,\epsilon_2\in\{0,1\}\) with sum \(i\). With nonnegative vector \(F=(F_0,F_1,F_2)\), set
\[
\begin{split}
 T_i(F)= {}&
 C(F_{\epsilon_1}+F_{\epsilon_2})
 +C\omega(F_{\epsilon_1+1}+F_{\epsilon_2+1})\\
 &+\frac{C}{\nu}
   (F_{\epsilon_1}F_{\epsilon_2}+\omega F_{\epsilon_1+1}F_{\epsilon_2+1})
   +4C\delta\nu(F_0+F_1+F_2).
\end{split}
\]
Relaxing label restrictions and weighting unordered distinct top children by their plane orders divided by sibling factorials, a type-\(i\) rooted row's tree mass is bounded by iteration \(F_i^{(r+1)}=x_i\exp(T_i(F^{(r)}))\) starting from zero. The last term covers all extra pool-child choices, even if a pool child label is in \(H\); unmarked generic choices are also allowed to overcount them. A nonprimary triangle with both portable alternatives but only one selected child contributes to one of the first two (or pool) terms, not to the penalized double-child term. Actual codes have distinct sibling third labels and all their plane reorderings carry the same mass, justifying the factorial. The recursion is an upper bound even for codes that repeat labels across trees, as long as probability products were already computed on valid distinct top requirements.

If \(\sigma,\delta,\omega\) and \(1/n+a_n\) are small, \(y=(y_0,y_1,y_2)\) strictly supersolves this recursion by (1). Indeed as the errors go to zero the type-\(0,1,2\) right sides are respectively \(e^{-c(1-2y_0)}\), \(e^{-c(1-\beta/2-y_0-y_1)}\), and \(e^{-c(1-\beta-2y_1)}\). Every primary singleton with all labels outside \(H\) therefore has appended rooted mass \(\le y_0^2\); a contaminated primary has mass \(\le y_2^2\). Its presence is charged separately as \(p/(1-p)\). Sum over distinct primary choices by the ordinary product formula, which only relaxes restrictions about how many subtrees produce each pool subset. After the whole-pool factor and the \(H\)-sum, the total conditional weight of the singleton certificate, for each fixed \(S\) and each fixed compatible family of required retained faces, is at most
\[
\begin{split}
 2(1-p+p y_0^2)^{|D|-|D_H|}
        (1-p+p y_2^2)^{|D_H|}
  &\le 2\exp[-c(1-y_0^2)(1-2\delta-2/n)s
              +3c LK_0\delta(y_2^2-y_0^2)s/\sigma].
\end{split}                                                     \tag{5}
\]
On the left use the largest admissible \(D_H\) from (3) before the \(H\)-sum. Equation (5) keeps all pool faces, primary and nonprimary, distinct in the probability factor; the recursion for counting weights does not assert independence of overlapping candidate stars.

## 5. The main basis tree, strict rate and constant order

For light \(S\) the unmarked extra basis pool has at most \(s\delta n\) candidate triangles, by counting unordered pairs of incident support edges. With \(u=\delta^{-1/2}\) and \(j_0\) marked extras, upper-bound the choices/presences of the other \(j'=j-j_0\) by \(u^{-j'}\exp(c\delta u s)\). Use \(j=1+t_2\): the resulting \(u^{j_0-1}\) is a fixed prefactor, and each two-child witness top now has weight \(c/u\), whereas one-child top choices keep weight \(2c\). Thus the tree recursion has form \(G=x\exp(2cG+(c/u)G^2)\). At the trial \(Y_0=1/(2c)\) its coefficients are bounded by \(Y_0^{1-s}\exp[s(2cY_0+(c/u)Y_0^2)]\), by recursive height iteration at \(x=Y_0\exp[-2cY_0-(c/u)Y_0^2]\). Use all \(m\) available marks as in §2 (the \(j_0\) retained extra requirements pay probabilities once, not again in the unmarked pool), the \(\exp(c\delta u s)\) factor, and (5). For every valid \(s\)-row certificate in the small-singleton case the total bound is
\[
                O_{c,L,\delta,\sigma}(n^{2-m}\operatorname{poly}(s))
                          \ \mathcal R^s ,
\]
where the displayed rate \(\mathcal R\) tends, as \(\delta,\omega\to0\) and \(n\to\infty\), to \(2ec\,e^{-c(1-y_0^2)}<1\). The higher-degree main tree term and unmarked pool error are \(O(1/u)+O(\delta u)=O(\sqrt\delta)\). Marked tree positions still cost their bounded size polynomial independent of tree child degree, and \(h=2+t-v\) is fixed in each plane order. This first moment never enumerates coefficient values, since the closed-singleton test and deterministic two/three marks already necessary for every ring. It holds for all potential minimum detectors simultaneously.

The constant order is as follows. Fix the compact range \([c_0,3.12]\) for numerical margins and the fixed large \(K_0\) of §2. Choose a sufficiently small positive \(\sigma\) once, preserving the strict row supersolutions from (1) when all other errors vanish. Choose \(L\) sufficiently large and \(\delta=L^{-2}\); then \(\omega=LK_0\delta/\sigma\to0\), \(\delta\nu,\delta u\to0\), and \(LK_0\delta/\sigma\to0\), preserving the other strict margins even including the contamination cost. Increase \(L\) so \(\epsilon_L\le C e^{-\kappa L}\ll \delta\), enough for the subsequent heavy clean-witness step. Take \(K\) fixed sufficiently large for the star-shadow comparison at the chosen error tolerance, and its finite exploration caps afterwards. The exponential tail used to choose \(L\) is independent of \(K\), so this is not circular. Finally take \(n\to\infty\), so \(C\to c\) and \(a_n\to0\). All parameters are fixed at this last limit; no useful finite-size bound is claimed. Combining the two cases for singleton count proves
\[
 \Pr(\text{a light minimum residual detector with }s\ge M,\text{ structural event})
     \ \le\ O(n^{2-m})\sum_{s\ge M}\operatorname{poly}(s)\rho^s,\qquad \rho<1.
\]
In particular odd/mod-four detectors (\(m=3\)) have no light representatives with high probability, and mod-two (\(m=2\)) light minimum size is uniformly tight.

## 6. From light localization to the exact fixed-supercritical law

Use the dimension-two heavy vertex real-shadow and arithmetic comparison from the checked density-3.12 assembly, now at any fixed \(c>c_2\). The real-star lemma there already holds at **all** fixed supercritical densities: its pair transfer uses a short homogeneous interval entirely above \(c_2\), the continuous supercritical real-shadow curve, and capped finite root tests. The only previous dependence on 3.12 in the heavy geometry was the dirty incidence loss \(2\Delta_{P_K}/n\). Replace .133 by \(2\beta=.234<1/3\). The dense case \(s\ge\delta n^2/10\) still has clean violation count at least \((1/3-.234)ns-o_\delta(n^3)\); the sparse-total case at a hypothetical heavy \(s_v>\delta n\) still has \((1/2-.234)s_v n-s-o_\delta(n^2)>c'\delta n^2\). The unremoved portable fraction \(\epsilon_L\ll\delta\) is available by §1/§5, and the real-shadow defect and earlier mask drift can separately be arbitrarily small at this now fixed \(\delta\). Thus a heavy gauge-minimal detector in any of the three modes supplies the same older-real-shadow/current-arithmetic-open star witnesses. The rank-drop arguments from that packet (scalar comparison for \(\mathbb F_2\), soft-prime pair concentration for all odd primes, logarithmic subgroup image length for modulo four) rule them out by Xu v3 at the deterministic earlier density. No increasing event of torsion-freeness is used. Heavy exclusion here is conditional only on the witness, not on sparsity for the coefficient ring.

For odd primes and mod four the light counting exclusion with three marks, and the heavy exclusion, give elementary two globally. For prime two the tight light bound and heavy exclusion give tight minimum retained supports for every detected element. Original restoration is as in the checked \(3.12\) Poisson companion: a bounded full rational basis uses \(s\) distinct columns on \(v\le s\) labels, so the expected number of possible labeled basis codes ignoring other conditions is \(O_{s,c}(1)\); after conditioning only on their fixed required presences, total additional sample incidence along the support is tight. Integral projection from the original cokernel onto the retained one restores nonzero rows only in bounded deleted components with a dirty column touching the retained support. Thus a bounded retained representative lifts to a bounded original one, with arbitrarily high limiting probability. Minimize once again on the original rows. Bounded actual original detectors with \(f>v\) have expected count \(O(1/n)\), whereas \(f\ge s\ge v\). The remaining strict \(f=s=v\) seeds, private portable and public wave-blocking tests, independent actual torsion pairings, and factorial-moment Poisson count are exactly §§2–4 of the [scalar rank manuscript](linial-meshulam-d2-poisson-rank.md). The series converges here since \(z\le c t_c<.323<1/2\). This proves the claimed fixed-supercritical extension by the above certificate.

**Limits and priority.** No claim is made at the onset, and a polynomial approach to the onset would require separate quantitative arithmetic/real-shadow estimates in a shrinking density range. [Xu v3, Thm. 9.1](https://zenodo.org/records/25005834) already gives a positive fixed-density probability from the bare motif at \(c\ge58/5\) and contradicts the old torsion-free-away-from-onset conjecture. This manuscript's advance would be the complete fixed-supercritical integral group law in dimension two, subject to external review.