# Exact linear programming for stochastic domination between finite trees

Research manuscript; internally proof-checked, not externally refereed. Given any finite rooted trees \(T,T'\) and a fixed finite terminal height \(H\), there is an explicit rational linear program deciding whether \(T\) stochastically dominates \(T'\): for every common iid vertex-label law \(\mu\) and every measurable target \(B\) of length \(H\), \(T\) has a root-to-level-\(H\) path with label word in \(B\) with probability at least as large as \(T'\) does. In the proof the root label is not part of the word. Trees need not be regular or have all leaves at level \(H\). The 1994 definition quantifies every truncation depth, so its literal relation on finite trees is decided by running these tests up to the larger height. The program is of polynomial size for each fixed \(H\); for arbitrary finite \(H\), its size is finite but may grow with the height. If domination fails, a witness is a finite-alphabet target with a single common rational iid law, or equivalently a finite union of boxes with rational endpoints under the common uniform law on \([0,1]\).

**Original problem and prior.** Pemantle–Peres, [*Domination Between Trees and Application to an Explosion Problem*](https://doi.org/10.1214/aop/1176988855), Ann. Probab. **22** (1994), Proposition 6 and the [remarks following it](https://arxiv.org/pdf/math/0404044#page=11), classify height two by weak majorization and explicitly discuss the unresolved description at height three. Pemantle's [1995 *Tree-Indexed Processes*, §5, pp. 210–211](https://projecteuclid.org/journals/statistical-science/volume-10/issue-2/Tree-Indexed-Processes/10.1214/ss/1177010038.pdf#page=12) and Peres's [1999 lectures, §21](https://www.statslab.cam.ac.uk/~grg1000/teaching/peres99probability.pdf#page=81) restate the issue. We use the same product recursion already present in the 1994 work. The new assertion is a rational polyhedral description of **all** domination inequalities for each finite height, using supporting planes for the logarithmic recursion, and a matching finite-alphabet realization by a common small parameter. This concerns unrestricted Borel targets; it does not classify the alternative order restricted to upward-closed targets. This does not resolve domination of arbitrary infinite trees, the separate graded-graph/path Sidorenko question, or the capacity conjectures in the same survey. Targeted searches of the exact question and LP/tropical/algorithmic variants did not locate this description; that is not priority certification.

## 1. Recursive cones and the test

For a rooted tree \(S\) to be tested at height \(h\), let \(q_S\) be the probability that **no** root-to-level-\(h\) path meets the height-\(h\) target, and set \(u_S=-\log q_S\) when \(q_S>0\). If no such paths exist, \(q_S=1\). At height zero the comparisons are trivial; assume \(H\ge1\). The trees can first be truncated at level \(H\). Let \(\mathcal T_h\) be the finite list of distinct rooted subtree shapes at depth \(H-h\) in the two given trees, regarding each as a tree to be tested at remaining height \(h\). For \(h\ge2\), let \(M_h\) have rows indexed by \(\mathcal T_h\) and columns by \(\mathcal T_{h-1}\), where \(M_h(S,S')\) counts children of the root of \(S\) with descendant shape \(S'\). An early terminal root gives a zero row. If neither tree has a length-\(H\) path both are trivially equivalent; otherwise all required lists are nonempty.

For any rational polyhedral cone \(C\subseteq\mathbb R_{\ge0}^{m}\), define \(D(C)\subseteq\mathbb R^m\) as follows. Introduce \(m+1\) vectors \(w^{(0)},\ldots,w^{(m)}\in C\) and offsets \(a_0=0,\ a_1,\ldots,a_m\ge0\), and impose
\[
 v_i\le a_j+w_i^{(j)}\quad(1\le i\le m,\ 0\le j\le m),\qquad
 v_i=a_i+w_i^{(i)}\quad(1\le i\le m).
\tag{1}
\]
The projection onto \(v\) is \(D(C)\). In particular \(v_i=\min_j(a_j+w_i^{(j)})\). Conversely the coordinatewise minimum of any finite family of planes \(a_j+w^{(j)}\) with \(w^{(j)}\in C\), \(a_j\ge0\) and at least one \(a_j=0\), belongs to \(D(C)\): retain a plane achieving each coordinate minimum and a zero-offset plane, reusing a plane if necessary. The zero-offset plane need not be a minimizer of a listed coordinate. This is a single linear system, with no disjunctions; the coordinate attaining its minimum simply has its own designated support plane. In particular \(D(C)\) is a closed rational polyhedral cone (linear projection of a polyhedral cone), contained in the nonnegative orthant.

Use the cones
\[
 C_1=\big\{(r\,\deg_{\rm root}S)_{S\in\mathcal T_1}:r\ge0\big\},\qquad
 C_h=M_h D(C_{h-1})\quad(2\le h\le H).
\tag{2}
\]
At the specified depth \(H\), the exact domination test is that \(u_T\ge u_{T'}\) for every \(u\in C_H\). Equivalently, over the lifted cone in (2) test feasibility of \(u_{T'}-u_T\ge1\): infeasibility means domination.

## 2. Every iid target obeys the cone constraints

At height one, if a single label misses the target with probability \(p>0\), each tree with \(d\) children misses with probability \(p^d\), giving (2). Next work with finitely many label values. To ensure finite logarithms also for conditional targets, independently erase each label with small probability \(\eta>0\), and demand that a witnessing word have no erasures. For each root value and every remaining tree of positive remaining height, the conditional failure probability is then positive: erasing all first-step labels of its finite subtree suffices. If a root value is erased, its conditional remaining target is just empty. This construction leaves the first-step subtrees independent and applies with a single common iid law of label and erasure mark throughout.

For a height-\(h\) target \(B\), condition on the first label value \(X=x\) for a particular root child. Its conditional continuation target \(B_x\) has length \(h-1\). Let \(b(x)\) denote the vector of negative log conditional failure probabilities for the list \(\mathcal T_{h-1}\) using this target and the same iid law on all later vertices. By induction \(b(x)\in C_{h-1}\). With \(p_x=\mathbb P(X=x)>0\) the unconditional negative log failure for a single child of type \(i\) is \(v_i=-\log\sum_x p_x e^{-b_i(x)}\). Different child subtrees are disjoint and independent, so the root vector is \(M_h v\).

For each \(i\), the tilted weights \(p_x^{(i)}=p_x e^{-b_i(x)}/\sum_y p_y e^{-b_i(y)}\) satisfy
\[
 w^{(i)}=\sum_x p_x^{(i)}b(x)\in C_{h-1},\qquad
 a_i=\sum_x p_x^{(i)}\log(p_x^{(i)}/p_x)\ge0,\qquad
 v_i=a_i+w_i^{(i)} .
\]
For every coordinate \(k\), Jensen for the logarithm with weights \(p^{(i)}\) gives \(v_k\le a_i+w_k^{(i)}\). The un-tilted weights give the same upper bound with \(a_0=0\) and \(w^{(0)}=\sum_xp_x b(x)\). This is (1). The nonnegativity of the displayed entropy follows also from Jensen. Thus \(M_hv\in C_h\).

Any measurable target under a common iid law is approximable in that law's \(h\)-fold product measure by a finite union of measurable rectangles, using the algebra generating the product sigma-algebra (altering a completion-measurable target on a null set has no effect). The rectangle factors together give a finite measurable partition of the single-label space, hence a finite-alphabet target. A union bound over the finitely many tested paths bounds every error in success probabilities by its path count times the single-word approximation error. Removing the erasure regularization likewise changes probabilities by at most the chance that a label in one of the finite trees is erased. Thus every strictly positive failure vector of any iid target has its negative logarithms in the closed cone. More generally an inequality of failure probabilities valid for all these finite erased targets passes to all targets by continuity, including zero failure probabilities; no logarithm of zero is needed.

## 3. Every cone vector is realized asymptotically

For every \(u\in C_h\) we construct, as \(\epsilon\downarrow0\), finite-alphabet models with a common iid label law for which
\[
 q_S(\epsilon)\asymp \epsilon^{u_S}
 \qquad(S\in\mathcal T_h).
\tag{3}
\]
Here both comparison constants are finite and positive, independent of \(\epsilon\); a single model at each \(\epsilon\) is used for the entire list. The alphabet and acceptance target of such a family may be fixed as \(\epsilon\) varies. At height one, choose a label that misses with probability \(\epsilon^r\) for the ray parameter in (2) and include the other label in the target. This proves (3), even for \(r=0\) or a zero degree.

For \(h\ge2\), take a lift \(u=M_h v\) with supporting vectors and offsets in (1). By induction obtain \(m+1\) lower-height models, one for each \(w^{(j)}\), with the same parameter \(\epsilon\) but otherwise possibly different alphabets and probabilities. Use at each vertex an iid label consisting of a product of independent coordinates of these \(m+1\) types, and one independent selector coordinate \(J\) with probabilities
\[
 p_j(\epsilon)=\frac{\epsilon^{a_j}}{\sum_{\ell=0}^{m}\epsilon^{a_\ell}}\qquad(0\le j\le m).
\]
The target of length \(h\) checks the selector in its **first** label only; if it is \(j\), it looks at the \(j\)-coordinate of each of the *remaining* labels and tests the lower-height target for \(w^{(j)}\). Thus the continuation marks under this condition still have the required iid law, and the same product law applies at every vertex of every tree. Since \(a_0=0\), the denominator lies between \(1\) and \(m+1\) for \(\epsilon\in(0,1)\). For child type \(i\), the sum of the \(m+1\) nonnegative weighted conditional failure probabilities is of order \(\epsilon^{\min_j(a_j+w_i^{(j)})}=\epsilon^{v_i}\), with no cancellations. Taking products for independent child subtrees gives (3) for the root list.

It follows that \((- \log q_S(\epsilon)/\log(1/\epsilon))_S\to u\). In particular the closed conic hull of finite log failure vectors equals \(C_h\). If the cone contains \(u_{T'}>u_T\), (3) implies \(q_{T'}(\epsilon)<q_T(\epsilon)\) for sufficiently small \(\epsilon\), disproving domination. The linear data in (1)–(2) are rational, so when the lifted feasibility test succeeds, a rational feasible full lift can be chosen (e.g. by rational elimination or basic solutions). Choose a dyadic \(\epsilon=2^{-L}\) with \(L\) divisible by the finitely many denominators of all chosen exponents in the recursive lift. Then all mixture weights and height-one label probabilities in the construction are rational, since the finite products are rational as well. Taking \(L\) sufficiently large ensures the strict inequality. The common law can also be represented by rational-length intervals partitioning \([0,1]\); pulling back the finite word target gives the claimed finite union of boxes.

No elimination is required for implementation: keep (1), the incidence equations \(u=M_hv\), and separate lower-constraint copies for each of the \(m+1\) supporting vectors. If \(N\) is the number of vertices in the two input trees, each list has at most \(N\) coordinates, each cone level has at most \(N+1\) copies of the preceding lifted system, and at each node of that system there are only polynomially many additional variables and inequalities with coefficients of polynomial bit length. This gives a rational LP with \(N^{O(H)}\) description size for fixed \(H\). At height two, the minimum of lines \(a+rd\) in the degree \(d\), with \(a,r\ge0\) and a zero-offset line, describes the increasing concave functions of the degree with value zero at \(0\) on the finite list. Comparing their sums gives the known weak-majorization test (one can use the generators \(d\mapsto \min(d,s)\)). The same supporting-plane recursion therefore genuinely extends the earlier shape comparison to all finite heights.