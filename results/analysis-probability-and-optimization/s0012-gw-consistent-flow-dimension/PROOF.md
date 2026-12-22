# Full-dimensional nonuniform consistent flows on a heavy-tailed Galton–Watson tree

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed. [Lyons–Pemantle–Peres, Unsolved Problems Concerning Random Walks on Trees, Question 3.2](https://rdlyons.pages.iu.edu/pdf/opentree7.pdf#page=9) (1997) asks whether a consistent flow rule different from the limit-uniform flow almost surely has dimension strictly below \(\log m\) on a leafless Galton–Watson tree of finite mean \(m>1\). The same conjecture appears in [their 1995 paper, §7 and §10 Question 1](https://rdlyons.pages.iu.edu/pdf/dimgw8.pdf#page=31), independently attributed in the 1997 text to Kaimanovich (1993). The 1995 paper proves drop under an equivalent finite stationary law. Its [§4, PDF p.11](https://rdlyons.pages.iu.edu/pdf/dimgw8.pdf#page=11) defines dimension of a probability measure as the least dimension of a set of full measure. We use exactly this upper/full-mass notion, not the lower dimension over positive-measure sets and not exact dimensionality.

**Theorem (negative answer to Question 3.2).** There is a leafless offspring law with mean \(m\in(2,3)\) and \(\mathbb E[N(\log(1+N))^s]<\infty\) for every finite \(s>0\), and a Borel isomorphism-invariant consistent flow rule \(M\), such that almost surely
\[
 M(T)\ne {\rm UNIF}_T,\qquad \dim_H M(T)=\log m .
\]
Every child transition of \(M\) has positive probability on leafless trees. The law has no finite moment of order \(1+\epsilon\) for any \(\epsilon>0\), so this complements the [finite-power-moment strict-drop theorem](lyons-pemantle-peres-consistent-flow-dimension-drop.md). The rule will sometimes travel between rare very high-degree vertices; enough entropy is accumulated at each such vertex to pay for the following route. The key is to route to a high-degree vertex using information that never reads its child subtrees.

## 1. Offspring, visibility, and regular candidate probability

For \(n\ge2\) set \(D_n=\lceil e^{n^2}\rceil\); use the same formula for \(D_1\). For \(n\ge2\) give \(D_n\) probability \(p_n=c e^{-n}/D_n\) with a fixed small \(c>0\), and give all remaining probability to \(N=2\). This has the required moment properties, and \(m=2+\sum_{n\ge2}p_n(D_n-2)\in(2,3)\). Call a vertex of degree of offspring \(D_n\) a type-\(n\) marker. Define
\[
 B_n=D_{\lfloor n^{1/3}\rfloor},\qquad
 L_n=\left\lfloor\frac{\log D_n-n^{3/2}}{\log m}\right\rfloor .
\]
We only use \(n\ge2\); \(L_n\ge0\). A type-\(n\) marker is visible at the root if one can reach it in at most \(L_n\) downward steps with all vertices strictly before the marker having offspring at most \(B_n\). A length-zero route is allowed. The intrinsic rank \(R(T)\) is the supremum of visible indices at the root, with \(0\) for none and \(\infty\) for an unbounded set. Every individual visibility event is a finite-depth Borel function of the rooted tree. For the Galton–Watson law \(\mathbb P\), even discarding the cutoff, for a fixed root
\[
 \mathbb P(\text{type }j\text{ visible})
 \le p_j\sum_{h=0}^{L_j}m^h
 \le C m^{L_j}p_j\le C e^{-j^{3/2}-j}. \tag{1}
\]
Consequently the rank is finite almost surely at every vertex. We will use the same union bound also conditional on a specified root type.

For a target \(n\), call a route *censored admissible* if it is a visibility route to type \(n\) and at no nonterminal vertex along it is a type \(j\) with \(n<j<n^3\) visible. Call the rooted subtree \(n\)-eligible in the censored sense if it has such a route. Its probability \(q_n\) satisfies, for all sufficiently large \(n\),
\[
 c' e^{-n^{3/2}-n}\le q_n\le C e^{-n^{3/2}-n}. \tag{2}
\]
For the upper bound use (1). For the lower bound let \(X_n\) count markers of type \(n\) at exactly depth \(L_n\) all of whose ancestors along that path have offspring at most \(B_n\). The intervening branching process with reproduction \(N{\bf1}_{N\le B_n}\) has mean \(\bar m_n=m-O(e^{-n^{1/3}})\) and offspring second moment at most \(B_n m\). The terminal marker checks are iid Bernoulli \(p_n\), independent of the explored ancestors, so
\[
 \mu_n:=\mathbb E X_n=p_n\bar m_n^{L_n}\asymp e^{-n^{3/2}-n},\qquad
 \mathbb E X_n^2\le \mu_n+C B_n\mu_n^2 .
\]
For the first equivalent, \(m^{L_n}\) lies between \(m^{-1}D_n e^{-n^{3/2}}\) and \(D_n e^{-n^{3/2}}\), and \(L_n\log(\bar m_n/m)\to0\). The second moment follows from the usual variance recursion for this bounded-offspring process: its level-\(L_n\) factorial second moment is at most \(C B_n\bar m_n^{2L_n}\), by summing over the first distinct children of two descendants (a geometric sum since \(\bar m_n\) is bounded away from one). Here \(B_n\mu_n=o(1)\).

Condition on a designated path in \(X_n\), including its prescribed ancestor offspring counts and the count \(D_n\) at its endpoint. Off-path child subtrees are independent ordinary Galton–Watson subtrees. A forbidden higher visibility \(n<j<n^3\) from one of the path's nonterminal vertices must diverge into one of those off-path subtrees *before* the terminal marker: no vertex on the chosen path is a type-\(j\) marker, and \(B_j<D_n\), since \(\lfloor j^{1/3}\rfloor<n\), so such a route could not traverse the terminal marker. The at most \(L_n B_n\) divergence subtrees have total conditional chance at most
\[
 C L_n B_n\sum_{j>n}m^{L_j}p_j=o(1)
\]
of containing any forbidden marker within its relevant distance. The bound simply counts all vertices therein through depth \(L_j\), ignoring the cutoff. Thus the expected number \(Y_n\) of censored admissible markers at exact depth \(L_n\) is at least \((1-o(1))\mu_n\). Formally this conditional argument can be applied to each Ulam-labelled potential path under that path's own existence/offspring conditions, and then summed, without choosing a path by inspecting its off-path subtrees. Since \(Y_n\le X_n\), the second moment bound and Cauchy–Schwarz give \(\mathbb P(Y_n>0)\ge c'\mu_n\). This proves (2).

**Non-revelation property.** Testing censored \(n\)-eligibility, and finding shortest censored admissible routes, can be done without revealing any child subtrees at any type-\(n\) marker. Indeed the visibility-\(n\) search itself stops there (the degree already exceeds \(B_n\)), as does every higher visibility search used in the test, since \(B_j<D_n\) for \(j<n^3\). The searches start only at nonterminal vertices of candidate visibility-\(n\) routes; to reach any strict descendant of a type-\(n\) marker from such a search without previously crossing a marker would be impossible. More formally the computations are functions of the tree cut at the first type-\(n\) marker on every ray, with the offspring count of each cut vertex retained but not its children or their descendants. These are finite computations in the sense of bounded (potentially enormous) search depth for each \(n\).

## 2. A single intrinsic flow rule

Call a route *admissible* if it is a visibility route to type \(n\) and every nonterminal vertex along it has **actual rank exactly \(n\)**. If a route starts at the requested type-\(n\) marker, the length-zero route is admissible with no rank test. On a leafless rooted tree choose the following transition at the current root, always treating its descendant tree as the whole input.

* If the root is a type-\(k\) marker and has rank \(k\), put \(n=k+1\). When there is any child subtree having an admissible route to type \(n\), the planned transition is uniform among all such children.
* Otherwise, if the root has finite rank \(n\ge2\) and there is a positive-length admissible route to type \(n\), the planned transition is uniform among the children that begin a shortest such route. This clause also applies at a smaller type marker of rank \(n\), rather than confusing it with the terminal type-\(n\) marker.
* Whenever a planned transition at index \(n\) exists, use it with probability \(1-2^{-n}\) and use the uniform split among all actual children with the remaining probability. If no plan exists, use only the uniform split.

These cases are exclusive, with the first case using the default if its own planned split does not exist. On an arbitrary infinite locally finite tree that is not leafless one can use the uniform split among children having an infinite descendant tree; at later vertices apply the entire rule afresh to that descendant tree. Every such split is Borel and invariant under rooted tree isomorphism: visibility, lengths and admissibility are measurable tests on descendant trees (rank is a countable test), and no ordering or external marks are used in the splits. Multiplying the local transitions gives a probability measure on infinite rays, defining a consistent flow rule on every infinite tree in the sense of [LPP, §5](https://rdlyons.pages.iu.edu/pdf/dimgw8.pdf#page=12). Every edge of a leafless tree has positive transition probability by the default or the uniform part. Choosing an initial child of a shortest route reduces the shortest remaining length by one, since a shorter suffix could be prepended to produce a shorter route at the current root. Thus the planned routing terminates at the marker in the prescribed number of steps. The stage after a type-\(k\) marker has at most \(1+L_{k+1}\) edges.

## 3. Fresh terminal branching and comparison to the true rule

Fix a sufficiently large integer \(k_0\) and condition the root to have type \(k_0\). First run an auxiliary route: at a type-\(k\) marker do the planned choices with \(n=k+1\) but using **censored** \(n\)-eligibility, ignoring the marker's actual rank, and then follow the shortest censored route to the type-\(n\) marker, uniformly among shortest first steps at each intermediate point. At stage \(n\), the censor level stays fixed despite those successive steps. Censored admissibility is preserved under taking suffixes, so shortest length decreases here too. Ignore the uniform noise of the true rule for this auxiliary route.

By the non-revelation property, conditional on all exploration and route randomization before the auxiliary route reaches a type-\(k\) terminal marker, that marker's \(D_k\) child subtrees are fresh independent Galton–Watson trees. One can reveal only the relevant finite truncated searches at each stage; at the marked terminal vertex its own offspring count is read, and not any variables in its children. For an elementary stopping-line justification, reveal an offspring variable only after all ancestors in the stage's search have been inspected, and suspend each search at the first type-\(n\) marker. Retaining that vertex's offspring variable still leaves the entire family of offspring variables strictly below it independent. The terminal vertex is selected from such cut vertices with extra independent route coins; conditioning on any selected cut vertex and all the allowed observations does not inspect its offspring descendants. At an earlier stage \(j\), all allowed searches stopped at its own selected type-\(j\) terminal, so no earlier search could inspect anything below that marker either. This gives the freshness assertion inductively, regardless of failed looks in other branches.

Consequently the censored eligible-child count at type \(k\) is binomial \({\rm Bin}(D_k,q_{k+1})\) conditional on the routed past. By (2), with
\[
 J_k=\left\lceil e^{k^2-2k^{3/2}}\right\rceil,
\]
the probability it is less than \(J_k\) is at most \(\exp(-D_k q_{k+1}/8)\) for all large \(k\). The latter bounds are summable and their tail from \(k_0\) tends to zero, since \(D_k q_{k+1}\ge c'e^{k^2-(k+1)^{3/2}-(k+1)}\). Stop the auxiliary route at a failed count. A conditional union bound proves high probability of success at all its stages. This is an annealed statement about the tree and the auxiliary path, not a claim that all possible terminal vertices are good.

We next remove the auxiliary censoring by a separate deterministic-depth count. Take a constant \(C_0\) large enough that for each stage \(n\) every vertex that can belong to any compared route or route candidate along a nonfailed route has depth at most \(C_0 n^3\). Indeed the path to this stage has length at most \(\sum_{j\le n}(1+L_j)=O(n^3)\), and all route candidates from any point in it have length at most \(L_n\). We count candidate route vertices, not the much deeper vertices whose ranks their visibility queries may inspect. Let \(\mathcal G\) be the event that for every \(n\ge k_0\) no vertex at depth at most \(C_0n^3\) has any visible index \(j\ge n^3\). Conditional on the root type \(k_0\), the expected number of such vertices for stage \(n\) is at most
\[
 C D_{k_0}m^{C_0n^3}\sum_{j\ge n^3}m^{L_j}p_j
 \le C \exp(k_0^2+C_1n^3-c_1 n^{9/2}) .
\]
For positive-depth vertices this is (1) and the conditional expected generation size \(D_{k_0}m^{h-1}\). The conditional root term is bounded by the same expression: its own type cannot be \(j\ge n^3\), and the expected number of other reachable type-\(j\) markers is bounded by \(D_{k_0}p_j\sum_{h=1}^{L_j}m^{h-1}\). The summed bound over \(n\ge k_0\) is small for large \(k_0\). Thus \(\mathcal G\) and all auxiliary count successes hold simultaneously with positive probability, by a union bound, without conditioning the freshness argument on \(\mathcal G\).

On \(\mathcal G\), each visited type-\(k\) marker at the start of a stage has actual rank \(k\): it is self-visible, higher indices \(k<j<k^3\) cannot start past its degree \(D_k>B_j\), and \(j\ge k^3\) are excluded at its depth. On the candidate vertices for stage \(n\), actual rank equals \(n\) if and only if \(n\) is visible and no index \(n<j<n^3\) is visible. An admissible target-\(n\) path itself certifies \(n\)-visibility at every intermediate vertex via its suffix. Thus on \(\mathcal G\) the exact and censored eligible sets and shortest choices coincide at every point of the auxiliary route, and a smaller marker encountered on that route uses the routing clause, not its own branching clause. We can couple the true \(M\)-ray to this auxiliary route by using common planned choices until a uniform-noise step is taken. Conditional on any successful auxiliary route and its tree in \(\mathcal G\), the chance always to use the planned choices is at least
\[
 \prod_{n\ge k_0+1}(1-2^{-n})^{1+L_n}>0.
\]
Use independent coins with these stage-dependent probabilities; there are at most \(1+L_n\) relevant steps at stage \(n\). The product is positive since \(L_n=O(n^2)\). This shows a positive joint probability, and hence a positive probability of trees with positive \(M(T)\)-mass of such rays.

## 4. Dimension and nonuniformity almost surely

On any ray coupled through every successful stage, the \(M\)-transition when leaving type \(k\) for a planned eligible child is at most \(1/J_k\): if \(C_k\ge J_k\) children are eligible, then \((1-2^{-k-1})/C_k+2^{-k-1}/D_k\le1/C_k\). No other transition can increase a cylinder's mass. Thus by any time in stage \(n\) after all earlier stages have begun, the negative logarithm of the cylinder mass is at least
\[
 \sum_{k=k_0}^{n-2}\log J_k=\frac{n^3}{3}(1-o(1)).
\]
Its depth is at most \(\sum_{j=k_0+1}^{n}(1+L_j)=\frac{n^3}{3\log m}(1+o(1))\). The possible omission of the last marker factor accounts for the whole unfinished stage and has no asymptotic effect. Each stage includes at least one edge, so the stage index grows along the ray. It follows that the lower local dimension \(\liminf_d(-\log M(T)([v_d]))/d\) at such a ray is at least \(\log m\), where \(v_d\) is its depth-\(d\) vertex.

For clarity, if a set of positive mass has lower local dimension at least \(s\), then every full-mass Borel set has Hausdorff dimension at least \(s\). For \(s'<s\), restrict to a positive-mass subset on which all sufficiently deep cylinders have mass \(\le e^{-s'd}\) with a common starting depth; the restricted measure has the same upper bound for each cylinder that meets this subset. Cylinder balls are the balls of the tree boundary ultrametric, so the usual mass distribution estimate applies. Here the ambient boundary has dimension at most \(\log m\), since \(\mathbb EZ_d=m^d\) and the expected Hausdorff cover cost at any exponent \(>\log m\) is summable. We have proved full-mass dimension \(\log m\) for the rule on an event of positive probability in the tree law (root type \(k_0\) itself has positive probability).

In almost every Galton–Watson tree some descendant subtree realizes that positive-probability event: conditional on the finite generations before level \(d\), all \(Z_d\) subtree laws at level \(d\) are independent copies, and \(Z_d\to\infty\) almost surely in this leafless supercritical model. The relevant event can be taken as the Borel event of positive \(M\)-mass on rays with the just-displayed lower-local-dimension condition, expressed via cylinder masses. Since every finite cone in our model has positive \(M(T)\)-mass, consistency transfers that full-dimensional positive mass from the successful descendant, and the embedding of its boundary only rescales distances by a constant. Therefore \(\dim_H M(T)=\log m\) almost surely.

Finally the local split differs from the limit-uniform split with positive probability. Use again the root conditioned to be type \(k\) large, and specify one of its \(D_k\) children for the computation (an arbitrary Ulam index, not part of the rule). The Galton–Watson martingale limit \(W\) is positive with mean one by the \(N\log N\) condition, and the limit-uniform split at this root is \(W_i/\sum W_j\). Choose \(a>0\) with \(\mathbb P(W>a)>0\). For large \(k\), the specified child is censored ineligible with probability \(1-o(1)\) by (2), the sum of the iid \(W_i\) is at most \(2D_k\) with probability \(1-o(1)\) by the weak law, and at least one censored eligible child exists and \(\mathcal G\) holds with probability \(1-o(1)\) by §3. Intersect these with \(W_1>a\); the intersection has positive probability by a union bound. On it the child's actual \(M\)-transition is \(2^{-k-1}/D_k\), strictly less than its limit-uniform transition \(a/(2D_k)\) for large \(k\). Almost surely some descendant subtree exhibits such a local difference by the same generation argument. If the two boundary flows agreed on the whole tree they would agree at every positive-mass descendant by consistency and strict positivity, contradiction. Hence \(M(T)\ne{\rm UNIF}_T\) almost surely.

The heavy stars make high-degree return to the chosen increasing route index possible without an equivalent finite stationary environment law. In particular this does not contradict the original stationary-flow theorem, and does not assert a maximal lower dimension or exact dimensionality of our rule.

## Independent overlapping work

Siyuan Li, [*A counterexample to dimension drop for consistent flows on Galton–Watson trees*](https://hexagonmath.org/2612.04644v1), December 20, 2026, independently disproves the conjecture with positive tree probability using a distinct maximizer-score rule. The present package additionally gives strictly positive transitions, full full-mass dimension almost surely, and the complementary [finite-power-moment strict-drop theorem](lyons-pemantle-peres-consistent-flow-dimension-drop.md). The pinned draft and Li’s commit dates are not conclusive evidence of first public accessibility.
