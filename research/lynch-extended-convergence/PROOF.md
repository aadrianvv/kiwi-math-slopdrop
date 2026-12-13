# All-order first-order probabilities for sparse relations and random maps

**Research draft.** The two motivating questions are J. Lynch's Luminy 1995 problems on extended first-order convergence for several random unary functions and for the random graph with edge probability $1/n$ [1, §§4.8.1(1), 4.8.2(3)]. The same argument treats both. It gives more than ordinary convergence or a leading term.

## 1. Statement

Take a fixed finite vocabulary on $[n]$. Independently sample any combination of:

* Uniform random maps $[n]\to[n]$ and uniform partial maps $[n]\to[n]\cup\{\bot\}$. An undefined value is not a new domain element. Each source and each map use independent choices.
* Relations $j$ of fixed arities $d_j\ge2$. For relation $j$, specify an allowed set of equality patterns of its argument positions and a group of permutations of the positions preserving this set. Independently include each orbit of allowed tuples with probability $c_j n^{1-d_j}$, where $c_j>0$ is fixed. An included orbit contributes every tuple in it.

The binary relation on unordered pairs of distinct vertices gives $G(n,c/n)$. Maps can be used via their binary graphs; nested function terms for total maps can equivalently be eliminated by first-order quantification.

**Theorem.** For every first-order sentence $\varphi$, there are coefficients $a_k$ such that, for every integer $K\ge0$,
$$
 \Pr(M_n\models\varphi)=\sum_{k=0}^K a_k n^{-k}+O_{\varphi,K}(n^{-K-1}).
 \tag{1}
$$
The coefficients are real analytic in the positive density parameters, and the error is locally uniform there. Moreover either the probability is $O(e^{-\eta n})$ for some $\eta>0$, or for an integer $s\ge0$ and some $\beta>0$ it is
$$
 \beta n^{-s}+O(n^{-s-1}).
$$
The alternative and $s$ are independent of the positive parameter values.

The last assertion implies the extended convergence law as formulated in [1]. In particular it applies at the critical graph density $c=1$. No claim about arbitrary rates of approach to the prescribed probabilities is intended: an arbitrary perturbation of $c/n$ can preclude (1).

The idea is to keep the neighborhoods of *all* short cycles, including collisions, with a radius determined by the formula. Inclusion-exclusion over subsets of the cycles is truncated by **excess**, not by vertex count or number of cycles. At bounded excess the relevant exponential generating functions are entire. To justify the truncation one must control the absolute size of the retained inclusion-exclusion terms even on exceptional structures.

## 2. Atoms, neighborhoods and their probabilities

One **atom** is one present tuple orbit, or one specified map value. Treat an undefined value at $x$ as a tagged two-place atom with endpoints $(x,x)$, distinct from a self-map value. This tag records the slot outcome and does not create adjacency between different elements. For a finite collection of atoms on $v$ ground vertices use its bipartite incidence multigraph: one node per ground vertex, one per atom, and one incidence per argument position. Preserve all atom data, including the orientation of map values. An atom of arity $d$ has $d$ incidences, with multiplicities. Write
$$
 w(H)=\sum_{A\in H}(d_A-1),\qquad s(H)=w(H)-v(H).
$$
Thus $s$ is the number of incidence edges minus the number of incidence nodes. A connected component has cycle rank $s+1$. Distances on ground vertices count Gaifman steps, each traversing one atom; equivalently they are half the incidence distances.

Fix an integer $L\ge 2$. A short cycle is a simple cycle of length at most $L$ in the underlying simple incidence graph, or a pair (atom, endpoint) with incidence multiplicity at least two, counted once and assigned length two. This convention avoids arbitrary ordering of indistinguishable parallel incidences. Different short cycles can be represented by different binary cycle-space vectors, choosing two parallel edges for each such pair.

Write $\mathcal C$ for the set of all short cycles. For $S\subseteq\mathcal C$ use as seeds all ground vertices on cycles of $S$. For a fixed integer $R\ge1$, let $H(S)$ expose **every** atom touching a ground vertex at distance $<R$ from the seeds, with all its endpoints, and no other atoms. Include the seeds. Write $I$ for this interior set, $b=|I|$ and $v=v(H(S))$. The empty selection has empty neighborhood. The ground vertex set is the closed $R$-ball about the seeds. Each component of a nonempty exposure contains a selected cycle. In particular $s(H(S))\ge0$. Every incidence node is at incidence distance at most $D=2R+1$ from a selected cycle.

All these exposures can be defined for arbitrary seed sets too. The following two elementary facts are important.

1. If $T\subseteq S$, then $H(T)$ can be reconstructed from $(H(S),S)$ given $T$: repeat the exposure inside $H(S)$. Every path from the smaller seed set of at most $R$ steps is recorded, as is every atom incident with its interior. No path is created. The same holds for unspecified edges between boundary vertices: we neither require nor use their absence.
2. A finite marked shape $(H,S)$ is admissible if its atoms are legal and distinct, each map slot has at most one recorded outcome and each interior slot exactly one, the selected cycles are present, and exposing from them inside $H$ returns exactly $H$. This includes the empty shape. For a fixed injection of its ground vertices into $[n]$, it suffices to prescribe the recorded atoms and forbid any further atom meeting $I$. Indeed a new shorter route into the interior would require a first missing step starting in the interior.

For each relation $j$, let $P_j(u)$ be the number of allowed orbits on $u$ vertices. It is polynomial of degree at most $d_j$: for each possible support size $h$ there are $\binom{u}{h}$ choices of the support and a fixed number of full-support orbits on it. Put $N_j(n,b)=P_j(n)-P_j(n-b)$. Let $m_j$ count its atoms in $H$. For each map $i$ let $m_i$ count its recorded slots and $\epsilon_i=0$ for a total map, $1$ for a partial map. Relation and map indices are distinct. The expected number of selections realizing the given isomorphism type is exactly
$$
 \frac{(n)_v}{|\operatorname{Aut}(H,S)|}
 \prod_i (n+\epsilon_i)^{-m_i}
       \left(1-\frac b{n+\epsilon_i}\right)^{n-m_i}
 \prod_j \left(\frac{c_j}{n^{d_j-1}}\right)^{m_j}
       \left(1-\frac{c_j}{n^{d_j-1}}\right)^{N_j(n,b)-m_j}.
 \tag{2}
$$
Here $(n)_v$ is falling factorial, $0^0=1$, and the count is zero for $v>n$. Automorphisms are permutations of the ground vertices preserving the data and the selected cycle set. Each actual selection of this shape arises from exactly that many injections. All unprescribed map sources are outside $I$ and must avoid $I$ as target. The remaining relation choices meeting $I$ must be absent. Crucially, (2) does **not** forbid other short cycles.

For any fixed connected rooted exposure about one vertex, of possibly different radius, the same formula holds with the rooted automorphism group and the seeds specified instead of marked cycles. In particular a legal tree exposure has $s=-1$ and expected number of roots asymptotic to a positive constant times $n$. This follows directly by taking limits in (2): each avoidance factor has a positive limit since $b$ is fixed and $N_j(n,b)=O(n^{d_j-1})$. All limits here are uniform on compact subsets of the positive parameter space.

## 3. Locality with an exponentially small error

Apply Gaifman's normal form [2] to the relational translation of $\varphi$. It is a Boolean combination of basic sentences asking for $m$ centers at pairwise distances $>2r$ satisfying the same $r$-local test $\psi(x)$. The different basic sentences may have different $m,r,\psi$. The rooted exposure from $x$ of radius $r+1$ determines the entire induced relational ball of radius $r$, including negative facts, because every atom meeting that smaller ball is recorded. It also determines membership of vertices in that ball. Thus it determines the test, with no restriction to positive formulas.

First suppose some legal rooted tree exposure of this radius satisfies the test. Fix one such finite tree. Call a root valid when its exposure is exactly that rooted tree. Let $Y$ be the number of valid roots, $Z$ the number of ordered pairs of valid roots with intersecting exposures (including the diagonal), and $X$ the maximum number of pairwise vertex-disjoint valid exposures. We have
$$
 \mathbb EY=\Theta(n),\qquad \mathbb EZ=O(n),\qquad Y^2\le XZ.
$$
The first estimate is (2). For the second, intersecting roots are linked by a path of at most $2(r+1)$ Gaifman steps. Complete the atoms of the path by including all their arguments. There are finitely many possible connected patterns with two distinguished roots, including the trivial pattern. Each has $w\ge v-1$ and expected copies $O(n^{v-w})=O(n)$ by independence of prescribed slots and tuple orbits (an inconsistent prescription has probability zero). The last inequality follows by taking the intersection graph of the exposures: in a random ordering, the expected number of vertices earlier than all their neighbors is $\sum_u(1+\deg u)^{-1}\ge Y^2/Z$ when $Y>0$, and these vertices form an independent set. Cauchy-Schwarz now gives $\mathbb EX\ge(\mathbb EY)^2/\mathbb EZ=\Omega(n)$.

Changing one independent coordinate, either a map slot or a tuple-orbit indicator, changes $X$ by at most a fixed constant $B$. Indeed, remove from an optimal packing the exposures intersecting the arguments of the old or new atom. These are bounded in number by disjointness; every other exposure remains exact by the interior characterization in Section 2. Interchange the old and new structures for the reverse inequality.

For clarity, reveal the independent coordinates successively and take the Doob martingale for $X$. Each difference $U$ is bounded in absolute value by $B$. Its conditional variance is at most $B^2$ for a map slot and $B^2p$ for a Bernoulli coordinate of parameter $p$, since its conditional means for the two outcomes differ by at most $B$. These deterministic bounds sum to $O(n)$: the expected total number of relation atoms is $O(n)$. For $0<t\le1/B$, the elementary Taylor bound
$$
 \mathbb E(e^{-tU}\mid\text{past})
 \le \exp\!\left(\tfrac e2 t^2\mathbb E(U^2\mid\text{past})\right)
$$
and iteration give $\Pr(X<m)\le \exp(-t(\mathbb EX-m)+O(t^2 n))$. Choose a sufficiently small fixed $t>0$. Thus the failure probability is exponentially small. Disjoint closed $(r+1)$-balls have centers farther apart than $2r$, as required. This argument imposes no degree bound.

Next suppose no legal rooted tree exposure satisfies $\psi$. Each satisfying center has a cyclic incidence exposure of radius $r+1$. Its incidence nodes have distance at most $2(r+1)$ from the root, so a breadth-first tree plus a non-tree edge gives a cycle of length at most $4(r+1)+1$ (including the parallel-incidence case). The center is within $r+1$ ground steps of a ground vertex on it.

Take $r_*$ the largest radius in the normal form (or zero), $L=4(r_*+1)+2$ and $R=3r_*+3$. Inside $H(\mathcal C)$, for the latter kind of test, consider just the centers within $r+1$ of the cycle seeds. The exposure records their entire local tests and all paths relevant to checking pairwise distances $\le 2r$: all required steps start at distance $<R$ from the seeds. It follows that one can evaluate this basic sentence exactly on the marked exposure. For the former kind simply substitute true. Evaluate the original Boolean expression, including all negations, after these substitutions. This defines a bounded function $F(H,S)$, taking values in $\{0,1\}$, also on arbitrary marked exposures by using their own selected seeds. It depends only on the finite shape and not on $n$ or the positive densities. By a union bound,
$$
 \Pr\bigl({\bf1}_{M_n\models\varphi}\ne F(H(\mathcal C),\mathcal C)\bigr)
 =O(e^{-\eta n}).
 \tag{3}
$$
This is an existence argument; it does not require a procedure deciding whether an arbitrary sentence has a successful cyclic shape.

## 4. Two bounds for cycle neighborhoods

All constants below can depend on fixed $K,L,R$ and the vocabulary.

**Lemma 1 (entire majorant).** For every $A>0$ and integer $q\ge0$,
$$
 \sum_{\substack{(H,S)\ \mathrm{admissible}\\s(H)\le K}}
 \frac{A^{v(H)}(1+v(H))^q\,2^{|S|}}{|\operatorname{Aut}(H,S)|}<\infty,
 \tag{4}
$$
with one term per isomorphism type.

*Proof.* Every component has cycle rank $\rho\le K+1$ because all other components have nonnegative excess. In a connected component choose a basis for the span of its selected binary cycle vectors from those vectors. Every edge used by a selected representative occurs in the union of the basis supports. The nodes on the selected cycles thus number at most $L(K+1)$. There are at most $2^{K+1}$ distinct short cycles in the component, by the cycle-space bound, so marking a subset and the additional weight $2^{|S|}$ cost only a constant per component.

Use the nodes of the basis supports as roots of a breadth-first forest; every node lies within $D=2R+1$ of them. For $N$ incidence nodes and $a$ roots there are $N-a$ forest edges and only $a-1+\rho$ other edges. For each of the boundedly many other edges, choosing endpoints costs at most $N^2$ possibilities, with repetition allowed. Node types and incidence-position decorations contribute at most $C^N$ choices, since arities are bounded and the number of edges is $N-1+\rho$. An encoding can choose an ordering for the arguments of an orbit; forgetting the ordering modulo its group recovers the orbit.

For labeled nodes the exponential generating function of rooted forests of height at most $D$ and $a$ roots is $T_D(z)^a/a!$, where $T_0(z)=z$ and $T_{h+1}(z)=z\exp(T_h(z))$. Indeed the children of a root form an unordered set of rooted trees on disjoint labels. These functions are entire. So are the series after multiplying coefficients by fixed polynomials in $N$ and by $C^N$. This bounds the connected series, and taking an arbitrary unordered set of components exponentiates that series, still entire. We have relaxed the total excess constraint to the per-component bound, which suffices for an upper bound.

For the label normalization, each marked shape with $N$ nodes gives $N!/|\operatorname{Aut}(H,S)|$ distinct incidence descriptions with labeled nodes before any optional ordering choices. The two sorts are distinguished and each atom is determined by its data on the ground vertices, so an automorphism on ground vertices determines the action on the atom nodes. The earlier convention on parallel incidences adds no mark ordering. Since $v\le N$, convergence at all positive arguments proves (4), absorbing the final polynomial into an exponential. $\square$

**Lemma 2 (bounded witness).** If $s(H(\mathcal C))>K$, its atoms contain a subcollection $W$, with all arguments included, of bounded size and $s(W)>K$.

*Proof.* In any incidence component of positive excess, start with one selected cycle. A connected subgraph already constructed can be enlarged to gain at least one unit of cycle rank at bounded cost, until the desired rank or the component's rank is reached. Here are the details.

If a selected cycle is not contained, one such cycle lies within distance $2D+1$ of the subgraph. Indeed, the graph on selected cycles joining pairs at incidence distance at most $2D+1$ is connected: walk along any path of incidence nodes and choose a cycle within $D$ of each node, specifying the endpoint cycles at the endpoints. Start from the initial contained cycle and take the first uncontained one along a path in that graph. Add its edges and a shortest connecting path. The new cycle vector uses a new edge, so increases rank.

If all selected cycles are contained, construct a shortest-path forest to the current subgraph, rooted at all its nodes, of depth at most $D$. Adding this forest does not change the rank. If more rank is available, take a remaining edge and its two paths in the forest to the subgraph. Their addition increases rank, again with bounded cost.

Take positive-excess components until their accumulated excess exceeds $K$, using at most $K+1$ components. In each one it suffices to attain rank $\min(\rho,K+2)$, so only boundedly many additions are needed. Finally complete all touched atom nodes by adding any missing incidences and endpoints. Each new ground vertex costs at least one added incidence, so excess cannot decrease. This produces the required bounded $W$. $\square$

## 5. Truncation by excess

For any isomorphism-invariant function $|F|\le1$ of marked exposures set
$$
 \Delta(H(S),S)=\sum_{T\subseteq S}(-1)^{|S|-|T|}F(H(T),T).
$$
This is well defined by reconstruction, and $|\Delta|\le 2^{|S|}$. In each finite structure, Boolean-lattice inversion gives
$$
 F(H(\mathcal C),\mathcal C)=\sum_{S\subseteq\mathcal C}\Delta(H(S),S).
$$
If the full exposure has excess at most $K$, so does every smaller exposure. In fact adjoining any graph whose components all contain cycles cannot lower incidence excess: each component disjoint from the previous graph contributes nonnegative excess, and in a component touching the previous graph every new node can be attached along a forest using one new edge per new node.

Write $E_K$ for the event that the full excess is greater than $K$. We claim
$$
 \mathbb E\left[{\bf1}_{E_K}
   \sum_{\substack{S\subseteq\mathcal C\\s(H(S))\le K}}2^{|S|}\right]
     =O(n^{-K-1}).
 \tag{5}
$$
This includes $\Pr(E_K)$ via the empty selection. Indeed, charge each retained selection on $E_K$ to all bounded witnesses $W$ from Lemma 2, of which there is at least one. There are finitely many abstract witness shapes. For a fixed marked $(H,S)$ and fixed $W$, specify the overlap of their ground vertices by a partial injection from $V(W)$ to $V(H)$. This costs at most $C(1+v(H))^q$ choices for constants $C,q$. The common atoms are then determined. Denote the union by $U$. Its incidence graph is the union with identical atoms identified, and $s(U)\ge s(W)\ge K+1$ by the preceding monotonicity.

There are at most $n^{v(U)}$ injections of its vertices. Ignore all absence restrictions. Prescribing its distinct atoms costs at most $A^{v(H)+O(1)}n^{-w(U)}$ in probability, since $w(H)\le v(H)+K$, every atom costs at least one unit of weight, and incompatible outcomes have probability zero. In summing over injections and overlaps, divide by $|\operatorname{Aut}(H,S)|$: each realized selection paired with an embedded witness is represented once for each isomorphism of its marked exposure to the fixed shape. Thus the bound after summation is $O(n^{-K-1})$ times the finite series in (4). This proves (5).

On $E_K$ bound the full function by $1$ and the *retained* sum by its absolute majorant in (5). Off $E_K$ inversion is exact. Consequently
$$
 \mathbb E F(H(\mathcal C),\mathcal C)=
 \sum_{s(H)\le K}\Delta(H,S)\,\mathbb E[\#\text{ selections of type }(H,S)]
       +O(n^{-K-1}),
 \tag{6}
$$
summing over marked isomorphism types. No absolute bound on the discarded high-excess inversion terms is needed. This is the reason rare dense tangles do not spoil the expansion.

## 6. Summable Taylor expansion

For $v\le n$, remove $n^{-s(H)}/|\operatorname{Aut}(H,S)|$ from (2). The remaining factor is $Q_H(1/n)$ with
$$
\begin{aligned}
 Q_H(z)={}&\prod_{\ell=0}^{v-1}(1-\ell z)
 \prod_i (1+\epsilon_i z)^{-m_i}
   \exp\left((z^{-1}-m_i)\log\left(1-\frac{bz}{1+\epsilon_i z}\right)\right)\\
 &{}\cdot\prod_j c_j^{m_j}
 \exp\left((N_j(z^{-1},b)-m_j)\log(1-c_j z^{d_j-1})\right).
\end{aligned}
\tag{7}
$$
Here logs are taken near $1$, and the displayed expression is used for small $z$; on an exceptional real endpoint where a log is undefined we simply use the original product (2). Each apparent pole at zero cancels.

Uniformly over $s(H)\le K$ and over any fixed bounded complex polydisc of parameters, there are constants $\delta>0$ and $A\ge1$ such that $Q_H$ is analytic on a neighborhood of $|z|\le\delta/(1+v)$ with modulus at most $A^{1+v}$. To check this, choose $\delta$ small so that the log arguments differ from $1$ by less than $1/2$. The map exponents are $O((|z|^{-1}+m_i)b|z|)=O(1+v)$. Each difference of powers in $P_j(z^{-1})-P_j(z^{-1}-b)$ is bounded by $C b |z|^{1-d_j}$ there, by factoring the difference and using $b|z|\le\delta$. Hence the relation exponents are also $O(1+v)$. The remaining products have the claimed bound because $\sum_i m_i+\sum_j m_j\le v+K$.

For $v\le\sqrt n$ and sufficiently large $n$, $1/n$ lies inside the half-radius disc. Cauchy's estimate bounds the error after order $p=K-s(H)$ by
$$
 2A^{1+v}\left(\frac{1+v}{\delta n}\right)^{p+1}.
$$
Multiply back by $n^{-s(H)}$ and use (4) with the automorphism denominator and the bound on $\Delta$. The sum of errors is $O(n^{-K-1})$. For $v>\sqrt n$, the exact real expression after removing the same prefactor is at most $A^{1+v}$ by (2), even when $v=n$, since all avoidance and normalized falling-factorial factors are at most one. Set the exact contribution to zero if $v>n$. Each Taylor coefficient of bounded order is at most $A^{1+v}((1+v)/\delta)^p$ for its respective order $p$. Their tails and the exact tail are $O(2^{-\sqrt n})$ by using (4) with $2A$ instead of $A$.

Combining (3), (6) and (7) proves (1), with
$$
 a_k=\sum_{s(H)\le k}\frac{\Delta(H,S)}{|\operatorname{Aut}(H,S)|}
                [z^{k-s(H)}]Q_H(z).
 \tag{8}
$$
The summands are entire functions of the densities, and the same estimates give locally uniform absolute convergence on complex polydiscs. The coefficients therefore even extend to entire functions. The probabilistic result and the choice of tree tests are asserted only on the positive orthant.

## 7. Why a vanishing expansion means exponential rarity

Call a marked shape **full** if it is admissible and $S$ consists of all short cycles present in $H$. For every fixed full shape,
$$
 \Pr((H(\mathcal C),\mathcal C)\cong(H,S))
       \sim b_H n^{-s(H)},\qquad b_H>0.
 \tag{9}
$$
Here one must exclude additional short cycles, unlike in (2). We give the details to ensure a positive lower bound even in the presence of map slots.

Fix an injection and condition on the local exposure event of (2). Remaining random coordinates are independent, with unprescribed map slots uniform on the allowed targets outside $I$ (and $\bot$ when applicable). Thus any compatible set of boundedly many new atoms has conditional probability $O(n^{-\sum(d_A-1)})$ using their distinct new atoms only. A short cycle not already present in $H$ whose completed atoms meet $V(H)$ has, in conditional expectation, $O(n^{-1})$ total occurrences. Indeed a new cycle uses a new atom: every incidence of a recorded atom is already known. Upon contracting all of $H$ to one node, its union with the completed cycle is connected and retains a cycle, since the original cycle had a new edge and its surviving edges form a nonempty even subgraph. Hence the number of new incidences exceeds the number of new incidence nodes by at least one. This is exactly the required extra inverse power after summing the finitely many overlap patterns and injecting the new ground vertices.

For cycles whose completed atoms are wholly outside $V(H)$, let $Y_n$ count them. Its conditional factorial moments tend to $\lambda^t$ for each fixed order $t$, with a finite $\lambda\ge0$. To see this directly, a completed short cycle with a distinguished cycle mark has bounded size and nonnegative excess. Its expected count has a finite limit, obtained by falling factorial injections and a product of the probabilities for its atoms, divided by its marked automorphism count. Only excess zero contributes. Sum these limits to obtain $\lambda$. In an ordered tuple of $t$ distinct cycles, a component containing two marked cycles has cycle rank at least two by their distinct binary vectors. The finitely many overlapping patterns therefore contribute $O(n^{-1})$. The disjoint patterns of excess zero give $\lambda^t$ because their slot and orbit prescriptions are independent and the ratio of the joint falling factorial to the product tends to one. The conditional changes of the map denominators by fixed constants do not affect these limits. Bonferroni inequalities for $\Pr(Y_n=0)$ followed by increasing the truncation order yield $e^{-\lambda}>0$.

Thus the conditional probability of no additional short cycle tends to $e^{-\lambda}$. Multiplying (2) by that conditional probability proves (9): when there is no additional cycle there is exactly one full selection. In particular $b_H=e^{-\lambda}Q_H(0)/|\operatorname{Aut}(H,S)|>0$.

If no full shape has $F=1$, the probability in question is exponentially small by (3). Otherwise choose the least excess $s$ of a full shape with $F=1$. Equation (9) and the exponentially small error give a lower bound $\Omega(n^{-s})$. The upper bound is $O(n^{-s})$ by (5) with $K=s-1$ for $s>0$, and trivial for $s=0$. Now (1) through order $s$ gives the asserted positive leading coefficient. Full shapes and successful tests do not depend on the positive densities. This proves the theorem. $\square$

## 8. Scope and examples

* For a single random total map all incidence components of the complete structure are unicyclic, so no positive excess is possible in a cycle exposure. Thus a first-order event of vanishing probability is exponentially rare in this model.
* With two independent maps the sentence asserting at least $s$ common fixed points has probability asymptotic to $n^{-s}/s!$ for each fixed $s\ge1$, by the binomial distribution with success probability $n^{-2}$. Positive integer exponents cannot be omitted.
* In $G(n,c/n)$ the event that a component is a copy of the diamond $K_4-e$ has probability asymptotic to $c^5e^{-4c}/(4n)$. Its expected count is $(n)_4(c/n)^5(1-c/n)^{4(n-4)+1}/4$ and the second factorial moment is $O(n^{-2})$.
* If $\psi$ is any first-order condition not in the exponentially rare alternative, dividing the expansions for $\varphi\land\psi$ and $\psi$ gives a full inverse-power expansion for $\Pr(\varphi\mid\psi)$, even when the conditioning event has vanishing probability.

These statements concern first-order logic. Neither monadic second-order logic nor all possible weighted or partial-map sampling conventions are included.

## References

1. D. Berwanger and E. Grädel (maintainers), [*Problems in Finite Model Theory*](https://logic.rwth-aachen.de/Research/AlMoTh/problems.pdf#page=29), updated 21 August 2003, Luminy 1995, §4.8, p. 23 (PDF p. 29).
2. H. Gaifman, [*On local and non-local properties*](https://doi.org/10.1016/S0049-237X(08)71879-2), Studies in Logic and the Foundations of Mathematics 107 (1982), 105–135.
3. J. F. Lynch, [*Probabilities of first-order sentences about unary functions*](https://doi.org/10.1090/S0002-9947-1985-0768725-2), Transactions of the American Mathematical Society 287 (1985), 543–568.
4. J. F. Lynch, [*Probabilities of sentences about very sparse random graphs*](https://doi.org/10.1002/rsa.3240030105), Random Structures & Algorithms 3 (1992), 33–53.
5. J. F. Lynch, [*An extension of 0-1 laws*](https://doi.org/10.1002/rsa.3240050115), Random Structures & Algorithms 5 (1994), 155–172.
6. J. F. Lynch, [*Infinitary logics and very sparse random graphs*](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/infinitary-logics-and-very-sparse-random-graphs/4C5F4C21A667B03F8BCF5FA6C0D01E16), Journal of Symbolic Logic 62 (1997), 609–623.
7. S. Shelah, [*In the random graph $G(n,p)$, $p=n^{-a}$: if $\psi$ has probability $O(n^{-\epsilon})$ for every $\epsilon>0$ then it has probability $O(e^{-n^\epsilon})$ for some $\epsilon>0$](https://arxiv.org/abs/math/9512228), Annals of Pure and Applied Logic 82 (1996), 97–102.
8. L. A. Larrauri, [*Probabilities of first-order sentences on sparse random relational structures: An application to definability on random CNF formulas*](https://doi.org/10.1093/logcom/exaa061), Journal of Logic and Computation 31 (2021), 444–472.

The logical input here is [2]. The limit theorems [3,4,8] provide the natural background; the point of (1) is the treatment of every order, including events with zero limit. The related rare-event results for irrational exponents strictly between zero and one [5,7] and for graph exponents strictly greater than one [6] concern other density regimes.

## Review status

A separate internal read-through checked the exact question, the radius needed for negative as well as positive local tests, the bounded-excess truncation, and the conditional absence estimate. This is a proposed proof, not a formal verification or a guarantee of priority.
