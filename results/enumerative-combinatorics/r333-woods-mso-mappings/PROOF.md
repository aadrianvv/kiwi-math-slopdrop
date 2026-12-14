# The complete polynomial-rate spectrum for MSO on random mappings

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

In §6 of the [10 March 1998 Algorithms Seminar](https://algo.inria.fr/seminars/sem97-98/woods1.html), Alan Woods asked whether an MSO property of a unary function has a simple asymptotic probability whenever this probability exceeds $\epsilon n^{-\gamma}$ infinitely often, for some $\epsilon,\gamma>0$. We give the formula and classify all possible rates. The answer includes both labelled and unlabelled structures.

Let $p_n$ be the probability of a fixed monadic second-order sentence in a uniform random mapping on $n$ elements. MSO has vertex and vertex-set quantifiers. The map can equivalently be given by its directed graph. We allow any fixed number $d\ge1$ of vertex colors (each vertex has one color); $d=1$ is the original case. We also allow a partial instead of total map. In the labelled model each colored structure on $[n]$ has equal probability, and in the unlabelled model each color-preserving isomorphism class has equal probability.

**Theorem.** In each of these models one of the following holds, with $c>0$ in the first three cases:

1. $p_n\to c$;
2. $p_n\sim c\,n^{-\gamma}(\log n)^b$ for a rational $0<\gamma\le 1/2$ and an integer $b\ge0$;
3. $p_n\sim c/n$;
4. $p_n=O(\theta^n)$ for some $0<\theta<1$.

All the stated rates occur, including every pair $(\gamma,b)$ in case 2. The case and, in case 2, the pair $(\gamma,b)$ can be determined effectively from the sentence. Moreover $p_n$ has an expansion to arbitrary inverse-polynomial accuracy in rational powers of $1/n$ times polynomials in $\log n$, on a fixed rational lattice of powers depending on the sentence.

In particular, there are no leading polynomial decay exponents strictly between $1/2$ and $1$, or greater than $1$. A pure-power version, as asked in [Lynch's Luminy 1995 list, §4.8.1(2)](https://logic.rwth-aachen.de/Research/AlMoTh/problems.pdf#page=29), fails: exactly two connected components in a total mapping give order $n^{-1/2}\log n$. The point here is the classification, not the mere obstruction.

The convergence law itself is known. The ingredients below are threshold composition of MSO types, the tree coloring method, and an observation about cyclic languages. For the latter, the frequency in a long random product, in the Cesàro sense, is **rational and independent of all positive letter probabilities**. Thus even though tree-state probabilities enter the generating functions, they do not enter the exponents.

## 1. Finite states and counting conventions

Fix the quantifier rank of the sentence after replacing function notation by the graph relation. A finite mapping is a disjoint union of components. A total component is a directed cycle of nonempty rooted trees: the off-cycle edges point from children to parents. A partial mapping can also have a component which is a rooted tree whose root has no outgoing edge.

Use the following finite descriptions.

* A rooted tree, with root distinguished and its outgoing edge absent, has a state $i$ determined by the color of its root and the numbers of children of each state, each number capped at a fixed threshold.
* For a cycle, read the states of the attached rooted trees in successor order. There is a morphism $h$ from the free monoid of these states onto a finite monoid $M$. A finite partition into cycle types $j$ is recognized by predicates $f_j:M\to\{0,1\}$ with
  $$
  f_j(xy)=f_j(yx).
  $$
  On nonempty words each such type determines the MSO type of the component. Sink-tree components in the partial model have separate types given by their tree states.
* The truth of the sentence is determined by the vector of component counts, each capped at a fixed positive threshold $K$.

Here are details justifying these facts, including effectiveness. Use MSO types up to the fixed rank; these are finite in number even with any fixed finite list of extra predicates and constants, by recursion on rank using atomic diagrams and sets of extension types. They are computable on given finite structures. For disjoint unions, sufficiently many pieces of the same type are interchangeable. Indeed play the MSO game, keeping pieces with chosen elements paired, and counting unpaired pieces by their remaining-rank types in the vocabulary expanded by the sets already chosen. For zero moves use cap 1. For a next move, take the cap larger than the previous cap times the maximum number of possible refined types, plus one. An element move pairs one piece and leaves matching counts to the previous cap. A set move splits each class into refined types. Equal small counts can be copied exactly; for large counts, copy the small subclasses exactly and give each large subclass at least the previous cap, with all surplus assigned to one such subclass. Every demanded refinement is available in every corresponding piece by the one-move extension property. Paired pieces use the ordinary local strategy. Merging classes preserves capped equality. This proves the assertion by induction, with finite computable bounds. The game criterion follows itself from the same type recursion.

For tree composition mark the child roots by a unary predicate before taking their disjoint union; adjoining a common new root of a given color and joining all marked vertices to it preserves equivalence by the game. One may take tree states with a root constant, which also determine the corresponding unary-marked types. For a path of trees retain its first and last roots as constants. The type of a concatenation is determined by the types of its factors, since only the edge between named endpoints is added and the games compose. These path types form a finite semigroup; adjoin a fresh identity for the empty word. Closing the path by one edge, including the loop for a one-letter word, determines its component type. Cyclic rotation is an isomorphism, proving the displayed identity for realized products and hence on the entire monoid. The value at the fresh identity is immaterial. Reachable tree states and path products can be enumerated to closure using representatives, the finite thresholds and type comparisons. All types below are realized; empty types are discarded.

Use exponential generating functions in the labelled case, ordinary ones in the unlabelled case. Since probabilities are ratios of coefficients the factorials cancel. Let $T_i(z)$ count trees of state $i$, and put $T=\sum_i T_i$. Set $\delta=0$ in the labelled case and $\delta=1$ in the unlabelled case. For any class with series $U(z)$ of nonempty objects, the series for an unordered collection counted with a variable $u$ per object is
$$
 \mathcal E(U;z,u)=
 \exp\left(uU(z)+\delta\sum_{a\ge2}\frac{u^a U(z^a)}a\right).
 \tag{1}
$$
This is the labelled set formula; for unlabelled objects expand the geometric factor for the multiplicity of each isomorphism class and take logarithms.

## 2. Square-root states, with no periodic exceptions

The total tree equation is
$$
 T=dz\exp(T+A(z)),\qquad A(z)=\delta\sum_{a\ge2}T(z^a)/a.
 \tag{2}
$$
Its radius $\rho$ is positive: rooted plane trees with colors give an exponential bound on unlabelled counts and also on normalized labelled counts, since each unlabelled tree contributes at most one to a normalized count. For real $z>0$ inside the disk, $T e^{-T}\ge dz$, so $\rho\le1/(ed)<1$. The sum $A$ is analytic on $|z|<\sqrt\rho$ by normal convergence, using $T(w)=O(w)$ at zero. Differentiating (2) shows $T<1$ on $0<z<\rho$. The limit at $\rho$ is 1, since a smaller limit would give analytic continuation through the positive radius by the implicit function theorem, contrary to Pringsheim's theorem. Near $\rho$, writing
$$
 s=(1-z/\rho)^{1/2},
$$
we have a convergent expansion
$$
 T=1-\lambda s+O(s^2),\qquad \lambda>0.
 \tag{3}
$$
Indeed $t e^{-t}$ has a nondegenerate quadratic maximum at $t=1$ while $dz\exp(A(z))$ has positive derivative at $\rho$. Factoring the double zero and taking an analytic square root gives (3) on the slit neighborhood.

Write the tree-state system as $\mathbf T=\Phi(z,\mathbf T)$, using (1) for the children of each state. In $\Phi(z,\mathbf y)$ replace the first-power $T_i(z)$ by independent variables $y_i$, leaving the higher substitutions untouched. Exact counts below the threshold and the tail above it are obtained by extracting coefficients of $u$ or subtracting their finite sum from the specialization at $u=1$. The resulting functions are analytic for $|z|<\sqrt\rho$ and entire in $\mathbf y$, with nonnegative power-series coefficients (the tails simply sum allowed collections). They satisfy
$$
 \sum_i\Phi_i(z,\mathbf y)=dz\exp\left(\sum_i y_i+A(z)\right).
$$

All entries of $\mathbf t=\mathbf T(\rho)$ are positive. The Jacobian $J=\Phi_{\mathbf y}(\rho,\mathbf t)$ is column stochastic. It has a row strictly positive in every column: choose one root color and saturate the counts of children of every state, obtaining one output state $r$; extra children of any state leave this output unchanged. In fact $T_r$ has positive coefficients in every sufficiently large degree: use a fixed saturating forest and one extra path of arbitrary positive size.

On the space of vectors of sum zero, $J$ is a strict $\ell^1$ contraction. Subtract the same positive minimum entry of row $r$ from that row in every column; the resulting nonnegative matrix has norm less than one and the same action on that space. Impose $\sum y_i=t$ and project $\mathbf y-\Phi(z,\mathbf y)=0$ onto the sum-zero space along any fixed vector of sum one. The projected derivative on that space is invertible. Hence the projected solution is analytic in $(z,t)$ near $(\rho,1)$, and substituting $t=T(z)$ gives the original solution by uniqueness and continuity. In particular every $T_i$ is analytic in $s$ near zero and
$$
 \mathbf T=\mathbf t-\lambda \mathbf v\,s+O(s^2),\qquad
 J\mathbf v=\mathbf v,\quad \sum_i v_i=1,\quad \mathbf v\ge0.
 \tag{4}
$$
The identities follow by substitution and the inequality by monotonicity on the real interval. Call the states with $v_i>0$ critical. They are precisely the states reachable from $r$ in the graph of transitions $j\to i$ when $J_{ij}>0$: $v_r>0$, positivity propagates, and any mass outside the reachable set would lose a positive fraction to $r$ at every step. This graph is computable by checking which child states can occur in a rule with the given output.

If $v_i=0$, the corresponding row of $J$ has zero entries in all critical columns. Nonnegative coefficients at positive arguments show that the noncritical equations do not depend on the independent variables for critical states. Their submatrix of $J$ has column sums strictly below one, since $r$ is critical. The implicit function theorem therefore makes each noncritical $T_i$ analytic in $z$ at $\rho$, not just in $s$.

At any other $z$ on $|z|=\rho$, all series converge absolutely, and
$$
 \sum_i |T_i(z)|<1
$$
by the consecutive positive coefficients of $T_r$. The Jacobian norm is at most $d\rho\exp(\sum_i|T_i(z)|+A(\rho))<1$. This gives continuation through every such point. All series hence have a common indented disk of analyticity: a disk slightly larger than $|z|<\rho$ with a small outward wedge at $\rho$ removed, using the branch in (3). Noncritical states even have radius greater than $\rho$.

## 3. A cyclic frequency lemma

Let $M$ be any finite monoid generated by the letter images $h(i)$, and $f:M\to\{0,1\}$ satisfy $f(xy)=f(yx)$. For independent letters of any strictly positive distribution $p$, the Cesàro frequency of acceptance by $f$ converges to a rational number $\alpha$ independent of $p$.

To prove this, consider the right random walk with transitions $x\mapsto xh(i)$. A closed communicating class $R$ is a minimal nonempty right ideal: from each $x\in R$ the reachable set is $xM=R$. It contains an idempotent $e$, by taking a sufficiently large power with exponent divisible by the eventual period of any element of $R$. Hence $R=eM$. The monoid $G=eMe$ with identity $e$ is a group. Indeed each $g\in G$ belongs to $R$ and has $gm=e$ for some $m\in M$, whence $g(eme)=e$; in a finite monoid a right inverse is an inverse.

The stationary law on $R$ is invariant under left multiplication by $G$, since these permutations commute with the transitions. For $r\in R$,
$$
 f(gr)=f(egr)=f(gre).
$$
As $re\in G$, the average over $g\in G$ is $\alpha_R=|G|^{-1}\sum_{h\in G} f(h)$, independently of $r$. In fact **every** left-$G$-invariant law on $R$ has this mean. If $r$ and $t$ are independent stationary samples on two closed classes $R,S$, then $rt$ has such an invariant law on $R$, and $tr$ has the corresponding property on $S$. Thus $\alpha_R=\alpha_S$ by cyclicity. The Cesàro limit of a finite Markov chain is a mixture of stationary laws on closed classes, proving the claim with their common mean $\alpha$. This also computes $\alpha$ by finite arithmetic.

We need the following analytic version. For $\mathbf y$ with $\sum_i |y_i|<1$, put
$$
 D_f(\mathbf y)=
 \sum_{m\ge1}\frac1m\sum_{i_1,\ldots,i_m}
       f(h(i_1\cdots i_m))\, y_{i_1}\cdots y_{i_m}.
$$
Near any positive vector of sum one,
$$
 D_f(\mathbf y)=-\alpha\log(1-\textstyle\sum_i y_i)+B_f(\mathbf y),
 \tag{5}
$$
where $B_f$ is analytic. To see it, write $t=\sum_i y_i$, $p_i=y_i/t$ and let $P(p)$ be the row transition matrix of the walk. With $e_1$ the row vector of the monoid identity and $f$ a column,
$$
 \frac{\partial}{\partial t}D_f(t p)= e_1 P(p)(I-tP(p))^{-1}f
$$
at fixed $p$. At real positive $p$ the eigenvalue $1$ is semisimple (powers are bounded), with multiplicity the number of closed classes. This number is locally constant, as support is fixed. Near a given positive $p$ the spectral projection onto a small circle around $1$ varies analytically in the normalized parameters by the resolvent integral. On that projection $P$ acts as the identity and the projected scalar mean $e_1\Pi(p)f$ is $\alpha$; these identities hold also for nearby complex $p$ of sum one by analytic continuation from an open real set. The complementary resolvent is analytic near $t=1$. The derivative therefore has just the term $\alpha/(1-t)$ plus an analytic function. Integrate from a fixed real $t_0<1$ sufficiently close to 1, where the original series is normally convergent for $p$ near the chosen point. This proves (5).

When $\alpha=0$, $f$ vanishes on all closed classes by positivity of their stationary laws. Only paths staying transient can contribute, and their probabilities decay exponentially at every positive distribution. Equivalently the transient submatrix has spectral radius less than one. Thus in this case the series for $D_f$ itself converges normally in a neighborhood of each positive vector of sum one, and its partial derivative there in a real positive coordinate is strictly positive exactly when some accepted word uses that letter.

## 4. Components

Let $C_j(z)$ count connected components of type $j$. For a cycle type the labelled series is $D_{f_j}(\mathbf T(z))$: marking a starting position on a cycle of length $m$ gives $m$ choices. In the unlabelled case add a correction for nonidentity rotations. Indeed Burnside's formula applied to allowed words of rooted-tree isomorphism classes gives the same identity-rotation term. A word fixed by a rotation of order $a\ge2$ repeats a block $a$ times, so the remaining terms are bounded in absolute value by
$$
 \sum_{a\ge2}\frac{\varphi(a)}a
       \sum_{\ell\ge1}\frac{T(|z|^a)^\ell}{\ell}
$$
where $\varphi$ is Euler's totient. This converges normally on $|z|<\sqrt\rho$, since $T(|z|^a)<1$ there and $T(|z|^a)=O(|z|^a)$ on compact subdisks as $a\to\infty$. The correction is analytic in $z$ at $\rho$.

For a sink-tree type simply take $C_j=T_i$ for its state. Set $\alpha_j$ to the rational number in (5) for a cycle type and to zero for a sink-tree type. Since the cycle types partition the nonempty words,
$$
 \sum_j\alpha_j=1.
$$
By (3) and (5), using $(1-T)/s$ analytic and nonzero at $s=0$, we have
$$
 C_j(z)=\alpha_j\log(1/s)+B_j(s)
 \tag{6}
$$
with $B_j$ analytic at zero. These functions continue to a common indented disk by Section 2, because $\sum_i |T_i(z)|<1$ on the rest of the boundary. Call $j$ heavy if $\alpha_j>0$, light otherwise.

For a light type there is a precise dichotomy. If a realizing component uses any critical tree state then $B'_j(0)<0$. Otherwise $C_j$ is analytic in $z$ through the whole convergence circle, hence has radius greater than $\rho$. For cycles, this follows from the last assertion of Section 3, (4), and the fact that the rotation correction has zero $s$-derivative at zero. For sink trees it follows directly from Section 2. Whether a critical letter occurs in any accepted word is a finite automaton reachability test.

## 5. Assembly and transfer

For a fixed vector of capped counts the generating function is a product over component types. In the notation of (1) write
$$
 E_j(z,u)=\exp\big(u C_j(z)+A_j(z,u)\big),\qquad
 A_j(z,u)=\delta\sum_{a\ge2}\frac{u^a C_j(z^a)}a .
$$
Each $A_j$ is analytic near $(\rho,1)$ and for $z$ near the closed convergence disk and $u$ near the closed unit disk, by the same normal-convergence argument. The factors in the product are
$$
 [u^h]E_j(z,u)\quad (0\le h<K),
 \qquad
 E_j(z,1)-\sum_{h<K}[u^h]E_j(z,u)\quad (\text{count at least }K).
 \tag{7}
$$
The exact-count factor is a polynomial in $C_j$ with coefficients analytic in $z$ at $\rho$ and leading term $C_j^h/h!$. The denominator series for all mappings is
$$
 F_{\rm all}(z)=\prod_j E_j(z,1)= s^{-1} H(s),\qquad H(0)>0,
 \tag{8}
$$
where $H$ is analytic at zero by (6). In particular
$$
 [z^n]F_{\rm all}(z)\sim
 \frac{H(0)}{\sqrt{\pi}}\rho^{-n}n^{-1/2}.
 \tag{9}
$$

For precision about coefficient transfer, write $w=z/\rho$. Each product in (7) is a finite sum of terms
$$
 s^{-a}(\log(1/s))^b H_{a,b}(s)
 \tag{10}
$$
with $0\le a\le1$ rational, $b\ge0$ integral and analytic $H_{a,b}$, since $\exp(C_j)=s^{-\alpha_j}\exp(B_j(s))$. To transfer, expand $H_{a,b}$ into its Taylor series to any needed order. Each resulting term is a constant times
$$
 2^{-b}\left.\partial_\xi^b(1-w)^{-\xi}\right|_{\xi=(a-\ell)/2},
$$
where $\ell$ is the Taylor index. For large $n$ its coefficient follows by differentiating
$$
 [w^n]\,(1-w)^{-\xi}=\frac{\Gamma(n+\xi)}{\Gamma(n+1)}\,\frac1{\Gamma(\xi)}.
$$
Use the analytic reciprocal gamma, including at nonpositive integers. The gamma ratio has the usual Stirling expansion beginning with $n^{\xi-1}$, locally uniform in $\xi$, hence differentiable to each fixed order by Cauchy's formula. Taylor remainders can be taken $O(|1-w|^D)$ for arbitrarily large positive $D$ by taking extra terms to absorb logarithms. The standard indented-contour bound gives $O(n^{-D-1})$ for their coefficients: take the inner arc $|1-w|=1/n$, two outward rays $w=1+r e^{\pm i\psi}$ for a fixed admissible $0<\psi<\pi/2$, and close on a larger circle. The arc contributes $O(n^{-D-1})$, and on the rays integrate $O(r^D e^{-c n r})$; the distant part is exponentially small. This applies to the remainder after subtracting the finite singular terms from the original function, which is analytic on the indented disk. It proves (9) and the all-orders assertion after division by (8)'s coefficients: powers lie on a common rational lattice, and each required precision takes only finitely many terms.

For the leading term we now avoid any issue of cancellation. Fix a capped vector and put
$$
 A_*=\sum_{\substack{j\ {\rm heavy}\\\text{count at least }K}}\alpha_j,
 \qquad
 B_*=\sum_{\substack{j\ {\rm heavy}\\\text{exact count }h_j}} h_j .
$$
Every light factor in (7) has a positive finite value at $\rho$ because the type is realized and any multiplicity is allowed. Each heavy tail has leading singular term $s^{-\alpha_j}$ times a positive constant, and each heavy exact factor has leading logarithm $(\alpha_j\log(1/s))^{h_j}/h_j!$. Thus the leading product is
$$
 c_0\,s^{-A_*}(\log(1/s))^{B_*},\qquad c_0>0.
$$
All other terms have smaller logarithmic degree at that power or are less singular by a positive power, apart from the Taylor corrections already covered by (10).

* If $A_*>0$, the numerator coefficient is asymptotic to
  $$
  \frac{c_0\,2^{-B_*}}{\Gamma(A_*/2)}
  \rho^{-n} n^{A_*/2-1}(\log n)^{B_*}.
  $$
  Division by (9) gives $\gamma=(1-A_*)/2$ and $b=B_*$. When $A_*=1$ all heavy types are unrestricted above the cap, so $B_*=0$ and the limit is positive.
* If $A_*=0$ and $B_*\ge1$, the simple zero of $1/\Gamma(\xi)$ at zero has derivative 1. The numerator coefficient is asymptotic to
  $$
  c_0\,2^{-B_*} B_*\,\rho^{-n} n^{-1}(\log n)^{B_*-1}.
  $$
  This gives $\gamma=1/2$ and $b=B_*-1$.
* If $A_*=B_*=0$, all heavy counts are exactly zero. The product is analytic in $s$. For each positive exact light count or light tail, the dependence in (7) on $C_j$ has strictly positive derivative at $\rho$: differentiating an exact count gives the preceding count, and differentiating the tail gives the tail starting at $K-1$. All $A_j$ terms are analytic in $z$. Consequently if any type used with positive count has $B'_j(0)<0$, the product has expansion $c_1-c_2s+O(s^2)$ with $c_2>0$. Its coefficient is asymptotic to $c_2\rho^{-n}n^{-3/2}/(2\sqrt\pi)$ by the same transfer. This gives case 3. Otherwise every factor is analytic in a larger disk and we get case 4.

Finally the sentence selects a finite disjoint collection of capped vectors. Their coefficients are nonnegative, so the largest leading terms add, or all are exponentially small. The tests used in selecting the leading case and exponents involve only the finite rules, monoids and count vectors, as asserted.

## 6. Sharpness

The sure sentence gives case 1. For a rational $0<\gamma<1/2$, choose a modulus $m$ and a set of residues of size $m(1-2\gamma)$. Separate cycles according to whether their lengths have a chosen residue. The chosen part has frequency $1-2\gamma$, by Cesàro averaging over the length, irrespective of tree states. Require exactly $b$ cycles in the complementary part, with no restriction on the chosen part. This gives case 2 with the prescribed $\gamma,b$ by the same calculation, using these two cycle types and unrestricted sink trees. For $\gamma=1/2$ require exactly $b+1$ cycles of any lengths. These are MSO properties: directed reachability is expressible by closure under successor, hence cyclicity and same-cycle membership are available, and residues of a cycle length can be tested by choosing a start and marking consecutive residue classes up to the returning edge. Fixed numbers of cycles are tested by representatives.

To obtain case 3 require one component with a loop as its only cycle and no sink. The series is $T$; (3) and (9) give the rate $1/n$ up to a positive constant. The identity map gives case 4, since its series is $\exp(dz)$ or $(1-z)^{-d}$, respectively. This proves sharpness. $\square$

## Context and references

* A. R. Woods, [*Colouring Rules for Finite Trees and Probabilities of Monadic Second Order Sentences*](https://algo.inria.fr/seminars/sem97-98/woods1.html), Algorithms Seminar, 10 March 1998, summary by C. Chabaud, §6, last question and following paragraph. For the earlier, stricter pure-power question see [*Problems in Finite Model Theory*, Luminy 1995, §4.8.1(2)](https://logic.rwth-aachen.de/Research/AlMoTh/problems.pdf#page=29).
* A. R. Woods, *Coloring rules for finite trees, and probabilities of monadic second order sentences*, Random Structures & Algorithms **10** (1997), 453–485; [*Counting finite models*](https://doi.org/10.2307/2275580), Journal of Symbolic Logic **62** (1997), 925–949. The tree-state decomposition and ordinary convergence laws belong to this prior work. See also the historical account in [J. P. Bell and S. N. Burris, *Compton's method for proving logical limit laws*, §3.2](https://janos.cs.technion.ac.il/RESEARCH/AMS-Book-files/pdfs/03_BellB.pdf).
* T. Łuczak and L. Thoma, *Convergence of probabilities for the second order monadic properties of a random mapping*, Random Structures & Algorithms **11** (1997), 277–295. The result here concerns leading asymptotic equivalents even when the limiting probability is zero.
* P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), Chapters I–II and VI, for general enumeration and singularity-analysis methods.
