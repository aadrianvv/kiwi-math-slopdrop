# Canonical arithmetic on random graphs from unary equicardinality

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

In [§1.5 of their 2015 preprint](https://arxiv.org/pdf/1510.06574#page=14), Haber and Shelah asked about the behavior of their graph languages at $p=n^{-\alpha}$ for irrational $0<\alpha<1$, specifically mentioning partial work on the Hamiltonicity quantifier. We address that quantifier, in the **unrelativized** sense of their [Definition 6](https://arxiv.org/pdf/1510.06574#page=9). In fact a weaker language supplies arithmetic on the whole vertex set.

Let $\mathrm{FO}(I)$ be first-order logic with equality and adjacency, closed also under the unary Härtig quantifier
$$
 I z\,(\phi(z),\psi(z))\quad\Longleftrightarrow\quad
 |\{z:\phi(z)\}|=|\{z:\psi(z)\}|.
$$
Free parameters in the arguments and nesting are allowed. There are no built-in constants, order, number sort, tuple counts or set variables.

**Theorem.** For every fixed $0<\epsilon<1$ there are parameter-free $\mathrm{FO}(I)$ formulas for a binary relation $<$ and two ternary relations $+$ and $\times$ such that, uniformly for
$$
 n^{-1+\epsilon}\le p\le 1-n^{-1+\epsilon},
 \tag{1}
$$
with probability $1-o(1)$ on $G(n,p)$ the three relations make the **entire vertex set** isomorphic to
$$
 (\{0,\ldots,n-1\};<,+,\times),
$$
with ordinary addition and multiplication restricted to this interval, not modular arithmetic. In particular the order is canonical. The same holds in $L(Q_{\rm Ham})$, where the Hamiltonicity test must use all vertices. In each language a single sentence (for the given $\epsilon$) has probabilities with liminf zero and limsup one **in every residue class modulo every fixed positive integer**, for any sequence of probabilities satisfying (1).

This is first-order arithmetic on $n$ elements. It does not assert arbitrary second-order quantification on $n$ elements. For fixed $p$, Haber and Shelah [Theorem 12 and Remark 13(2)–(3)](https://arxiv.org/pdf/1510.06574#page=13) prove arithmetic transfer via Hamiltonicity on a scale $\Omega(\log\log\log n)$, state that some linear scale is attainable, and already point out the failure of a modular limit law. Their [Definition 3](https://arxiv.org/pdf/1510.06574#page=6) concerns transfer of first-order arithmetic **sentences**. We do not claim priority for fixed-density linear scaling or the fixed-density modular-law conclusion via Hamiltonicity. Here we give parameter-free formulas for the actual order and operations on all $n$ vertices using just unary equicardinality and cover the polynomially sparse regime of their §1.5.

For fixed $p$, Haber, Hershko, Mirabi and Shelah [CSL 2025, Definition 7 and Theorem 14](https://doi.org/10.4230/LIPIcs.CSL.2025.12) obtain a different arithmetization, transferring second-order sentences with unary and binary relation variables on a scale $\lfloor\sqrt{\ln n}\rfloor$. Shelah's [sparse-graph failure of the zero-one law](https://arxiv.org/abs/1706.01226) treats least fixed-point and finite-variable infinitary logics. Neither of those logic operators is used here.

## 1. Degree cells

We first treat $p\le 1/2$. Write $d=np\ge n^\epsilon$. All probability bounds below are uniform in this range. A cell of a finite vertex set $T$ means a class of equal degree **within** $T$. The cell through $v\in T$ is definable with parameter $v$ by one equicardinality test. Numerical degree indices in probability calculations are not parameters of formulas.

We record elementary estimates. Let $G[T]$ have the random-graph distribution on $t$ vertices, $n/3\le t\le n$. For integers $j$ within $3\sqrt d$ of $(t-1)p$, let $Z_j$ be the number of vertices of internal degree $j$. There are absolute constants $c,C>0$ such that
$$
 \Pr\{c n/\sqrt d\le Z_j\le C n/\sqrt d\}=1-o(1)
 \tag{2}
$$
uniformly for individual such $j$. Indeed Stirling's formula gives $\Pr(\operatorname{Bin}(t-1,p)=j)\asymp d^{-1/2}$ in this window. For two distinct vertices, condition on their common edge. The covariance of their degree-$j$ indicators is
$$
 p(1-p)(q_{j-1}-q_j)^2,\qquad
 q_h=\Pr(\operatorname{Bin}(t-2,p)=h).
$$
Here $q_j=O(d^{-1/2})$ and $q_{j-1}/q_j=1+O(d^{-1/2})$ by the consecutive-probability ratio. Hence the variance of $Z_j$ is $O(n/\sqrt d+n^2p/d^2)=o(n^2/d)$. This proves (2). In an interval of $\Theta(\sqrt d)$ such indices all but $o(\sqrt d)$ are good with high probability by expectation and Markov's inequality. We do not require a union bound asserting (2) at every index.

We will also use that for independent $X,Y\sim\operatorname{Bin}(s,p)$,
$$
 \Pr(X=Y)\le\max_j\Pr(X=j)=O((sp)^{-1/2})
 \tag{3}
$$
when $sp\to\infty$, again by Stirling's formula and $p\le1/2$.

## 2. Ordering one neighborhood with auxiliary parameters

Fix a vertex $a$ for the probability calculation. Put $W=N(a)$, $T=V\setminus(W\cup\{a\})$, $w=|W|$ and $t=|T|$. With high probability $w=(1+o(1))d$ and $t\ge n/3$. Condition on such a choice of $W$. Edges within $T$ and from $W$ to $T$ are independent families of fresh Bernoulli variables.

**Small witnesses.** Partition $W$ by equal numbers of neighbors in $T$. With high probability, for every integer $1\le m\le d^{1/3}$ some class of this partition has exactly $m$ elements.

To prove this, the $w$ readings are independent $\operatorname{Bin}(t,p)$ variables. Write $\lambda_j=w\Pr(\operatorname{Bin}(t,p)=j)$. Starting at an upper mode and moving right to $\lceil tp+5\sqrt{d\log d}\rceil$, these means decrease from $\Theta(\sqrt d)$ to $o(1)$ by Stirling and a binomial upper-tail bound. In that interval
$$
 1-O(\sqrt{\log d/d})\le
 \frac{\lambda_{j+1}}{\lambda_j}=\frac{(t-j)p}{(j+1)(1-p)}\le1.
$$
Thus the interval $[m,m+\sqrt m]$ contains at least $c_1\sqrt{d/(m\log d)}$ of the means, counting indices: take logarithms, on which the interval has length at least $1/(2\sqrt m)$, and allow for the two endpoint steps. For independent Poisson occupation counts of means $\lambda_j$, each of these indices has probability at least $c_2/\sqrt m$ of count exactly $m$. This follows from Stirling's formula at $m$ and the fact that the mean differs from $m$ by at most $\sqrt m$. The chance all miss is at most
$$
 \exp\big(-c_3\sqrt d/(m\sqrt{\log d})\big).
$$
Conditioning on the total being $w$ gives the required multinomial distribution and costs at most $O(\sqrt w)$, since the total is Poisson of mean $w$. Summing the resulting bounds for $m\le d^{1/3}$ gives $o(1)$.

**Separating signatures.** Choose twelve distinct central indices for $T$, for example the twelve consecutive indices beginning at $\lfloor(t-1)p\rfloor$. By (2), with high probability their cells $S_1,\ldots,S_{12}$ all have sizes between $c n/\sqrt d$ and $C n/\sqrt d$. Condition now on the internal graph on $T$ with these cells. For $x\in W$ put
$$
 F_i(x)=N(x)\cap S_i,\qquad i=1,\ldots,12.
$$
All the counts $|F_i(x)|$ are independent across $i,x$, each with mean $\Theta(\sqrt d)$. By (3), the probability two fixed signatures agree in all coordinates is $O(d^{-3})$. A union bound over $O(d^2)$ pairs proves separation. Binomial concentration and another union bound give
$$
 \max_{x,y\in W,\ i\le12}\big||F_i(x)|-|F_i(y)|\big|\le d^{1/3}
$$
with high probability: deviations above $d^{1/3}/2$ from the common mean in one coordinate have probability at most $2\exp(-c_4 d^{1/6})$. These estimates and the small-witness assertion hold jointly by a union bound, **not** by asserting independence between the two uses of edges from $W$ to $T$.

To describe this order by a formula, take $a$ and twelve representatives $s_i\in T$ as auxiliary parameters; let $S_i$ be their internal-degree cells. Compare two counts at coordinate $i$ by testing whether
$$
 \exists u\in W:\quad |F_i(x)\cup C(u)|=|F_i(y)|,
 \qquad C(u)=\{v\in W:|N(v)\cap T|=|N(u)\cap T|\}.
 \tag{4}
$$
This is a strict less-than test: $C(u)$ is nonempty and disjoint from $F_i(x)$, and every positive difference needed above is available. Equality is tested by $I$ directly. Lexicographic comparison by the twelve coordinates is a fixed formula. Thus with high probability there exist choices of auxiliary parameters giving a strict linear order of $W$. The formula never needs to know which numerical degree indices were used. A purported order can also be checked for being a strict linear order by first-order conditions on the given formula.

## 3. Eliminating the parameters and ordering all vertices

Here is a syntactic operation on two arbitrary unary formulas defining sets $A,B$ (possibly with free parameters). Define $\operatorname{Less}(A,B)$ by the following fixed expression.

* Existentially choose two anchors and their two ordered lists of twelve representatives as in Section 2, requiring each resulting relation to be a strict linear order of its neighborhood.
* Let $H$ be the union of those neighborhoods. Order it by the first neighborhood followed by the part of the second outside the first, using their respective orders. Existentially choose $v\in H\setminus A$ and test
$$
 \left| A\ \cup\ \{u\in H\setminus A:u\le_H v\}\right|=|B|
 \tag{5}
$$
by $I$.

These are quantifiers over finitely many vertices only. In particular $H$ and its order are formulas in those bound parameters. On **every graph**, any witnesses establish $|A|<|B|$, since the set added is disjoint from $A$ and contains $v$. Conversely, if valid orders exist with $|H|\ge|B|$ and $|A|<|B|$, then $H\setminus A$ has at least $|B|-|A|$ elements, and a suitable endpoint exists.

For the probability calculation only, take two fixed distinct anchors. With high probability each admits the order of Section 2, and
$$
 |H|=(2-p+o(1))d,\qquad \Delta(G)\le(1+o(1))d .
$$
Indeed membership of the other $n-2$ vertices in the union is independent with probability $2p-p^2$, and the degree bound follows by binomial concentration and $d\ge n^\epsilon$. Thus (5) compares sizes correctly **simultaneously for all** $A,B$ of sizes at most $\Delta(G)$, even if they depend arbitrarily on the graph. The witnesses need not be unique. Their only role is to certify a numerical comparison, and the outcome is independent of which successful orders exist.

For each vertex $z$ let $D(z)$ be its global degree cell. Define $x<y$ by first comparing degrees via $\operatorname{Less}(N(x),N(y))$. In case of equal degrees compare the vectors
$$
 \big(|N(x)\cap D|:\ D\text{ a global degree cell, in increasing degree order}\big)
 \tag{6}
$$
lexicographically. Explicitly, require some $z$ with
$\operatorname{Less}(N(x)\cap D(z),N(y)\cap D(z))$ and equality of the corresponding counts for every $u$ with
$\operatorname{Less}(N(u),N(z))$. The vector notation in (6) therefore costs no variable-length tuple. This order formula has **no parameters**.

We verify that it has no ties between distinct vertices with high probability. Fix an integer $m_0>8/\epsilon$. With high probability, **for every pair** $x,y$, the induced graph on $R=V\setminus\{x,y\}$ has at least $m_0$ internal-degree cells each of size at least $c n/(3\sqrt d)$. To see this simultaneously, use (2) in the full graph at $m_0$ fixed central indices separated by four, possible for large $n$. Deleting two vertices distributes the remaining members of each such cell among at most three consecutive indices, and these intervals for different cells are disjoint. Since $n/\sqrt d\to\infty$, one may decrease $c$ in the conclusion to cover the deletion of the two vertices.

Now for a **fixed** pair condition only on $G[R]$, not on the full-graph event just used. If it has the stated cells, choose $m_0$ of them by any rule depending only on $G[R]$. In each internal-degree cell of index $j$, the counts of neighbors of $x$ and of $y$ are independent binomials, and the pairs of counts are independent across the cells. If $x,y$ have equal degree and tied vectors in (6), these two counts must agree in **every** internal cell. Indeed a vertex adjacent to just one of $x,y$ contributes to the difference only at global degree $j+1$, while a vertex adjacent to both or neither contributes zero. The edge $xy$, if present, cancels because the two degrees are equal. Hence (3) bounds the probability of such a tie together with the stated internal-cell condition by $(C_1 d^{-1/4})^{m_0}$. Its sum over pairs is $o(1)$. The simultaneous cell condition already holds with high probability, so this proves the assertion. This argument avoids treating counts into the **global** degree cells as independent.

## 4. Multiplication on the full universe

Work now on the high-probability event where $<$ is a linear order. Identify a vertex with the size of its strict initial segment, so numbers are $0,\ldots,n-1$. Write $P_x=\{u:u<x\}$. Addition $x+y=z$ means $x\le z$ and $|P_z\setminus P_x|=|P_y|$. Equality of a unary count to $x$ means equality to $|P_x|$. These are $\mathrm{FO}(I)$ tests. In particular a class has at least $y$ elements if it contains an initial segment of its own induced order of size $y$: for $y=0$ this is automatic, otherwise guess an inclusive endpoint and test its rank within the class by $I$.

First define a partial multiplication test $B(x,y,z)$. Consider the global degree cells of size at least $y$, represented by their least members in $<$. Take the first $x$ such representatives in $<$, requiring them to exist. In each selected cell take the first $y$ vertices in $<$. Test that the **union** of these selections has size $z$. This uses unary counts alone: a representative is selected when the count of earlier eligible representatives equals some $j<x$, and a cell member is selected when the count of earlier members in its cell equals some $j<y$. Require that the total count of selected representatives equals $x$, and that of selected vertices equals $z$. Consequently $B$ is always sound on an ordered graph, and it is complete whenever the product fits and there are at least $x$ cells of size at least $y$.

By (2) applied in the full graph to a central interval of $\Theta(\sqrt d)$ indices, with high probability there are integers $s,h$ with
$$
 2\le s\le h<n,\qquad
 s\asymp\sqrt d,\qquad h\asymp n/\sqrt d,\qquad
 \#\{\text{cells of size at least }h\}\ge s.
 \tag{7}
$$
For example take $h=\lfloor c n/\sqrt d\rfloor$ with $c$ decreased if necessary, and $s=\lfloor c'\sqrt d\rfloor$ with a sufficiently small fixed $c'>0$. Thus $sh\ge c_5 n$ for an absolute $c_5>0$, and $B$ handles every product with first factor at most $s$ and second factor at most $h$. Neither bound is built into the formulas.

Here are explicit fixed-size compositions extending this test. All products and sums mentioned must fit in $[0,n-1]$. Choose an absolute integer $J>1/c_5$. Let $B_J(x,y,z)$ allow splitting $x$ as a sum of $J$ nonnegative terms, applying $B$ to each term times $y$, and adding the answers to $z$. All the intermediate numbers are existentially quantified. This is sound, and complete for $x\le Js,\ y\le h$.

Define $C(x,y,z)$ by existentially guessing $h',q,r,u,v,w,l$ with
$$
 B_J(q,h',u),\qquad u+r=y,\qquad B_J(q,x,v),
 \qquad B_J(v,h',w),\qquad B_J(x,r,l),\qquad w+l=z .
 \tag{8}
$$
Any successful witnesses give $z=xy$. If $x\le s$ and $xy<n$, take $h'=h$, $q=\lfloor y/h\rfloor$ and $r=y-qh$. Both $q$ and $qx$ are at most $n/h<Js$, and $x\le s\le h$, $r<h$. Thus every test in (8) succeeds with the true intermediate numbers. This realizes a small first factor times an **arbitrary** second factor.

Finally choose an integer $L>2/\epsilon$, so $s^L\ge n$ for large $n$. To test $xy=z$, guess a base $b\ge2$ and $L$ digits $a_i<b$, in most significant order. Starting at $X_0=Z_0=0$, require for $1\le i\le L$
$$
 X_i=b X_{i-1}+a_i,\qquad
 Z_i=b Z_{i-1}+a_i y,
 \tag{9}
$$
using $C$ for all multiplications with first factors $b$ or $a_i$ and the addition formula for sums. Require $X_L=x,\ Z_L=z$. This is a fixed formula, not a recursion in the logic. Soundness follows inductively from $Z_i=X_i y$. For completeness choose $b=s$ and the actual base-$s$ digits of $x$ padded with leading zeros. Every prefix is at most $x$ and every corresponding product is at most $xy$, so nothing overflows. Equations (7)–(9) give full multiplication with no guessed constants left free.

To cover the other half of (1), the order formula can first be tried in $G$; if it is not a strict linear order, use its version with adjacency replaced by nonadjacency between distinct vertices. For multiplication use the disjunction of the two versions of the degree-cell test $B$, always using the **chosen** order for ranks, and then the same compositions. Both versions are sound for every linear order, and with high probability one graph supplies (7) and a successful order, since either $G$ or its complement is in the proved range. Addition only uses the chosen order. This proves the theorem for $\mathrm{FO}(I)$.

## 5. The full-universe Hamiltonicity quantifier

Given unary formulas defining $A,B$, put $U=A\setminus B$, $W=B\setminus A$, $R=V\setminus(U\cup W)$. We must test $|U|=|W|$. Handle both empty and both singleton affirmatively by ordinary first-order operations and reject unequal cases in which either size is less than two. For $|U|,|W|\ge2$, choose $u\in U,w\in W$. Use the following symmetric irreflexive edge formula on the **whole universe**:

* all edges between $U$ and $W$;
* a clique on $R$;
* all edges from $R$ to $u,w$, and no others.

If $R$ is empty, the complete bipartite graph has a Hamilton cycle exactly when the two sides are equal. Otherwise any Hamilton cycle visits $R$ in a single run between $u$ and $w$: deleting $u,w$ from the cycle leaves at most two paths, and both $R$ and $(U\cup W)\setminus\{u,w\}$ are nonempty with no edges between them. Contracting the detour to the edge $uw$ therefore gives a Hamilton cycle in the bipartite graph. Conversely for equal sides a Hamilton cycle there can be chosen to use $uw$, which can then be replaced by a detour through all of $R$. This translates $I$ exactly, including nested uses, into the full-universe quantifier of Haber and Shelah. It needs no induced-subset quantification.

## 6. Consequences

**Failure along every arithmetic progression.** In the interpreted arithmetic let $j$ be the greatest element for which $j\times j$ is defined. Ask that $j$ be even, using $u+u=j$ for some $u$. This one sentence is true up to error $o(1)$ exactly when $\lfloor\sqrt{n-1}\rfloor$ is even. For each fixed modulus $m\ge1$ and residue $r$, the intervals
$$
 j^2+1\le n\le(j+1)^2
$$
contain an integer congruent to $r$ modulo $m$ for every sufficiently large $j$. Taking even and odd $j$ gives the two asserted subsequences. Thus even a sentence-dependent finite modulus guaranteeing convergence on each residue class is impossible. In particular this applies to every fixed irrational $0<\alpha<1$ and $p=n^{-\alpha}$, with any fixed $0<\epsilon<1-\alpha$.

**Ordered computations.** Every fixed first-order formula using built-in order, addition, multiplication and unary majority can now be evaluated on the resulting canonically ordered graph by an $\mathrm{FO}(I)$ formula with probability $1-o(1)$. Indeed compare any unary count and its complement by matching each to a strict prefix, treating a count equal to the full universe separately. This translates unary majority. Consequently every isomorphism-invariant graph property in DLOGTIME-uniform $\mathrm{TC}^0$ has an $\mathrm{FO}(I)$ sentence agreeing with it with probability $1-o(1)$ in (1), by the standard ordered-structure characterization of uniform $\mathrm{TC}^0$ by first-order logic with arithmetic and unary majority. The invariance ensures that the answer does not depend on the input labeling replaced by the canonical order. This is an almost-sure simulation, not a worst-case translation on unordered graphs.

## References and scope

* S. Haber and S. Shelah, [*Random graphs and Lindström quantifiers for natural graph properties*](https://arxiv.org/abs/1510.06574) (2015), [Definition 6](https://arxiv.org/pdf/1510.06574#page=9) and [§1.5](https://arxiv.org/pdf/1510.06574#page=14). Their [later manuscript, p. 10](https://shelah.logic.at/files/216096/986.pdf#page=10) also discusses partial work. We address their Hamiltonicity case, not every quantifier discussed there.
* S. Shelah, [*Failure of 0-1 law for sparse random graph in strong logics*](https://arxiv.org/abs/1706.01226), in *Beyond First Order Model Theory* (2017), 77–101.
* S. Haber, T. Hershko, M. Mirabi and S. Shelah, [*First-Order Logic with Equicardinality in Random Graphs*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol326-csl2025/html/LIPIcs.CSL.2025.12/LIPIcs.CSL.2025.12.html), CSL 2025, Article 12. See also their Proposition 12 for the relativized Hamiltonicity argument.
* D. A. M. Barrington, N. Immerman and H. Straubing, [*On uniformity within NC¹*](https://doi.org/10.1016/0022-0000(90)90022-D), JCSS **41** (1990), 274–306. See also L. Hella, J. Kontinen and K. Luosto, [*Regular Representations of Uniform TC⁰*, p. 2](https://researchportal.helsinki.fi/files/702124337/3750044.pdf#page=2) for the unary-majority characterization.
