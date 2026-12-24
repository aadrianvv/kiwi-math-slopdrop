# Intersections containing a typical uniform hypergraph

**Research draft.** For a fixed uniform hypergraph $H$, an $H$-intersecting family is one in which every pair shares a copy of $H$. See [Ge, Definition 1.2 and Conjecture 1.3](https://math.mit.edu/documents/spur/2022Ge.pdf#page=1) and [Mani and Zhang, §1](https://math.mit.edu/research/highschool/primes/materials/2024/Mani-Zhang.pdf) for the problem and conjectures on complete targets. Here we extend the [clique argument](../../results/posets-and-topology/r075-clique-intersecting-hypergraphs/PROOF.md) to a class of targets that includes almost every large labelled $k$-uniform hypergraph for each fixed $k\ge3$. The [question of Fang and Huang about vertex-transitivity](https://arxiv.org/pdf/2611.27793v1#page=21) concerns ordinary graphs and remains separate.

## A criterion for a fixed target

Let $H$ be a $k$-uniform hypergraph on $[t]$ with $m\ge t$ edges, where $3\le k<t$. A copy is the edge set obtained by mapping the vertices injectively into the ambient vertex set. Extra edges are allowed. Assume

1. every pair of vertices of $H$ lies in an edge,
2. for any two **distinct edge sets** $C,C'$ that are copies of $H$ on $[2t]$,
   $$
   |C\setminus C'|\ge 40t\log_2 m.
   $$

The second condition then holds on every vertex set, since two copies use at most $2t$ vertices.

**Theorem.** For all sufficiently large $t$, every such $H$ and every $n\ge t$, put $E=\binom{[n]}k$. If $\mathcal A,\mathcal B\subseteq 2^E$ and $A\cap B$ contains a copy of $H$ for all $A\in\mathcal A$, $B\in\mathcal B$, then
$$
|\mathcal A|\,|\mathcal B|\le 2^{2(|E|-m)}.
$$
Equality holds exactly when both families consist of all supersets of the same copy. Taking the two families equal gives maximum density $2^{-m}$ for one family.

**Proof.** Call a set of edges *admissible* if it is contained in a copy of $H$. We use the [spectral certificate of the clique proof, §1](../../results/posets-and-topology/r075-clique-intersecting-hypergraphs/PROOF.md), with admissibility replacing the condition $v(S)\le t$ everywhere in the prescribed values and strict bound. Here $v(S)$ counts incident vertices. The Fourier transform of $g$ must vanish on all edge sets disjoint from some copy.

For $N=m^8$, apply the projection construction of §2 with the blocks equal to all distinct copies on $[N]$. The set $B_0$ is now the union of their subcubes, precisely the admissible sets. There are $M_0\le N^t$ blocks, and taking $d=40t\log_2 m$ gives
$$
M_0^3 2^{-d}\le m^{-16t}.
$$
The estimate for $Pu$ there uses only the count of blocks, their common size and the bound $m-d$ on pairwise intersections. The zero sums are imposed on each block as before. Thus we get a permutation-invariant $g_N$ taking $2^m-1$ at the empty set and $-1$ at all nonempty admissible sets, with $|g_N|\le m^{-10}$ elsewhere and the required Fourier vanishing.

Apply the quotient interpolation of §§3–4 to $f_N(S)=(-1)^{|S|}g_N(S)$, giving $f$ and $g(S)=(-1)^{|S|}f(S)$. The pullback still has the required Fourier support. Indeed, if the preimage of a copy-free set under the coloring contained a copy of $H$ with all its edges surviving, condition 1 would force every two vertices of the copy to have distinct colors. This would give a copy in the image.

For **every** $S$ with $v(S)\le t$, the polynomial interpolation recovers $f_N(S)$ exactly after embedding the incident vertices in $[N]$. This follows from the discrete partition term, since $v(S)-1<m$ for nonempty $S$. Whether such an $S$ extends to a copy is independent of the ambient size once it is at least $t$, as unused vertices can fill out the embedding. Thus even a set on at most $t$ incident vertices has $|g(S)|\le m^{-10}$ if it is inadmissible. For $v(S)>t$, the empty quotient estimate, collision bound and large quotient bound of §4 apply unchanged. They use $k\le t\le m$, the bound $|f_N|\le1$ on nonempty sets and $|f_N|\le m^{-10}$ above $t$ incident vertices.

The spectral calculation now proves the inequality. In equality, the only nonzero Fourier coefficients of either indicator have **admissible** indices. Restricting the first indicator to the coordinates of an inclusion-minimal member $M$ gives the monomial indexed by $M$. Consequently $M$ is contained in an admissible index. It must also contain a copy by cross-intersection, so $M$ itself is a copy. Both densities equal $2^{-m}$, forcing the second family and then the first to be all its supersets. The converse follows by counting.

## Almost all targets

**Corollary.** Select each $k$-set of $[t]$ independently with probability $1/2$ to form $H$. Uniformly for $3\le k\le t-3$, with probability $1-o(1)$ as $t\to\infty$ the theorem holds for this $H$ simultaneously for every $n\ge t$. Moreover $H$ has no nonidentity automorphism with the same high probability.

**Proof.** Set $b=\binom{t-2}{k-1}$ and $M=\binom tk$. Uniformly over this range,
$$
\frac{b}{t\log_2 M}\longrightarrow\infty.
$$
At $k=3,t-3$ the numerator is quadratic and $M\le t^3$. Between these endpoints the numerator is at least $\binom{t-2}3$ and $\log_2 M\le t$.

Each pair has $\binom{t-2}{k-2}\ge t-2$ potential edges, so a union bound gives pair coverage with probability $1-o(1)$. Each vertex has at least $b$ potential edges. By the binomial lower tail bound and a union bound the minimum degree is at least $b/4$ with probability $1-o(1)$. In particular $m\ge t$ for large $t$. Copies on different vertex sets then differ by at least $b/4$ deletions, by taking a vertex present only in the first copy.

For the same vertex set, fix a nonidentity permutation $\sigma$ of $[t]$ and a vertex $x$ it moves. Every $k$-set containing $x$ and omitting $\sigma x$ moves, so at least $b$ sets move. On each permutation cycle of length $\ell\ge2$ of the $k$-sets, select $\lfloor\ell/2\rfloor$ disjoint consecutive pairs $(A,\sigma A)$. This gives at least $b/3$ pairs altogether. The events $A\in H$, $\sigma A\notin H$ for these pairs are independent with probability $1/4$. Except with probability $\exp(-\Omega(b))$, at least $b/24$ such events occur. They witness at least $b/24$ deletions from $\sigma H$ to $H$. A union bound over at most $t!$ permutations suffices since $b/(t\log t)\to\infty$. This also rules out all nonidentity automorphisms. Finally $b/24\ge40t\log_2 m$ for sufficiently large $t$, as claimed.

## Agreement on a block

The following is the compression argument of [Berger and Zhao, Lemma 2.8 and Corollary 2.9](https://arxiv.org/pdf/2103.12671#page=7) in the set-system setting. For the one-family antecedent see [Chung, Graham, Frankl and Shearer](https://doi.org/10.1016/0097-3165(86)90019-1) and [Ellis, Filmus and Friedgut, Lemmas 2.6–2.7](https://arxiv.org/abs/1010.4909).

**Corollary.** Let $\mathcal C$ be a nonempty collection of $m$-element blocks in a finite set $E$ for which the cross-intersection bound and equality classification of the theorem hold. Suppose also that $|C\setminus C'|\ge2$ for distinct blocks. If each $A\in\mathcal A$, $B\in\mathcal B$ agrees on some block $C$, meaning $A\cap C=B\cap C$, then
$$
|\mathcal A|\,|\mathcal B|\le 2^{2(|E|-m)}.
$$
Equality holds exactly when, for a single $C\in\mathcal C$ and $P\subseteq C$,
$$
\mathcal A=\mathcal B=\{X\subseteq E:X\cap C=P\}.
$$
This applies to the theorem above, to the [large cliques](../../results/posets-and-topology/r075-clique-intersecting-hypergraphs/PROOF.md) since distinct copies require at least $\binom{t-1}{k-1}$ deletions, and to the [separated blocks](../../partials/r111-separated-translates/PROOF.md) under their stated hypotheses.

**Proof.** Compress both families upwards in the same coordinate, replacing a zero by a one whenever the resulting string is absent from that family. Sizes are preserved. If two resulting strings lost an agreement in that coordinate, one moved from zero to one and the other stayed zero. The latter had a one mate in its original family. Comparing that mate to the original zero of the moved string gives a pair that already disagreed there and was unchanged elsewhere. Thus cross-agreement persists.

Repeat until both families are increasing, which terminates since each effective step increases the sum of all member sizes. For any resulting pair, add every common zero to the first member. The new agreement set is the original intersection, proving cross-intersection. The assumed bound follows, and in equality the compressed families are all supersets of the same block.

Reverse one step at a time. Suppose both outputs prescribe the same bits on $C$ and leave every other bit free. If the compressed coordinate lies outside $C$, every fiber has size zero or two and nothing changed. Inside $C$, each input family has exactly one choice for that bit for each string $x$ outside $C$, with all other bits on $C$ fixed. Denote the two choices by $a(x)$ and $b(x)$. If $x,y$ agree in at most one position then $a(x)=b(y)$, since no other block can be witnessed with just one agreement outside $C$. Taking $y$ to be the complement of $x$ gives $a(x)=b(y)$ and also $a(x')=b(y)$ for every neighbor $x'$ of $x$. Connectivity of the cube forces both functions to be the same constant. This proves the classification by induction, including when there are no free bits. Prescribing a common pattern clearly attains the bound.
