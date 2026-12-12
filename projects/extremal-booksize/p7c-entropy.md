# An entropy formula for the leading constants in the Erdős–Rothschild triangle problem

Let $\gamma(n,f)$ be the minimum possible maximum edge codegree in an $n$-vertex graph having more than $n^2/4-fn$ edges and every edge in a triangle. We use the bipartite core reduction of the [earlier transition proof](p7b-transitions.md#2-assigning-edges-to-rectangles). See [sources and scope](supporting/patterns/PRIOR.md). All powers below are fixed, though factors $n^{o(1)}$ in the deficit are allowed.

The [diagonal reduction](supporting/patterns/diagonal.md) gives a sharper form of the result. It suffices to optimize over matchings. Every positive limiting constant outside the exceptional powers is a reciprocal integer, and the missing-pair lower bound in Theorem 2 has no exponent loss.

## 1. Statement

For positive integers $p,q$, a pattern $P$ consists of two sets $A\subseteq W\subseteq[p]\times[q]$, called the assigned and allowed positions. Each index must occur in $A$. Put $b=|A|$ and let $d$ be the maximum row or column size of $W$. Write $k=\max(p,q)$. Define $\tau(P)$ as the least $s\in[0,1]$ for which one can find finite-valued joint laws on $X_1,\ldots,X_p,Y_1,\ldots,Y_q$, along a sequence with scale $m\to\infty$, such that
$$
 H(X_i)=(1+o(1))m,\quad H(Y_j)=(1+o(1))m,\quad H(X_i,Y_j)=(2+o(1))m\ ((i,j)\in A),
 \qquad H(X_i,Y_j)\le (1+s+o(1))m\quad ((i,j)\notin W).
$$
Each singleton in this display is subject to the given equality. Entropies use natural logs. The least value exists by diagonalization, since $s=1$ works by independence. Equivalently this is an optimization over the closed cone of almost entropic vectors on $p+q$ variables. There is no ambient graph parameter.

Put
$$
 C(s)=\inf_{P:\ \tau(P)\le s} d^2/b,\qquad C(s)=1\quad(s<0),
$$
for $s\ge 0$ in the first definition, with all finite patterns allowed. This is nonincreasing. Write $C(s-), C(s+)$ for its one-sided limits.

**Theorem 1.** The function $C$ is right continuous. If $f=n^{a+o(1)}$, $0<a<1$, and $s=3-2/a$, then
$$
 C(s+)\le \liminf \frac{8f\gamma(n,f)^2}{n^2}
 \le \limsup \frac{8f\gamma(n,f)^2}{n^2}\le C(s-).
$$
Consequently the normalized booksize has a limit given by this entropy formula outside at most countably many powers. The formula determines a leading equivalent when $C$ is continuous and positive. A zero value at a continuity point gives $o(n/\sqrt f)$.

In fact the lower and upper endpoints in this theorem are attainable by separate choices of $f=n^{a+o(1)}$. Thus a power is exceptional for a universal limit exactly when $C$ has a jump. We do not determine the constants at a specified point inside a critical window.

**Theorem 2.** For fixed $r\ge2$, let $I_r$ be the pattern with $A=W$ the diagonal on $r$ indices. In a bipartite graph on parts of size $N$, require that at least $cN^2$ edges belong to a packing of edge-disjoint induced matchings of size $r$, where $0<c<1$ is fixed. The minimum number of missing crossing pairs is
$$
 N^{1+\tau(I_r)+o(1)}.
$$
The upper bound allows the packing to cover $(1-o(1))N^2$ pairs. It allows uncovered graph edges.

The pattern bound in §6 shows that every jump of size greater than $\delta$ occurs at the threshold of a pattern on $O(\delta^{-3}\log(2/\delta))$ indices on each side.

These two phenomena have the same threshold for the vanishing of the normalized constant. Set $s_*=\lim_{r\to\infty}\tau(I_r)$. Then
$$
 C(s)>0\quad (s<s_*),\qquad C(s)=0\quad(s\ge s_*).
$$
The earlier entropy bound and binary coordinate choices give $1/e\le s_*\le 1/2$. In particular the first power separating a positive lower bound at scale $n/\sqrt f$ from a little-oh bound at that scale is exactly $a_*=2/(3-s_*)$, in the sense of strict inequalities on the power.

## 2. From entropy to a packing

We prove a realization lemma. Given fixed $P$ with $\tau(P)\le t<1$, and any $\eta>0$, for all large real $Q$ there are two sets of $K$ labels each with
$$
 Q\le K\le (1+o(1))Q,
$$
a set of at most $K^{1+t+\eta}$ holes between the two sets, and a family of tuples
$(x_1,\dots,x_p;y_1,\dots,y_q)$ of labels. Within each tuple every crossing pair outside $W$ is a hole. All assigned pairs are nonholes, mutually distinct over all tuples and positions, and cover $(1-o(1))K^2$ pairs. Each tuple has distinct entries on each side.

Choose arbitrarily small $\delta>0$ depending on $\eta,1-t$. Fix one joint law with scale $m$ satisfying the entropy estimates with tolerance $\delta m$. By continuity on finite alphabets we may take rational probabilities, allowing another $\delta m$ of error. Take lengths $l$ divisible by their common denominator, put $R=\exp(lm)$, and choose a uniform joint sequence with exactly those symbol frequencies. A projection to any list of entries is uniform over its projected type class by permutation symmetry. Counting by multinomial coefficients and Stirling's formula shows that its log size is $l$ times the projected entropy with error $O(\log l)$ for this fixed law. In particular with $u=4\delta$, for all large $l$:
* each singleton has at most $R^{1+u}$ values,
* each assigned pair has point probabilities at most $R^{-2+u}$,
* each prescribed hole pair has support at most $R^{1+t+u}$.

Inject each singleton alphabet separately into $[L]$ with $L=\lceil R^{1+u}\rceil$. Form a mixture of $J=\lceil R^{6u}\rceil$ copies of this law with equal weights. In each copy apply independent uniform permutations of $[L]$ to each of the $p+q$ entries, independently across copies. For any one assigned position and label pair, the probability contributed by an individual law before weighting is a random number in $[0,R^{-2+u}]$ of mean $L^{-2}$. The usual multiplicative Chernoff bound for independent bounded variables implies that the average lies within relative error $1/\log R$ of $L^{-2}$ except with probability
$$
 2\exp\left(-\Omega\left(\frac{J R^{2-u}}{L^2\log^2 R}\right)\right).
$$
The exponent in magnitude grows faster than $\log R$. Take a union bound over $bL^2$ choices and fix successful permutations. Declare as holes all prescribed hole supports in all copies, at most $k^2 J R^{1+t+u}$ pairs. There is no need to exclude assigned collisions with these holes yet.

For each large $Q$ take $l$ maximal among the admissible lengths with $L\le Q/(\log Q)^6$. Consecutive values of $L$ have bounded ratios, so $h=\lceil Q/L\rceil=\Theta((\log Q)^6)$ and $K=Lh=(1+o(1))Q$. Give each label $h$ clones, lifting all base holes in full. Their number is at most
$$
 k^2 J R^{1+t+u} h^2\le K^{1+t+\eta}=o(K^2)
$$
for sufficiently small $u$ and after reducing $\eta$ if necessary.

Lift the mixture to the cloned labels as follows. Within each side choose independent uniform clone indices conditioned on being pairwise distinct, with the two sides independent. Now each assigned position takes each specific pair with probability $(1+o(1))/K^2$ uniformly. Given the value of one assigned position, any other assigned position takes any prescribed value with probability at most $1/(h-1)$, because it has at least one new index. The assertion holds even on additionally specifying the whole base tuple.

Use the [Pippenger–Spencer edge-coloring theorem](https://doi.org/10.1016/0097-3165(89)90074-5). The hypergraph has the $K^2$ label pairs as vertices, and an edge consists of the $b$ assigned pairs of a lifted tuple. For $b=1$ all vertices occur and a perfect matching exists. For $b\ge 2$ give each possible edge $e$ its probability $w_e$ in the lifted law. A vertex has total incident weight $(1+o(1))b/K^2$, and the weight on edges containing two distinct vertices is at most $(b-1)/(h-1)$ times the weight incident to the first, by summing over positions. Put $D=(\log Q)^3$. Select edges independently with probabilities $w_e K^2D/b$, which are at most $O_b(D/h)=o(1)$ by the two-vertex bound. The degrees have means $(1+o(1))D$, while the codegrees have means $o(1)$. Chernoff bounds and a union bound over $K^4$ choices show that one can achieve all degrees $(1+o(1))D$ and codegrees $o(D)$, for instance with tolerance $D/(\log Q)^{1/2}$ from their means. Thus this fixed-uniformity hypergraph has a matching covering $(1-o(1))K^2$ vertices. Equivalently, one can take a largest color class in the asymptotically optimal edge coloring. Each chosen edge can use any of its witnessing tuples. Discard chosen tuples having a hole among the assigned pairs. This costs $o(K^2)$ further assigned pairs by disjointness and fixed $b$, proving the lemma.

## 3. Upper bounds

For Theorem 2 take $Q=N$ and retain any $N$ labels on each side, discarding tuples using removed labels. At most $o(N^2)$ diagonal pairs are lost since each removed label accounts for at most $K$ such pairs and discarding a tuple costs $r$ pairs. The graph of nonholes suffices. The construction below in §5 gives $\tau(I_r)\le 1/2$, so the lemma applies.

For Theorem 1 the elementary square partition gives the upper bound $1$ in the normalization. Indeed partition each of two parts of nearly equal size on $n-r$ vertices into $k_0=\lfloor\sqrt{2f}(1-1/\log n)\rfloor$ classes, with $r=k_0^2$, put in all crossing edges and add one independent exceptional vertex adjacent to each respective pair of classes.

Suppose $s>0$ and fix any $P$ with $t=\tau(P)<s$. Fix $0<\epsilon<1/2$. Use the realization lemma with $Q=(1-\epsilon)\sqrt{2bf}$ and $0<\eta<s-t$. Delete additionally every label pair contained in more than $T=\lceil n/(2K)\rceil$ tuple rectangles. Here a rectangle is the product of the sets of row and column entries of a tuple. Since there are $O_k(K^2)$ incidences, the number of additional holes is $O_k(K^2/T)=o(K^2)$. Discard any affected tuple whose assigned positions now contain a hole, losing at most $b$ assigned pairs per new hole. Add one singleton rectangle for each nonhole no longer covered by an assigned position, including those originally uncovered. The total number of rectangles is
$$
 r=(1+o(1))K^2/b=(1+o(1))(1-\epsilon)^2 2f.
$$

On $n-r$ vertices take two balanced parts and partition each equitably into $K$ classes. Join all crossing pairs except label holes. Add $r$ independent exceptional vertices, one joined to all classes in each rectangle. Each crossing edge lies in a triangle, since every nonhole is covered. Every rectangle entry has a surviving assigned partner or is in a singleton rectangle. Thus edges to exceptional vertices also lie in triangles. The number of missing crossing edges is
$$
 O_k\left(n^2 K^{-1+t+\eta}+ n^2/T\right)=o(fn),
$$
since $K=n^{a/2+o(1)}$, $t+\eta<3-2/a$, and $K=o(f)$. Hence the required strict edge inequality holds. Each edge to an exceptional vertex has codegree at most $d\lceil n/(2K)\rceil$, since every row has at most $d$ allowed column positions and similarly for columns. Each crossing edge has codegree at most $T+1$. Thus the normalized quantity has limsup at most $d^2/(b(1-\epsilon)^2)$. Sending $\epsilon$ to zero and taking the infimum over these patterns proves the upper bound.

## 4. Extracting a finite pattern

First we record a simple entropy observation. Suppose there are two label sets of size $O(N)$ and $O(N^{1+t+o(1)})$ holes, $N\to\infty$. Suppose tuples witnessing a fixed pattern $P$ have disjoint assigned pairs across tuples, and there are $\Omega(N^2)$ tuples. Outside $W$ every pair in each tuple must be a hole. Pick a tuple uniformly. Every assigned pair is uniform over $\Omega(N^2)$ choices. Thus it has entropy $2\log N+O(1)$ and each of its entries has entropy $\log N+O(1)$. Each pair outside $W$ has entropy at most $(1+t+o(1))\log N$. For $t\ge 0$ this gives $\tau(P)\le t$. If $t<0$, every position must be allowed, since the entropy of each pair dominates the entropy of either endpoint.

Applying the observation to the induced matchings proves the lower bound in Theorem 2. More explicitly, on a subsequence minimizing the limiting exponent of the hole count, take $1+t$ to be that exponent. Each matching has a missing off-diagonal pair, and at least $cN$ rows meet the packing and hence meet a hole, so $t\ge0$.

For Theorem 1 we prove the stronger lower bound $C(s)$ in place of $C(s+)$. Suppose along a sequence that the normalized quantity has limit less than $c<C(s)$ for some fixed $c>0$. Use $B=\sqrt c\,n/\sqrt{8f}$ as an upper bound on the booksize. Section 2 of the earlier transition proof gives two parts of total size at most $n$, at most $O(nf)$ holes, and at most $(2+o(1))f$ rectangles. Within each rectangle the graph of present pairs has maximum degree at most $B$. The rectangles carry disjoint assigned sets of present pairs with total size $(1+o(1))n^2/4$. The reduction only requires $B=o(n)$ and $1\ll f\ll n$.

Choose $E$ strictly between $1/C(s)$ and $1/c$. Fix a sufficiently small $\epsilon>0$ with $c E(1+\epsilon)^2<1$. Choose a large fixed integer $L$, and sample each vertex of both parts independently with probability $L/B$. Within each sampled rectangle delete all vertices having more than $D=\lfloor (1+\epsilon)L\rfloor$ present neighbors in it, separately for each rectangle. For any one assigned edge, conditional on both ends being sampled the degree of either endpoint is bounded in distribution by one plus a binomial of mean at most $L$. Thus the expected number $Z$ of surviving assigned pairs is at least
$$
 (1-o(1))(1-o_L(1))\frac{n^2 L^2}{4 B^2}
 = (1-o(1))(1-o_L(1))\frac{2 f L^2}{c},
$$
where $o_L(1)\to0$ for fixed $\epsilon$ by the Chernoff bound.

Within each rectangle group the surviving assigned pairs arbitrarily into chunks of $b=\lceil E D^2\rceil$ pairs, dropping an incomplete last chunk. At most $(2+o(1))fb$ assigned pairs are dropped. Thus for $L$ large and fixed, the expected number of complete chunks is $\Omega(f)$. This can be attained up to a constant factor with both sampled sides of size $O(n/B)$ and at most $O(nf/B^2)$ sampled holes. To see this, the total sample size $U$ is binomial with mean at most $nL/B$ and fourth moment $O_L((n/B)^4)$ by its factorial moments. The number of chunks is at most $U^2$, so its second moment is $O_L(f^2)$. Markov's inequality and the expected sampled hole count $O_L(nf/B^2)$ make the exceptional probability arbitrarily small by choosing the implicit constants large. Cauchy–Schwarz then bounds the lost expectation by an arbitrarily small multiple of $f$.

Fix such a sample. Each chunk uses at most $b$ distinct vertices on either side. Index them in any order. Take the chunk's assigned pairs as $A$ and all present pairs between these vertices as $W$, so $d\le D$. Pigeonholing over finitely many patterns gives one with $\Omega(f)$ chunks along a subsequence. Put $N=n/B=\Theta(\sqrt f)$. The sampled hole bound is
$$
 O(nf/B^2)=O(N^{1+s+o(1)})
$$
in the sense of an upper estimate. The observation gives $\tau(P)\le s$ when $s\ge0$, contradicting
$$
 d^2/b\le 1/E<C(s).
$$
When $s<0$ the observation gives $W=[p]\times[q]$, forcing $b\le d^2$ and the same contradiction. This proves the claimed lower bound.

To see sharpness of the endpoints, take continuity points of $C$ tending to $s$ from either side (for $s<0$ nothing is needed). At each corresponding fixed power we have convergence by the bounds just proved. A diagonal sequence, using each successive power for all $n$ in a sufficiently late interval, attains the corresponding one-sided limit with $f=n^{a+o(1)}$. In particular the stronger lower bound forces $C(s)=C(s+)$.

## 5. The common threshold

The values $\tau(I_r)$ are nondecreasing by restriction. To see $\tau(I_r)\le1/2$, take two strings of independent uniform symbols from an alphabet tending to infinity, indexed by all binary words of length $r$. For pair $i$ swap the symbols between the strings at coordinates whose $i$th bit is one, giving $X_i,Y_i$. The two strings within each pair are independent. In an off-diagonal pair half the symbols overlap, giving joint entropy $3/2$ times one string entropy. Theorem 2 and the earlier fixed-sample entropy inequality give $s_*\ge 1/e$. Indeed, if $s_*<1/e$, apply the **fixed sample** version of the [earlier proof](supporting/transitions/ENTROPY.md), equation (11), with sample parameter $k$ so large that $1/(2+\lambda_2)>s_*$. It gives $M=\Omega_k(N^{1+1/(2+\lambda_2)})$ for the fixed matching size $r=4k$, a contradiction.

For $s\ge s_*$ use $P=I_r$ and send $r\to\infty$ to get $C(s)=0$. Conversely if $C(s)=0$, choose patterns with $b/d^2$ arbitrarily large. Greedily choose assigned pairs while excluding every other assigned pair having either cross position allowed with a chosen pair. Each step excludes at most $2d^2$ pairs including the chosen pair, since every row and column has at most $d$ allowed positions. Restricting to the chosen indices gives $I_r$ for arbitrarily large $r$ with $\tau(I_r)\le s$. Thus $s\ge s_*$ as required.

## 6. Every jump has a finite witness

For $0<\delta<1/2$ let $C_m$ use only patterns on at most $m$ indices on each side, retaining the convention for negative arguments. There is an absolute constant $C_0$ such that
$$
 0\le C_m(s)-C(s)\le\delta\quad\text{for all }s,
 \qquad m=\lceil C_0\delta^{-3}\log(2/\delta)\rceil .
$$
Consequently every jump larger than $\delta$ occurs at $\tau(P)$ of one of these finitely many patterns. This is a bound on the number of variables. It does not provide an algorithm for testing membership in the almost entropic cone.

Fix $s\ge0$ and choose a pattern of score $d^2/b<C(s)+\delta/8$ with $\tau(P)\le s$. Let $x=C(s)+\delta/2$, and assume $C(s)+\delta<1$, since otherwise a one-position pattern suffices. Put $L=\lceil C_1\delta^{-2}\log(2/\delta)\rceil$ for a large absolute constant $C_1$.

We may ensure that $d\le 2L$ and the score is at most $x$. Indeed, if $d>L$, sample the indices on both sides independently at rate $L/d$, deleting vertices of sampled allowed degree greater than $D=\lfloor (1+\delta/32)L\rfloor$. As in §4 each assigned pair survives with probability at least $(L/d)^2(1-\delta/16)$ by taking $C_1$ large. Some outcome has at least $b(L/d)^2(1-\delta/16)$ assigned pairs. Discard indices isolated in the assigned set. The new pattern is a restriction, so the same entropy constraints hold. Its score is at most
$$
 \frac{(1+\delta/32)^2}{1-\delta/16}(C(s)+\delta/8)\le x.
$$
Write $d,b$ again for the parameters after this step. Retain any $\lceil d^2/x\rceil$ assignments, keeping their endpoints and all allowed pairs on those endpoints. In the following estimates $d$ remains an upper bound and $b=\lceil d^2/x\rceil$.

Set $\beta=\delta/(8x)$ and call a row light if it has at most $\beta d/4$ assignments. If at least $\beta b$ assignments are in light rows, form a conflict graph on these assignments, joining distinct ones if either cross position is allowed. Each assignment has at most $d$ allowed rows at its column, each light such row carrying at most $\beta d/4$ assignments. Counting directed conflicts, including self-conflicts, therefore gives at most $\beta d^2/4$ per assignment. Thus the undirected average degree plus one is at most $\beta d^2/2$. By Turán's theorem there is an independent set of at least $2b/d^2\ge 1/x$ assignments. Restrict to $\lceil 1/x\rceil$ of these. They give a diagonal pattern of score at most $x$ with at most $1+2/\delta$ indices per side. The same applies to light columns.

Otherwise remove all light rows and columns, and discard any now isolated assigned indices. At least $(1-2\beta)b$ assignments remain, so the score is at most $x/(1-2\beta)\le C(s)+\delta$. Each side has at most $4b/(\beta d)=O(d/\delta)$ indices, as required. All restrictions preserve feasibility since no new positions are required to be holes. Finally $C_m$ is a nonincreasing step function with possible jumps only at its finitely many thresholds. If $C(s-)-C(s)>\delta$, then $C_m(s-)\ge C(s-)>C(s)+\delta\ge C_m(s)$, proving the last assertion.

## 7. Linear laws

The [subspace argument](supporting/patterns/LINEAR.md) evaluates $\tau_{\rm lin}(I_r)$ for every $r$ and gives $s_{*,\rm lin}=1/2$. This restriction is substantial. The unrestricted $s_*$ remains between $1/e$ and $1/2$. See the [five-pair test](supporting/patterns/KINSER.md) and [literature comparison](supporting/patterns/NOVELTY.md).
