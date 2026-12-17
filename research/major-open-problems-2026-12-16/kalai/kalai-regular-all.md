# Kalai's inequality for every sufficiently high regular degree

Let \(G\) be a connected simple \(d\)-regular graph of **arbitrary order** \(n\), with \(d\ge10^7\). Its symmetric edge polytope and the polar Lipschitz potential polytope each satisfy Kalai's \(3^{n-1}\) bound strictly for the number of nonempty faces including the whole polytope. When \(n>2(d+1)\) we obtain **more than \(3^n\)** faces. There is no girth, codegree or minor assumption. The numerical cutoff is deliberately loose.

The essential point is to recover additional marked words even in neighborhoods with nearly coincident neighbor sets. A non-twin needs just **one** private neighbor to be eligible for a bonus choice. Many such choices are simultaneously realized without any independence assumption on those witnesses.

## 1. Centers

We use \(N(u)\) for open neighborhoods, \(N[u]\) for closed ones, and \(B(u,r)\) for closed graph balls. Write \(p=(2/3)^d\), \(L=\lceil100\log d\rceil\), \(m=\lfloor d/1000\rfloor\). For \(d\ge10^7\),
\[
 L\le d/5000,\qquad m-3\ge L .
\]
When \(n\le2(d+1)\), the elementary ternary argument gives at least \(3^n[1-(2/3)np]\) faces: put the three symbols at heights \(0,\pm1/2\), and require every nonzero to have an opposite neighbor. This yields the strict Kalai bound, but not the stronger \(3^n\) statement. In particular it would be wrong to assert \(3^n\) for all complete bipartite graphs.

Assume \(n>2(d+1)\). Call \(u,v\) twins if their neighborhoods agree off the pair. This is an equivalence relation (equivalently the transposition is a graph automorphism), the classes are cliques or independent sets, and adjacency between classes is complete or empty. Every class has size at most \(d+1\). Call a class large when its size exceeds \(d/2\). No class has two distinct large neighbors, so the subgraph induced by large classes in the connected quotient graph has components of size at most two. The quotient has more than two vertices; hence every vertex is within distance two of a vertex in a nonlarge class. Using \(|B(x,r)|\le1+d^r\) for \(r\ge1\) (breadth-first counting), greedily pack centers \(v\) in nonlarge classes at pairwise distance at least eleven. Their set \(S\) satisfies
\[
 |S|\ge\frac{n}{(1+d^2)(1+d^{10})}\ge\frac{n}{4d^{12}} .
\]
Use disjoint blocks \(B(v,4)\), \(v\in S\), and put all remaining vertices in singleton blocks. At each center fix two distinct neighbors \(y_v,z_v\).

## 2. Ordinary and marked words

All ordinary ternary words on any block are permitted, with symbols \(+,0,-\). At a center block we give extra **marked** words, in which \(v\) is special positive, \(y_v,z_v\) are marked zeros, every other neighbor of \(v\) is ordinary positive, plain zero or marked zero, and all other vertices of the block have ordinary symbols. In a marked word require every ordinary nonzero at distance at most three from \(v\) to have at least one ordinary neighbor of opposite sign. These local tests use only the block.

We will specify a subset of the marked words such that, writing \(M=|B(v,4)|\),

1. it has cardinality at least \(\rho\,3^M\), where
\[
 \rho=\tfrac1{324}(2/3)^{d-m};
\]
2. in the uniform law on this subset, any event concerning only symbols at distance at least three from \(v\) has probability at most twelve times its probability under ordinary independent uniform ternary symbols on those vertices.

First define
\[
 B=\{u\in B(v,2)\setminus\{v\}:|N(u)\setminus N[v]|<L\},\qquad b=|B|.
\]
Each \(u\in B\) has at least \(d-L\) common neighbors with \(v\): outside \(N(v)\) at most \(L-1\) of its neighbors are outside \(N[v]\) and at most one is \(v\). Counting length-two walks gives
\[
 b\le\frac{d^2}{d-L}\le d+2L.
\]
Use these base choices (with the specified center and two markers fixed):

* on \(N(v)\setminus B\), ordinary \(+\), plain zero, or marked zero;
* on \(N(v)\cap B\), plain zero or marked zero;
* on \(B\setminus N[v]\), ordinary \(-\) or zero;
* elsewhere, ordinary ternary choices.

There are at least \(3^M (2/3)^b/27\) base choices: each of the two forced markers costs a factor no worse than \(1/3\), as does fixing the center. For \(b\le d-m\), simply sample independently and uniformly from these choices. Otherwise add the following bonus.

If \(b>d-m\), at least \(b-d/2-2\) vertices in \(B\setminus\{y_v,z_v\}\) are not twins of \(v\). For each such \(u\), select a witness \(w(u)\in N(u)\setminus N[v]\). This exists because the equal degrees would otherwise make the two vertices twins. It lies within distance three from \(v\). There is a subset \(U\) of the eligible vertices with
\[
 |U|\ge \tfrac14(b-d/2-2)>d/9,\qquad w(u)\notin U\quad(u\in U).
\]
Indeed split the vertices randomly into two parts, retaining eligible first-part vertices with second-part witness. Only linearity of expectation is needed.

Sample the base choices outside \(U\) first. A vertex of \(U\) is enabled if its witness is ordinary negative. Each has probability at least \(1/3\) of being enabled, so the event that at least \(e=\lceil d/54\rceil\) are enabled has probability at least \(1/6\): the expected count is at least \(|U|/3\), whereas off the event it is less than \(d/54\le |U|/6\). In a fixed order, give the first \(e\) enabled vertices the additional choice of ordinary \(+\), allowing all enabled ones if fewer than \(e\) are enabled. Sample the vertices of \(U\) independently, uniformly on their respective resulting alphabets. Require at least \(e\) enabled vertices, and at least \(d/400\) ordinary positives among the \(e\) given the additional choice. Conditional on the first requirement and the choices outside \(U\), this count is binomial with mean \(e/3\ge d/162\); the probability of failing the second is at most \(648/d\) by Chebyshev. Thus both requirements hold with probability at least \((1-648/d)/6\).

## 3. Local tests and counting the marked subset

In the small-\(b\) case let \(U=\varnothing\) and omit the two bonus requirements. The following estimates apply before discarding any failed sample.

An ordinary positive in \(B\) has its negative witness. For a vertex \(u\ne v\) outside \(B\) at distance at most three, at least \(L\) neighbors lie outside \(N[v]\). Each of these independently has probability at least \(1/3\) of being ordinary negative, in the following precise sense. Those outside \(U\) have that property in the initial independent sampling; after that sampling, those in \(U\) independently have conditional probability at least \(1/3\), whether or not they received a bonus. Hence the probability that none are negative is at most \((2/3)^L\). No conditioning on the symbol of \(u\) is needed.

For the negative test, any vertex with at least \(m\) neighbors outside \(B\) has at least \(m-3\) neighbors outside \(B\cup\{v,y_v,z_v\}\), whose independent base choices each give ordinary positive with probability \(1/3\). Failure costs at most \((2/3)^L\). If fewer than \(m\) neighbors lie outside \(B\), the small-\(b\) case is impossible. In the bonus case at most \(b-d+m\le 2L+m<d/400\) vertices of \(B\) are not neighbors of this vertex. When the two bonus requirements hold there is thus an ordinary positive neighbor.

The union bound over the at most \(1+d^3\) tested positions for both signs costs at most \(2(1+d^3)(2/3)^L\le2(1+d^3)d^{-40}\). Consequently the local tests and, when needed, the bonus requirements hold together with probability at least \(1/12\). Keep precisely the successful words. Every successful word has the same sampling probability: the outside-\(U\) choices determine which \(e\) vertices receive an extra letter, and on success exactly \(e\) base alphabets increase from two to three. Hence the uniform distribution on the successful subset is the conditional sampling law. Symbols at distance at least three were initially independent ordinary ternary choices, giving assertion 2 in §2 by conditioning. The number kept is at least
\[
 \frac{3^M}{324}(2/3)^b\begin{cases}
 1,& b\le d-m,\\
 (3/2)^e,& b>d-m .
 \end{cases}
\]
Since \(b-e\le d+2L-d/54\le d-m\) in the second case, assertion 1 follows as well.

## 4. Global tests and the face decoder

Use independent uniform words on each block, with ordinary and kept marked words both allowed on the center blocks. Require every ordinary nonzero to have at least one ordinary opposite-sign neighbor. In addition, at the distinguished vertex \(y_v\) of an **ordinary** center block, if it is ordinary negative require an ordinary positive neighbor other than \(v\). Group the possible failures by tested vertex \(u\).

The probability of failure at any \(u\) is at most \(12p\). Indeed \(N[u]\) meets at most one nonsingleton block, by separation. In ordinary mode the bound follows from independence (for the extra test the union of failures costs at most \(p+(2/3)^{d-1}\)). For a marked block and \(u\) of distance at most three its test is already satisfied. At distance at least four, any symbols read in that block have distance at least three, and assertion 2 of §2 bounds the failure probability by \(12p\), using independence on the untouched singletons. The extra test is never imposed on a marked block.

The dependency degree is at most \(d^{10}\), since events at distance greater than ten use disjoint independent blocks. The asymmetric Lovász local lemma with parameters \(24p\) gives probability of success at least
\[
 (1-24p)^n\ge \exp(-48np)
\]
because \(24p\,d^{10}<1/2\). Equivalently, this is the elementary conditional-probability induction in [the marker-star note](kalai-marker-stars.md).

Decode each successful word using potentials \(0,\pm1/2\) at ordinary symbols, \(3/4\) at a special center and \(-1/4\) at its marked zeros. They are Lipschitz. Precisely the opposite ordinary nonzeros and the special center–marked zero edges are tight. A center is marked **if and only if** its edge to \(y_v\) is tight oriented from \(y_v\) to \(v\), and \(y_v\) has tight degree one: a false positive at an ordinary center is excluded by the extra test. Then all marked zeros are recovered as tight neighbors of the special centers. Every other nonzero is read from the orientation at an incident tight edge; isolated vertices are exactly the plain zeros. Thus the signed tight-edge set recovers the word and distinguishes the corresponding relative-interior faces.

## 5. Conclusion

Let \(s\) denote the total nonempty face count. We obtain
\[
 \log(s/3^n)\ge |S|\log(1+\rho)-48np
 \ge np\left[\frac{(3/2)^m}{2592 d^{12}}-48\right]>0.
\]
Indeed \(\rho<1\), \(\log(1+\rho)\ge\rho/2\), and \(0.4(d/1000-1)>12\log d+13\) at \(d=10^7\) and thereafter by differentiation. This proves the claimed stronger bound for \(n>2(d+1)\), and strict Kalai for all \(n\).

The argument addresses arbitrary order at sufficiently large regular degree, not all graphical polytopes. It uses no estimate for a facet count or for a triangulation.

The [series-parallel theorem](kalai-sp-all.md), [adjacent-cut rule](kalai-two-cut.md), and [neighborhood criteria](kalai-marker-exceptions.md) cover other ranges. [Braun–Bruegge–Kahle](https://arxiv.org/abs/2204.07239) and [Mori–Mori–Ohsugi](https://arxiv.org/abs/2612.21463) concern facet counts, not this total-face lower bound. Targeted searches did not locate an arbitrary-order regular-degree theorem for this invariant. Priority remains provisional.
