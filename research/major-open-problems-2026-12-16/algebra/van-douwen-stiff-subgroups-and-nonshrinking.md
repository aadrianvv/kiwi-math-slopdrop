# Stiff subgroups and nonshrinking locally compact abelian groups: exact scalar criteria

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

Van Douwen posed Questions 11.2 and 11.4 in [A compact space with a measure that knows which sets are homeomorphic, Adv. Math. 52 (1984), 1–33, at pp. 29–30](https://www.sciencedirect.com/science/article/pii/0001870884900495?via%3Dihub). Question 11.2 asks for stiff (tiny fat) subgroups of every nondiscrete second-countable locally compact abelian group; 11.4 asks for a characterization of nonshrinking groups in the sense of Definition 3.1. The questions are also reproduced as [155 and 157 in the collected-papers inquiry list](https://staff.science.uva.nl/j.vanmill/Collections/eric.pdf#page=18). The latter word tests all compact sets under integer multiplication, not just sets where that multiplication is one-to-one.

Let \(G\) be a Hausdorff locally compact abelian group, written additively, and let \(\mu\) be Haar measure. A *compression* is a homeomorphism \(\phi:D\to E\) between compact subsets with \(\mu(D)>\mu(E)\). A subgroup \(H\) is *stiff* if every compression has some \(x\in D\cap H\) with \(\phi(x)\notin H\); it is *tiny* if for each countable \(C\subset G\) the \(z\) with \((z+C)\cap H=\varnothing\) are dense; it is *fat* if it meets every uncountable compact subset (van Douwen's Definitions 1.3–1.5). Write \(G[p]=\ker[p]\) for multiplication by the prime \(p\).

Choose any open subgroup \(V\simeq\mathbb R^d\times K\), with \(K\) compact abelian, using the usual principal structure theorem for locally compact abelian groups (the open-subgroup form of Hewitt–Ross, *Abstract Harmonic Analysis*, Vol. I, §24). Identify \(K\) and \(K[p]\) with their zero-Euclidean-coordinate copies in \(V\). In the statements below \([K:pK]=+\infty\) if \(pK\) is not open.

**Theorem.**
1. Suppose \(G\) is nondiscrete and second countable. It has a stiff subgroup iff for every prime \(p\) for which \(K[p]\) is finite,
   \[
   [K:pK]\ \le\ p^d |K[p]|.
   \tag{A}
   \]
   It can then be chosen tiny. Equivalently, a stiff subgroup exists iff no integer scalar map is a compression on a compact set where it is injective.
2. Under the same hypotheses, a stiff, tiny, fat subgroup exists iff (A) holds and, for every prime \(p\), the closed subgroup \(G[p]\) is either discrete or open. Equivalently the added condition is that for every prime with nondiscrete kernel the image \(pG\) is countable. In particular, \(G=\mathbb Z_p\) has no stiff subgroup at all, answering Question 11.2 negatively since \(p:\mathbb Z_p\to p\mathbb Z_p\) is an injective compression.
3. For arbitrary Hausdorff locally compact abelian \(G\), without second countability, van Douwen's nonshrinking property holds iff for every prime \(p\),
   \[
   [G[p]:K[p]]\,[K:pK]\ \le\ p^d .
   \tag{B}
   \]
   In particular a compact abelian group is nonshrinking exactly when it is divisible. Criterion (B) is a group-structural answer to Question 11.4.

## 1. The two scalar tests

It suffices in both tests to consider positive primes: \(\mu(-A)=\mu(A)\), and in the local injectivity test, if multiplication by a product is injective on a compact \(D\), each factor is injective on the compact image produced by the preceding factors. The global test composes on compact images without qualifications.

Inside \(V\) we have \(pV=\mathbb R^d\times pK\). If \(pK\) is not open then \(pK\) is a Haar-null compact subgroup of \(K\): a positive-measure compact subgroup is open by the Steinhaus theorem. Consequently \([p]\) maps every compact subset of \(V\) to a null set. If \(K[p]\) is finite, \(p\) is one-to-one on a sufficiently small identity neighborhood, so a positive-measure compact set in that neighborhood is an injective compression.

If \(pK\) is open, \([p]:V\to pV\) is open, since the surjection \(K\to pK\) is a continuous compact-to-Hausdorff quotient homomorphism. It follows by translating open pieces in \(V\) that \([p]:G\to pG\) is an open map and \(pG\) is itself an open subgroup. On \(K\), use probability Haar. If \(K[p]\) is finite of size \(k\), a compact subset on which \(p\) is one-to-one has image of normalized measure on \(pK\) equal to \(k\) times its measure in \(K\). This follows either by counting the \(k\) disjoint translates that saturate it or by the Haar integration formula over a quotient. The ratio for an injective compact piece of \(V\), measured in ambient Haar, is thus
\[
c_p=\frac{p^d |K[p]|}{[K:pK]}.
\]
For set pieces involving both coordinates this same identity follows by saturating the compact set by \(\{0\}\times K[p]\), using product Haar and the pushforward of probability Haar on \(K\); it is not limited to rectangles. Translates of \(V\) partition \(G\) into open-and-closed sets, so any compact meets only finitely many. Its images under \([p]\) of these pieces are disjoint when \(p\) is injective on the compact. Thus \(c_p\) is the same ratio for all injective compact pieces of \(G\).

If \(K[p]\) is infinite it is a nondiscrete compact group. A compact injective piece has Haar measure zero: infinitely many distinct translates by points of \(K[p]\) are disjoint within a single compact set. As \(V\) is open, \(G[p]\) is discrete precisely when \(K[p]\) is finite. These facts prove (A) is exactly the absence of any scalar compression on a compact injective piece. Every subgroup is carried into itself by \([p]\), so such a compression forbids stiffness.

For the nonshrinking test, still assuming \(pK\) open, \(J=G[p]\) is compact exactly when \(j=[J:K[p]]\) is finite: \(K[p]=J\cap V\) is compact open in \(J\). If \(j\) is infinite, choose arbitrarily many distinct cosets of \(K[p]\) in \(J\) and distinct translates of one positive-measure compact subset of \(V\) by those representatives. The translates are disjoint, while their images under \([p]\) all coincide. Thus nonshrinking fails. If \(J\) is compact, normalize its Haar mass to \(1\) and let \(\bar\mu\) be quotient Haar on \(G/J\) in Weil's integration formula. For a compact \(A\),
\[
\mu(A)\le \bar\mu(\pi A),
\]
since each fiber of the quotient map \(\pi\) contributes probability at most \(1\). Equality holds for a compact set saturated by \(J\). The map \(G/J\to pG\) induced by \(p\) is a topological isomorphism by openness proved above, so \(\mu(pA)=c'_p\bar\mu(\pi A)\) with a constant \(c'_p>0\). Evaluate on \(A=(B\times K)+J\), with a compact \(B\subset\mathbb R^d\) of positive measure (or the one point if \(d=0\)). There are \(j\) disjoint translates of \(B\times K\) in this set, and \(pA=pB\times pK\). Therefore \(c'_p=p^d/(j[K:pK])\). This proves (B), including necessity by taking this saturated \(A\). For compact \(G\) take \(d=0\), \(K=G\); (B) is precisely \(pG=G\) for all primes.

## 2. Simultaneous avoidance for one compression

Return to a nondiscrete second-countable \(G\) satisfying (A). In particular \(\mu\) has no atoms, is Radon, and all nonempty open sets have cardinality \(\mathfrak c\). For a compression \(\phi:D\to E\), define the continuous maps
\[
f_m(x)=\phi(x)-mx \qquad(m\in\mathbb Z,\ x\in D).
\]
There are countably many fibers of positive \(\mu\)-mass among all the \(f_m\). On each such fiber \(F\), \(\phi\) agrees with a translate of \([m]\), which is injective there. On *each Borel subset* \(A\subset F\), \(\mu(\phi(A))\ge\mu(A)\) by the scalar test on compact subsets of \(A\) and inner regularity on \(D\). Disjointify the countable list of positive fibers. The images of the disjointified pieces are disjoint because \(\phi\) is injective. Hence the union of those fibers has mass at most \(\mu(E)\). In the remaining Borel subset of \(D\), which has positive measure, every \(f_m\) has null fibers.

Also include the countably many continuous functions \(x\mapsto mx\) whose kernels are not open. A fiber of any such scalar map has zero Haar measure since a closed subgroup of positive Haar measure is open. By inner regularity we may now restrict to a compact subset of positive measure of the remainder, and then to the support \(P\) of its restricted Haar measure, a compact set of the same measure. For each function in the combined list, each fiber is null in \(P\), and every nonempty relatively open subset of \(P\) has positive measure.

There is a Cantor set \(Q\subset P\) on which *every* function in the combined list is injective. Here is the elementary fusion argument. For any listed continuous \(f\), the relation \(f(x)=f(y)\) is closed and has empty interior in \(P^2\), since a rectangle of equality would make \(f\) constant on a nonempty relatively open set. At depth \(n\), pick two sibling points in each previous relatively open neighborhood, avoiding equality for the first \(n\) functions between every pair of points, and also avoiding coincidences. This is possible because each unwanted equality is closed nowhere dense in the finite product of choices (coordinate projections are open); the diagonal also has empty interior since \(P\) has nonatomic full-support measure. Shrink the chosen neighborhoods to nonempty relatively open sets with disjoint closures of diameter at most \(2^{-n}\), with closures inside the corresponding parent and still avoiding the finitely many equalities between distinct new blocks. Each infinite branch has a single limit by compactness. Distinct branches eventually separate at a level arbitrarily far down, yielding the required simultaneous injectivity. In particular there are \(\mathfrak c\) candidates on which all evaluations used below exclude fewer than \(\mathfrak c\) points.

## 3. Subgroups by recursion and the exact fat obstruction

If the kernel of \([m]\) is open, its image \(mG\) is countable, because the open cosets of that kernel are pairwise disjoint in a second-countable space. Seed \(H_0\) with the countable subgroup generated by all such images. Enumerate all compressions and all pairs \((O,C)\) of a nonempty basic open set and a countable subset of \(G\), and, in the fat case, also all uncountable compact sets. There are at most \(\mathfrak c\) tasks: compact subsets are coded by countable bases, and a continuous map on each of them is determined by its values on a countable dense subset. Interleave tasks along the initial ordinal of cardinality \(\mathfrak c\); unused stages may be skipped.

At each stage maintain a subgroup \(H_\alpha\supseteq H_0\) and a disjoint set \(R_\alpha\) of forbidden points, each of size at most \(\max(\aleph_0,|\alpha|)<\mathfrak c\). They are increasing, with unions at limit stages. For a compression \(\phi\), choose \(x\) in the Cantor set of §2 with
\[
 \phi(x)-mx\notin H_\alpha\quad(m\in\mathbb Z),\qquad
 mx\notin R_\alpha-H_\alpha\quad(\ker[m]\ \text{not open}).
\]
For each of the countably many functions, injectivity on the Cantor set excludes at most \(\max(\aleph_0,|\alpha|)\) choices; their union has the same bound even if the continuum is singular. For scalars with open kernel, \(mx\in H_0\) and so it automatically avoids \(R_\alpha-H_\alpha\). Enlarge the subgroup to \(H_\alpha+\mathbb Z x\) and reserve \(\phi(x)\) outside it. No previous reservation is lost. For a tiny task \((O,C)\), choose \(z\in O\setminus(H_\alpha-C)\) and forbid all of \(z+C\), leaving the subgroup unchanged.

To allow the fat tasks, first assume every scalar kernel is either discrete or open. For a given uncountable compact set \(B\), choose \(y\in B\) avoiding all forbidden evaluations \(my\in R_\alpha-H_\alpha\) for scalars with nonopen kernel. Those kernels are discrete and so countable; each evaluation excludes at most \(\max(\aleph_0,|\alpha|)\) candidates, whereas \(|B|=\mathfrak c\) by the compact metric perfect-set theorem. Scalars with open kernel are again automatic. Insert \(y\) into the subgroup. Cardinal bounds persist since each step adds at most countably many generators or forbidden points. The final union is stiff and tiny by the corresponding witnesses, and fat if these extra tasks were included. It suffices to assume the discrete-or-open condition for primes: a product of scalars with discrete kernels is locally injective (compose identity neighborhoods of injectivity), whereas any factor with open kernel gives open kernel for the product. Thus the assertion holds for every nonzero integer; zero has open kernel.

Conversely, a stiff subgroup cannot contain an uncountable compact set (van Douwen's Remark 4.3). For completeness, any uncountable compact metric set contains a Cantor set and, by taking two disjoint successively tinier neighborhoods at each splitting in it, contains a Cantor subset of Haar measure zero. The ambient group has a positive-measure compact Cantor set: start with a positive-measure compact set, and successively retain finitely many disjoint compact pieces of diameter at most \(2^{-n}\) from each old piece, losing a summably small relative mass. Such a step follows by a finite cover by small open balls, disjointification into Borel pieces, and inner regularity. The intersection has positive measure and is compact zero-dimensional by its partitions into separated pieces. The support of its nonatomic restricted Haar measure is still positive and has no isolated points, hence is Cantor. A homeomorphism from that positive Cantor set into a null Cantor subset of the alleged compact set in the subgroup is a compression with no possible witness. Now if \(\ker[m]\) is nondiscrete, each of its cosets contains an uncountable compact set, so fatness requires \(H\) to meet each such coset. Hence \(mG\subset mH\subset H\). Since \(G\) is \(\sigma\)-compact, an uncountable \(mG\) would include some uncountable compact image, impossible. A countable image implies the closed kernel of \([m]\) is open by the Baire theorem applied to countably many cosets. This proves necessity of the exact fat condition.

## 4. Priority and scope

The 1979 [announcement, pp. 69–70](https://ir.cwi.nl/pub/12974/12974D.pdf#page=79) and the 1984 article §§3–4 use the same broad transfinite strategy, multiplication displacement functions and simultaneous injectivity, already proving stiff, tiny, fat existence for the author's nice groups and the groups \((\mathbb Z/p\mathbb Z)^{\mathbb N}\). Those cases, including the Boolean Cantor group, are not new. Here the positive-measure fiber removal uses only absence of scalar compression on injective compact subsets, distinguishes global nonshrinking from that condition, and handles nondiscrete scalar kernels and the necessary-and-sufficient extra condition for fatness. In §3.4 the article only states the necessary compact divisibility and a sufficient torsion-free divisible case; (B) gives the full characterization. This does not treat the optional nonabelian extension in §11, and does not identify arbitrary stiff subgroups or assert they are Haar-measurable.
