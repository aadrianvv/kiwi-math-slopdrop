# The exact jump to restricted Bell numbers in finite relational languages

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r303.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

We determine the minimum eventual labelled speed at the entrance to the penultimate range in [Laskowski and Terry, *Jumps in speeds of hereditary properties in finite relational languages*, Problem 1.6](https://arxiv.org/pdf/1803.10575#page=4), and characterize equality. We use “minimum” in the **speed** sense, as in the comparison there with the two graph classes attaining the Bell bound. We do not classify all classes minimal under inclusion subject to lying in the range. These notions differ already for graphs. The illustrative strict inequality for transitive tournaments immediately following Problem 1.6 in the linked version is reversed: $n!>B_n$ for large $n$.

For graphs, the Bell lower bound and the two equality families are due to [Balogh, Bollobás and Weinreich, Theorem 2](https://www.math.u-szeged.hu/~hajnal/seminars/kombszem/cikkek/szemi_enu.pdf#page=3). Their [Section 7](https://www.math.u-szeged.hu/~hajnal/seminars/kombszem/cikkek/szemi_enu.pdf#page=19) distinguishes this from families minimal under inclusion; see also [Atminas, Collins, Foniok and Lozin, Sections 1 and 3](https://arxiv.org/pdf/1405.3118#page=2). We extend the minimum-speed theorem to arbitrary finite relational signatures.

The [polynomial-window theorem](BELL-WINDOW.md) describes all speeds within a polynomial factor above this bound and gives a sharp further jump. The [decision procedure](DECISION.md) takes a finite forbidden list, or a universal first-order sentence, and decides the threshold in the same signatures.

## 1. The minimum

Let $L$ be a fixed finite relational language, possibly with constant symbols as in that paper, of maximum relation arity $r\ge2$. A hereditary class $\mathcal H$ of finite structures is closed under isomorphism and taking induced substructures (retaining named elements). Write $f(n)$ for the number of its members on $[n]$. Let
$$
 b_j(n)=\#\{\text{partitions of }[n]\text{ into blocks of size }1\text{ or at least }j\},\qquad j\ge2.
$$
Thus $b_2(n)=B_n$. Put $h=0$ if $L$ has no constants and $h=1$ otherwise, and use $(n)_a=n(n-1)\cdots(n-a+1)$.

**Theorem.** Suppose
$$
 \limsup_{n\to\infty}\frac{\log(1+f(n))}{n\log n}\ \ge\ 1.
$$
Then, for all sufficiently large $n$,
$$
 f(n)\ \ge\ (n)_h b_r(n-h).
$$
The bound is attained. If equality holds infinitely often, the class coincides, at all sufficiently large orders, with one of the following classes:

* With constants, name a single element by all of them. The other elements are free. Without constants all elements are free.
* Prescribe the value of every relation on every equality pattern of its arguments (also recording equality to the named element if present). Partition the free elements into arbitrary blocks.
* For a fixed nonempty selection of arity-$r$ symbols, reverse the prescribed value precisely on tuples of $r$ **distinct free** elements in a common block.

The whole class so described for a fixed choice of prescriptions and selection will be called a minimum class. If there are no constants, we prove the following stronger dichotomy: either $\mathcal H$ contains a minimum class, or $f(n)/(n^D b_r(n))\to\infty$ for every fixed $D$. No arity-$0$ or arity-$1$ language can meet the growth hypothesis, by counting unary colors and named points.

In particular, for simple $r$-uniform hypergraphs the two minimizers are disjoint unions of complete $r$-graphs and their complements. For each minimum class, the partition is recovered up to splitting blocks of size less than $r$ into singletons: one selected relation gives exactly the monochromatic-block $r$-sets. Thus its speed is as stated. It is hereditary, and the estimates below show it lies in the penultimate range, with log speed asymptotic to $n\log n$.

## 2. Numerical estimates

Let $\lambda>0$ solve $\lambda e^\lambda=n$, so $\lambda\sim\log n$. For fixed $j\ge2$ and $0\le a\le C\log n$ with fixed $C$, uniformly,
$$
 b_j(n-a)\ \sim\
 \frac{(n-a)!\lambda^{-(n-a)}}{\sqrt{2\pi n(1+\lambda)}}
 \exp\left(e^\lambda-1-\sum_{i=2}^{j-1}\frac{\lambda^i}{i!}\right). \tag{1}
$$
Indeed, the exponential generating function is $\exp(\sum_{i\in I_j}z^i/i!)$, where $I_j=\{1\}\cup\{j,j+1,\ldots\}$. In Cauchy's formula at radius $\lambda$, after extracting the value at $\lambda$ and the radial power, the angular integrand is
$$
 \exp\left(\sum_{i\in I_j}\frac{\lambda^i}{i!}(e^{\mathrm i i\theta}-1)-\mathrm i(n-a)\theta\right).
$$
On $|\theta|\le n^{-2/5}$ the exponent is $-n(1+\lambda)\theta^2/2+o(1)$ uniformly: omitting finitely many indices and shifting by $a$ costs a polylogarithm times $|\theta|$, and the third-order error is $O(n(1+\lambda)^2|\theta|^3)$. Elsewhere up to $\pi$ in absolute value its real part is at most
$$
 -e^\lambda(1-e^{-\lambda(1-\cos\theta)})+O(1+\lambda^{j-1})\le -\Omega(n^{1/5}).
$$
Integration gives (1). In particular
$$
 \frac{(n)_a b_j(n-a)}{b_j(n)}\sim\lambda^a,\qquad
 \log B_n=n\log n-n\log\log n+O(n).
$$
If $2\le j<r$ and $a$ is fixed then $b_j(n-a)/(n^D b_r(n))\to\infty$ for every fixed $D$: the gain includes $\exp(\lambda^{r-1}/(r-1)!)$ with $r-1\ge2$.

## 3. Reduction to arrays

Until Section 7 suppose there are no constants. We allow nullary truth values, or equivalently separate the finitely many choices of them. We rely on two structural results of Laskowski and Terry ([arXiv version](https://arxiv.org/pdf/1803.10575), [journal DOI](https://doi.org/10.1016/j.jctb.2021.12.004)); here are exactly the inputs and the refinements of the count required here.

**Mutually algebraic case.** By their [Proposition 4.12 and Theorem 4.13](https://arxiv.org/pdf/1803.10575#page=23), under our growth hypothesis some totally bounded hereditary class in a finite language with possibly additional constants has unbounded component sizes and maps into $\mathcal H$ preserving the labelled universe with at most polynomially many preimages. Indeed the remaining cases have bounded component sizes and speed exponent strictly less than one, or are basic, of at most exponential speed up to a polynomial. Total boundedness implies bounded degree $\Delta$ in the Gaifman graph: each point occurs in a bounded number of tuples of each relation of arity at least two, by the bound for a single fixed coordinate. Two points are adjacent when they occur in a common relation tuple.

From an arbitrarily large component, grow a connected set by successively including whole relation tuples meeting it and adding at least one new vertex. The increments are bounded by the maximum arity of this fixed auxiliary language, and the tuples witnessing connectivity stay inside. Stop just below $n$ minus the number of constants (within a bounded additive error), include the constants, and fill up to $n$ arbitrarily. This induced structure has a connected induced substructure on $n-O(1)$ vertices when ignoring the constant names. Fix the extra points individually. The remaining automorphism group has size at most $n\max(1,\Delta)^n$, by exposing images along a spanning tree. Removing the pointwise fixing costs only a polynomial. Thus $f(n)\ge n!\exp(-O(n))$ for every large $n$, much more than required.

**Non-mutually algebraic case.** Apply their [Proposition 4.24 and Definitions 4.21–4.22](https://arxiv.org/pdf/1803.10575#page=28) to the universal theory of $\mathcal H$. There is an infinite structure all of whose finite induced substructures belong to $\mathcal H$, with a parameter set $M$ and pairwise disjoint $s$-tuples $b_{i,q}$ off $M$ for $i\in\mathbb N$, $q\in\mathbb Q$, where $1\le s\le r$. Each tuple has $s$ distinct entries. Its complete quantifier-free type over $M$ is $p_i$, different for different rows. Applying the same order automorphism of $\mathbb Q$ in every row preserves the structure and fixes $M$. The types over $M$ of all $s$-tuples off $M$ not permutations of array tuples form a finite list (hybrid types).

When $s\ge2$, take $\ell=\lfloor n/\log n\rfloor$ rows with disjoint type orbits under coordinate permutations, avoiding all hybrid types and their permutations. This is possible since each orbit is finite. A set $A\subseteq M$ of $O(\ell)$ parameters keeps all the distinct types in those orbits and the hybrid list distinct: while a pair still agrees on the parameters chosen so far, add the at most $r$ parameters in an atomic distinction. Each step increases the number of classes in the finite list of $O(\ell)$ types.

Use $A$, a further set of fewer than $s$ filler points off the chosen rows, and $m=(n-|A|-O(1))/s$ whole tuples from these rows, with row multiplicities $m_i$ differing by at most one, to make up exactly $n$ points. An automorphism fixing the parameters and fillers pointwise preserves the grouping into tuples and their row assignments: the image of the specified enumeration of each tuple must have its restricted type, excluding every hybrid and every enumeration from another row. Thus its full automorphism group has order at most
$$
 n^{O(\ell)}(s!)^m\prod_i m_i!.
$$
Consequently $\log f(n)\ge n\log n-(n/s)\log\log n-O(n)$, which again suffices. We are left with $s=1$.

## 4. A unary array and localization

Consider templates with a finite fixed set of core points and rows indexed by $\mathbb Q$. In each row are $t$ distinct marker points with specified slots, and infinitely many leaves indexed by $\mathbb Q$. All points are distinct. Every atomic fact is determined by the core points, marker slots, equalities, relative order of rows, and relative order of the leaves used within each row. Require that every finite induced structure belongs to $\mathcal H$; the roles and orders are **not** added to its language.

The array with $s=1$ gives such a template with a varying atomic test. To see this, start from infinitely many distinct row types. Pick an atomic test over $M$ distinguishing two. Keep a row giving one answer and an infinite pool giving the other, and repeat within the pool. Thus the test chosen at step $i$ distinguishes the chosen row from every later one. Thin so that the test has fixed syntax, equality pattern and orientation, and by the infinite delta-system lemma for bounded finite sets the parameter sets have a common root and pairwise disjoint remainders. Thin again to fix the positions of the root. The root is our core, and the remaining parameters at step $i$ are the marker slots of row $i$. Use for the leaves in each row an interval of rational indices, with disjoint intervals arranged in increasing row order. By simultaneous order indiscernibility of the array, the internal leaf orders suffice once the rows are specified. Apply infinite Ramsey successively to row subsets of each size up to $r$, coloring them by all possible atomic patterns of that many ordered rows with the core. There are finitely many colors. Transfer the resulting pattern to rationally indexed rows: every finite selection embeds in the thinned array. The test with the markers of row $i$ differs on a leaf in that row and a leaf in any later row.

If any atomic truth in this template depends on the internal leaf order, changing the order by an adjacent swap of two distinct leaf roles can change the truth (repeated arguments of each role change together). Fix the other entries of the tuple, and take arbitrarily many leaves in the open interval available for the two roles. With those fixed parameters the test orders these leaves. This gives $(n-O(1))!$ labelled structures on every large order $n$, by fixing the parameter labels and permuting the others. So assume the leaves within each row interchangeable.

Now consider all such templates with interchangeable leaves in each row and a test of the following form. A single atomic relation
$$
 F(x;\bar y_i,\bar v_i,\bar c)
$$
uses as distinct roles a new leaf $x$, all $t$ marker slots $\bar y_i$ of a row $i$, $d$ distinct companion leaves $\bar v_i$ of that row, and core points $\bar c$. Repeated positions are allowed. Its three values according as the row of $x$ is before, equal to or after $i$ are **not all equal**. Such templates exist by the preceding construction with $d=0$. Choose $t$ as small as possible, then $d$ as small as possible, allowing arbitrary finite cores. Discard unused core points.

Here is the key consequence. In any atomic test varying a fresh leaf $x$ with its remaining arguments fixed, the response is constant in each open interval between the finitely many rows of those arguments, and has a value at each such row. If not globally constant, at some argument row the values immediately before, at and immediately after are not all equal. Restrict to an open interval about this row excluding the other argument rows. Fix all arguments from outside it as extra core points, keep only the marker slots used at this row throughout the interval, and move this row's arguments together to any row in the interval. This is again a template of the specified kind: outside arguments have fixed order relative to the interval. Hence at the row of the change there must be at least $t$ distinct markers and, if exactly $t$, at least $d$ distinct companion leaves. In particular:

* fewer than $t$ markers anywhere in the test cannot give variation;
* with exactly $t$ markers and $d$ companion leaves in total, variation requires all of them to be in the same row.

Only the original core points are treated as core in applying these conclusions to the original template.

## 5. A positive marker count gives a strict gain

Suppose $t\ge1$. Fix the core and two buffer leaves from rows before and after the active rows. In $\ell=\lfloor n/\lambda\rfloor$ active rows take every marker and $d_i$ leaves per row, making $N=n-O(1)=\sum_i(t+d_i)$ points besides the fixed ones. Balance the $d_i$ to within one; they tend to infinity. We claim the number of labelled copies obtained by fixing the indicated labels is at least
$$
 \frac{N!}{\ell!(t!)^\ell\prod_i d_i!}. \tag{2}
$$

Call two active points twins if their transposition is an automorphism. This gives an equivalence relation after adjoining equality, by conjugation. Leaves of one row are twins. Leaves from different rows are not: testing against the markers and companions of the earlier or of the later row distinguishes them, since the middle value differs from at least one of the other two. Companions can avoid both points. Nor can an active marker be a twin of an active leaf: take the marker's row test using companions and three samples of $x$ avoiding the leaf, with the two buffers as the outside samples. Swapping the marker for the leaf gives variation with only $t-1$ markers, a contradiction.

Markers in different rows cannot be twins. If $t>1$ or $d>0$, the same swap argument yields a varying test with the markers and companions split across two rows. If $t=1,d=0$, a leaf in one of the two rows distinguishes the markers, by the three response values. Thus all marker twin classes have size at most $t$, and the larger classes among the active points are exactly the leaf groups.

Any automorphism fixing the core and buffers pointwise must therefore preserve the active marker set and permute the leaf groups. Applying it to a varying test in each row proves by localization that the $t$ markers of a row move together to a marker row. For $d>0$ its companion leaves must go to that same row, so the marker action determines the action on leaf groups. For $d=0$ the pointwise marker stabilizer preserves each leaf group by the distinct response profiles already proved. Thus there are at most $\ell!(t!)^\ell$ marker actions, with kernel at most $\prod_i d_i!$, proving (2).

Write $u=N/\ell=\lambda+o(1)$. Stirling's formula and the balancing give
$$
 \sum_i\log(d_i!)=N\log u-N+(\tfrac12-t)\ell\log u+O(\ell).
$$
Indeed expand $v\log v-v$ at $u$ with $v=d_i=u-t+O(1)$ and sum the linear terms. By (1),
$\log B_n=n\log\ell-\ell\log\ell+O(\ell)$, since $\ell=e^\lambda+O(1)$. Taking logs in (2) yields
$$
 \log f(n)\ge\log B_n+(t-\tfrac12)\ell\log u-O(\ell),
$$
which proves the required superpolynomial gain.

## 6. Pure rows

It remains that $t=0$. If an atomic fact is sensitive to the order of the occupied rows even with the grouping into rows fixed, some adjacent swap of two row roles changes it. Freeze the other arguments and take many rows in the interval for the two roles, with $r+1$ leaves per row. On these points the rows are exactly the twin classes: a single cross-row twin pair would allow every permutation of the two rows' union, contradicting the test by swapping whole rows. The order of the rows is recovered by the test using its specified numbers of distinct leaves from each row. With the frozen arguments and a bounded number of filler points fixed separately to hit the required order, this gives at least $n!\exp(-O(n))$ labelled copies. Here twin tests need only be made between points in the indicated full rows; the fillers do not affect them.

We may thus ignore row order. For an atomic pattern specify its fixed core entries and all equalities of its leaf entries. Its truth is a function of the partition of the distinct leaf roles into rows. Call the value with all rows distinct its baseline. There is a nonconstant pattern by the defining varying test. For each nonconstant pattern consider a partition $\pi$ differing from baseline, minimal in the sense that all proper refinements give baseline. Let $j$ be the size of its largest part, so $2\le j\le r$.

Suppose some such choice has $j<r$. Fix labels for the $c$ core points. Realize any partition of the other $n-c$ points into singletons and blocks of size at least $j$, with at least $r+2$ nonsingleton blocks, by using its blocks as distinct rows. This assignment of blocks is recoverable. All members of a nonsingleton block are twins. Transposing any such member $x$ with any leaf $y$ outside the block changes a test: realize $\pi$ with $x$ in a largest part using its block, and use distinct other nonsingleton blocks for all other parts, avoiding the row of $y$. The swap properly refines $\pi$. Thus each nonsingleton block is one whole twin class among the free labels.

To exclude spurious classes made of singleton rows, test whether a twin class can supply a designated largest part of $\pi$ with nonbaseline truth, the remaining parts each taken from a different other twin class. Each actual nonsingleton block can. A class consisting of singleton rows cannot, as the row partition would properly refine $\pi$: different twin classes never share a row. This proves recoverability. Partitions with fewer than $r+2$ nonsingleton blocks cost only $O((r+2)^n)$, by coding singleton points with one extra color. The lower bound $b_j(n-c)-O((r+2)^n)$ suffices by (1).

In the remaining case every such minimal departure has $j=r$. Consequently any pattern with nonconstant row dependence uses $r$ distinct leaf arguments, and changes only when all $r$ are in the same row. Indeed a nonbaseline partition has a minimal nonbaseline refinement. All the other patterns are independent of grouping. Discard the core. There is still a nonconstant test, since it must have used only leaves. The arbitrary finite selections of leaves now give exactly a minimum class, as required.

## 7. Named elements and eventual equality

If there are constants, stratify by their finitely many possible equality patterns. For a fixed pattern with $a$ distinct named elements, order those elements by first occurrence in a fixed list of constant symbols. Encode the relations on the $n-a$ free points in a constant-free finite language: use a symbol for each choice of which argument slots contain named elements and which names appear there, leaving the other slots as arguments. This includes nullary information. The induced class on the free points is hereditary, its maximum arity is $r$, and its contribution to $f(n)$ is **exactly** $(n)_a g(n-a)$ for its own labelled count $g$. No distinguishability by relations is needed, since the constants themselves are part of the labelled structure.

At least one stratum meets the exponent hypothesis. Thus (1) and the constant-free result give the lower bound. If such a stratum has $a>1$, its contribution exceeds the proposed minimum by a factor tending to infinity. With $a=1$, unless there is again a strict eventual gain, the constant-free result gives a minimum class in that stratum. Only unmodified arity-$r$ symbols can have arity $r$ in the code, giving exactly the stated form after decoding.

Finally each minimum class is given by finitely many forbidden induced substructures. Check the named points, the fixed patterns and the consistency of the common toggle bit on each free $r$-set by bounded tests. The $r$-sets with toggle bit one must form a disjoint union of complete $r$-graphs. Equivalently, for any two intersecting such sets, all $r$-subsets of their union must have bit one. For sufficiency, any complete set of size at least $r$ meeting an edge expands to a complete set on their union: for an $r$-set using points of both, choose an old $r$-set containing its old points outside the edge and a fixed point of intersection, and use the condition with the edge. Iterate along connected components. Thus any violation has bounded size, including the names.

If $\mathcal H$ contains a minimum class but has extra structures at unbounded orders, each such extra structure carries a bounded witness of nonmembership in that class. Retaining the witness and arbitrarily many further points shows strict inequality at every sufficiently large order. This proves the equality statement and completes the theorem.
