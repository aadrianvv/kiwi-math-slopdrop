# Chromatic EPPA witnesses and one-dependent coloring

Research proof, 19 December 2026. A separate extension-property companion to the [Truss simultaneous endomorphism theorem](truss-simultaneous-partial-endomorphism-extension.md). Here EPPA means extending each isomorphism between induced subgraphs of a fixed graph to an **automorphism** of one finite induced supergraph; colorings of the ambient witness are not required to be preserved by those automorphisms.

Every finite linear forest has a finite \(4\)-colorable host on which all its partial automorphisms extend to automorphisms and all its partial homomorphisms **into the host** extend to endomorphisms. For the \(n\)-vertex path the exact least chromatic numbers are

| \(n\) | EPPA alone | Joint EPPA and Truss extension |
|---:|---:|---:|
| \(1\) | \(1\) | \(1\) |
| \(2\) | \(2\) | \(2\) |
| \(3\) | \(2\) | \(3\) |
| \(4\)–\(5\) | \(3\) | \(3\) |
| \(6\)–\(8\) | \(3\) | \(4\) |
| \(\ge9\) | \(4\) | \(4\) |

The joint lower bounds already hold for the original Truss range restriction (maps into the path), and the uppers hold for arbitrary host-valued maps. The original Truss endomorphism-only optimum on paths with an internal vertex is \(3\).

More generally we characterize bounded-chromatic EPPA witnesses for the finite induced subgraphs of any countable graph whose age is closed under disjoint unions. The relevant infinite object is a 1-dependent proper coloring whose finite marginals depend only on induced graph structure. This yields chromatic lower bounds also for growing grids and regular-tree balls.

## 1. The finite graph criterion

Call a law on proper \([m]\)-colorings of a finite graph \(A\) *induced-invariant* if any isomorphism between two induced subgraphs transports the colored marginal on the first to that on the second, retaining the names of the colors. A finite \(m\)-colorable EPPA witness exists **if and only if** such a law exists.

For necessity fix one proper coloring of a finite witness and pull it back to \(A\) after a uniformly random automorphism of the witness. An automorphism extending a given partial isomorphism shows the required equality of marginals by right invariance of uniform measure on the finite automorphism group.

For sufficiency, first suppose that for each pair of distinct vertices some coloring in the support separates the two, and that for each nonedge some coloring in the support gives its two vertices one color. Approximate the weights by positive rational weights on the same support, preserving all invariance equations: those equations form a rational affine system, and rational points are dense in its solution space. Clear denominators and use a finite multiset \(I\) of proper colorings with the resulting multiplicities. In the categorical power \(B=K_m^I\) embed \(x\) by evaluation \((c_i(x))_{i\in I}\). The two support assumptions make the embedding induced and injective. For a partial isomorphism \(p:S\to T\), the number of coordinates \(i\) with \(c_i\circ p\) equal to any specified assignment on \(S\) equals the number of coordinates \(j\) with \(c_j|_S\) equal to that assignment. Match the coordinates bijectively in each fiber to obtain a permutation \(\sigma\) of \(I\) with \(c_{\sigma(i)}(x)=c_i(p(x))\) for \(x\in S\). Permuting coordinates accordingly is the required automorphism. If the law has full support and \(m>\Delta(A)\), the **same host** also extends every partial homomorphism from \(A\) into \(B\): use the Truss proof’s coordinate selection, since each output coordinate is a proper partial coloring and extends greedily, and every proper coloring is among the coordinates.

To finish sufficiency without the two support assumptions, complete and edgeless graphs may be handled directly. Otherwise induced invariance makes \(\Pr(c(u)=c(v))=p_0\) the same for every nonedge of \(A\). If \(0<p_0<1\), both assumptions already hold. If \(p_0=1\), adjacency is exactly inequality of colors in almost any coloring, so \(A\) is complete multipartite with at most \(m\) parts. Enlarge to equal finite part sizes; a partial isomorphism extends by permuting parts and then bijecting each finite part. If \(p_0=0\), almost every coloring is injective and \(m\ge |A|\). Replace the law by a mixture of uniform injective proper colorings and the following law: choose one nonedge uniformly, identify its endpoints for the coloring, and assign colors injectively to the resulting blocks, uniformly. The second law is induced-invariant. On a given subset, a specified assignment with one equality pair can arise only from selecting that pair as the nonedge, and uses one less color than the subset size; an injective assignment can arise from any chosen nonedge not wholly inside the subset and always uses the same number of color blocks. These counts depend only on the induced graph and the specified assignment. The new mixture has \(0<p_0<1\).

## 2. Passing from finite witnesses to a one-dependent process

Let \(\Gamma\) be countable and suppose its age is closed under finite disjoint unions. All its finite induced graphs admit finite \(m\)-colorable EPPA witnesses **if and only if** \(\Gamma\) admits an induced-invariant proper \([m]\)-coloring that is 1-dependent. Here 1-dependence means independence between the restrictions to any two disjoint vertex sets with no edge joining them.

One direction follows by restriction and Section 1. For the other, exhaust countably many disjoint copies of \(\Gamma\) by finite sets. Every induced graph in that exhaustion belongs to the age. By Section 1 it has an induced-invariant proper coloring law. A diagonal compactness limit gives an induced-invariant proper law on the whole disjoint union: every requested invariance compares only a finite number of vertices, and every edge constraint likewise. The successive copy colorings are exchangeable random elements of \([m]^{V(\Gamma)}\), a standard Borel space. By de Finetti they are iid given a random directing law \(\Lambda\).

For cylinder events \(E,F\) over disjoint nonadjacent sets in one copy, compare placing both events in copy 1 and placing \(E\) in copy 1 and \(F\) in copy 2. The probabilities agree even after multiplying by any finite list of cylinder events in further separate copies, since the finite induced graphs of the configurations are identified by an isomorphism. Consequently \(\Lambda(E\cap F)-\Lambda(E)\Lambda(F)\) has expectation zero against every finite product of cylinder probabilities under \(\Lambda\). In particular it has expectation zero against itself, since it is the difference of two of those products. Thus the difference is almost surely zero. In exactly the same way, comparing isomorphic cylinder events while multiplying by further copy events gives that \(\Lambda\) almost surely retains every induced invariance. Properness holds almost surely and all these requirements are countable, so some realization of \(\Lambda\) is the claimed induced-invariant 1-dependent law.

Equivalently this applies to any hereditary graph class closed under finite disjoint unions, by taking \(\Gamma\) to be the disjoint union of one representative of each of its finite members. For the infinite \(d\)-regular tree every isomorphism of finite connected induced subtrees extends to a global automorphism (successively match the unused branches). Thus 1-dependence makes an automorphism-invariant law there induced-invariant, and the criterion gives an equivalence with the existence of an automorphism-invariant 1-dependent coloring of the regular tree. It does not assert existence of such a coloring for a fixed \(m\).

## 3. Paths and further lower bounds

For the doubly infinite path, [Holroyd–Liggett, Theorem 1 and equation (8)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7779D64A2BF1BD4BE388D5DEEE1A3877/S205050861600007Xa.pdf/finitely_dependent_coloring.pdf#page=16) construct a stationary 1-dependent proper \(4\)-coloring with interval cylinder probabilities \(B(w)/(2^{|w|}(|w|+1)!)\), where \(B(w)\) counts proper buildings of the word. Reversal preserves the building count and every proper interval word has a building (insert in interval order). Thus marginals are rational, have full support on proper words, and are reflection invariant. In a finite induced subset the path components have mutually independent colorings by 1-dependence. Their laws depend only on their lengths, with reflection invariance within each component. This gives an induced-invariant full-support law for every finite linear forest, and Section 1 gives the joint \(4\)-colorable host.

Conversely, an infinite sequence of arbitrarily long paths with \(3\)-colorable EPPA witnesses would imply that all finite induced subgraphs of the doubly infinite path have such witnesses (each embeds into some sufficiently long path; a witness for a bigger original graph works for a smaller one). By Section 2 this would give a stationary 1-dependent proper \(3\)-coloring of the infinite path, impossible by [Schramm’s bound as stated and proved in Holroyd–Liggett, introduction and Corollary 17](https://arxiv.org/pdf/1403.2448). Concretely, each color is a stationary 1-dependent hard-core process and hence has density at most \(1/4\). Three such marginal densities cannot sum to one.

The same lower transfer applies to integer lattices, or regular trees, since in each every finite list of finite induced subgraphs embeds as a disjoint union (move the subgraphs into sufficiently separated balls). In particular, by [Holroyd–Liggett, Proposition 7](https://arxiv.org/pdf/1403.2448#page=8), EPPA witnesses for sufficiently large boxes in \(\mathbb Z^d\) need at least \(\lceil(d+1)^{d+1}/d^d\rceil\) colors, with the stronger bounds \(9\) and \(12\) for \(d=2,3\) respectively; for sufficiently large balls in the infinite \(d\)-regular tree the lower bound is \(\lceil d^d/(d-1)^{d-1}\rceil\), \(d\ge2\). The quantifier is separately for each fixed dimension or degree. These are transfers of their infinite-process bounds, not improved estimates for those processes.

## 4. Exact finite path thresholds

For \(n=3\) the path is complete bipartite, and its EPPA optimum is \(2\). For \(n\ge4\), the nonedges between positions \(1,3\) and between positions \(1,4\) must have the same colored marginal under an induced-invariant law, but are respectively monochromatic and bichromatic in every proper two-coloring. Thus at least three colors are needed for EPPA.

Average any induced-invariant proper three-color law over the color permutations. It is determined by nonnegative weights on the proper words canonicalized by first occurrence of colors, with total weight one. Its invariance is exactly the integer system equating the total weights of every prescribed equality pattern on every two isomorphic ordered induced copies. In fact, conditional on an equality pattern on a subset, applying color symmetry makes the literal color names uniformly distributed over injections of that pattern’s classes into the palette.

The exact certificate below verifies four finite facts:
* \(P_5\) has an invariant law with full support (integer weights \(1,1,2,2,4,2,3,1\) in lexicographic canonical-word order).
* Every invariant three-color law on \(P_6\) gives the alternating two-color word zero weight.
* \(P_8\) has an invariant law, uniform on the 28 displayed canonical words (and on their relabelings).
* There is no invariant three-color law on \(P_9\).

Full support on \(P_5\) restricts to full support on every shorter path: a proper word on a subinterval extends to the longer path. Section 1 gives the joint upper with three colors through \(n=5\) (the edgeless or one-edge cases use one or two directly). The \(P_8\) law gives the EPPA-only upper through \(n=8\) by restriction. Failure on \(P_9\) persists on all longer paths.

For the sharp joint lower, suppose the host for \(P_6\) has both extension properties and a proper three-coloring \(c\). Pull \(c\) back by a uniformly random **endomorphism** of the host and then restrict to \(P_6\). The resulting law is induced-invariant, because right composition by an automorphism permutes the finite endomorphism monoid. The homomorphism mapping the two bipartition classes of \(P_6\) to the two endpoints of any original edge extends to an endomorphism and occurs with positive probability. Its pullback has the alternating two-color pattern, a contradiction after symmetrizing the colors. This argument also applies if the original path is longer, by restriction to \(P_6\). Sections 2–3 give a separate noncomputational mechanism for the eventual four-color lower.

**Integer replay (plain Python 3).** Each generated row equates two sums of nonnegative unknowns. Cancellation of equal variables is sound, a row with one side empty kills every remaining variable on the other, and a row with one distinct variable on each side with the same multiplicity equates them. No linear-programming or floating-point solver is used.

~~~python
from itertools import product, permutations, groupby
from collections import defaultdict, Counter

def pattern(w, order):
    d = {}
    return tuple(d.setdefault(w[i], len(d)) for i in order)

def words(n):
    return [w for w in product(range(3), repeat=n)
            if all(w[i] != w[i+1] for i in range(n-1))
            and w == pattern(w, range(n))]

def given_order(W, order):
    d = defaultdict(set)
    for i, w in enumerate(W):
        d[pattern(w, order)].add(i)
    return d

def orders(runs):
    groups = [tuple(g) for _, g in groupby(runs, len)]
    for blocks in product(*(permutations(g) for g in groups)):
        for ss in product(*((r,) if len(r) == 1 else (r,r[::-1])
                            for r in sum(blocks, ()))):
            yield sum(ss, ())

def system(n):
    W, refs, rows = words(n), {}, set()
    for mask in range(1, 1 << n):
        runs = []
        for i in range(n):
            if (mask >> i) & 1:
                if runs and runs[-1][-1] == i-1:
                    runs[-1] += (i,)
                else:
                    runs.append((i,))
        runs.sort(key=lambda r: (len(r), r))
        k = tuple(map(len, runs))
        if k not in refs:
            refs[k] = given_order(W, sum(runs, ()))
        L = refs[k]
        for order in orders(runs):
            R = given_order(W, order)
            for u in L.keys() | R.keys():
                a, b = L.get(u, set()), R.get(u, set())
                if a != b:
                    left, right = tuple(sorted(a-b)), tuple(sorted(b-a))
                    rows.add(min((left,right), (right,left)))
    return W, sorted(rows)

def surviving(W, rows):
    parent, dead = list(range(len(W))), set()

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    changed = True
    while changed:
        changed = False
        for L, R in rows:
            c = Counter()
            for sign, side in [(1,L), (-1,R)]:
                for i in side:
                    r = root(i)
                    if r not in dead:
                        c[r] += sign
            a = [(r,x) for r,x in c.items() if x > 0]
            b = [(r,-x) for r,x in c.items() if x < 0]
            if bool(a) != bool(b):
                dead.update(r for r,x in a+b)
                changed = True
            elif len(a) == len(b) == 1 and a[0][1] == b[0][1]:
                parent[b[0][0]] = a[0][0]
                changed = True
    return {w for i,w in enumerate(W) if root(i) not in dead}

def check(n, weights):
    W, rows = system(n)
    assert len(W) == len(weights) and sum(weights) > 0
    assert min(weights) >= 0
    assert all(sum(weights[i] for i in L) == sum(weights[i] for i in R)
               for L,R in rows)

check(5, [1,1,2,2,4,2,3,1])
T = set("""01012010 01012101 01020101 01020102 01020120 01020210
01021010 01021012 01021021 01021201 01201012 01201020 01201021
01201201 01201202 01201210 01202010 01202101 01202102 01202120
01210102 01210120 01210121 01210201 01210210 01210212 01212012
01212021""".split())
assert len(T) == 28
check(8, [int(''.join(map(str,w)) in T) for w in words(8)])
assert (0,1,0,1,0,1) not in surviving(*system(6))
assert not surviving(*system(9))
~~~

**Scope and priority.** Classical unrestricted finite graph EPPA is Hrushovski’s result; no novelty is claimed there, nor for the Holroyd–Liggett coloring or lower bounds themselves. Focused searches on chromatic EPPA witnesses and finitely dependent coloring did not locate the finite criterion and transfer above. The path thresholds and finite linear forest upper do not cover arbitrary degree-two graphs with cycles. This is a chromatic witness result, not a result minimizing witness vertex count.
