# Exact loss of distribution-freeness at the next random-walk Sylvester size

The universal random-walk Sylvester formula covers \(d+2\) consecutive points [Panzo, SPL 219 (2025), 110349](https://doi.org/10.1016/j.spl.2024.110349); the whole combinatorial type at that size is distribution-free by [Kabluchko–Panzo, DCG 76 (2026), Theorem 3.17](https://doi.org/10.1007/s00454-026-00820-2), with a Gale proof at that size attributed there to Barysheva. We classify the distribution of the *number* of nonvertices at the next size, not all combinatorial types, and establish that convex-position universality already fails there for every \(d\ge2\), even for smooth compactly supported **i.i.d.** increments. The distribution-free expected face numbers [Kabluchko–Vysotsky–Zaporozhets, 2017](https://arxiv.org/abs/1612.00249) of course do not change.

## 1. Exact statement

Write \(m=d+3\). Start with \(m-1\) deterministic increments \(v_i\in\mathbb R^d\), permute them uniformly, and take the \(m\) positions including the origin. Assume the \(d\times(m-1)\) increment matrix has rank \(d\), and choose a basis of its two-dimensional kernel. The rows of that kernel basis are planar points \(a_1,\ldots,a_{m-1}\); add \(a_0=0\). Assume they are distinct and all their unoriented pair directions are distinct. This makes all permuted walk configurations affinely general, as checked below. Let \(C(a)\) count unordered nontrivial bipartitions of the labels whose cross-pair directions form a single consecutive run in the circular ordering of all pair directions in the real projective line.

**Theorem.** The counts of permutations with two, one, and zero nonvertices, respectively, are
\[
 2C(a),\qquad m(m-1)-4C(a),\qquad (m-1)!-m(m-1)+2C(a). \tag{1}
\]
For \(m=5\) the only possible values of \(C\) are 1 and 2, both attained. For every \(m\ge6\) the possible values are exactly 0, 1, 2, all attained. In particular the probability of convex position with iid smooth compactly supported increments is not constant, for every \(d\ge2\). The finite range of \(C\) here is conditional on a generic deterministic tuple before exchangeable permutation, not a claim about extremizers within the smaller iid family.

## 2. Gale edges and rotating projection

For an order \(\pi\) of the increments, write \(S_0=0,S_j=\sum_{i\le j}v_{\pi(i)}\). If \(c=(c_0,\ldots,c_{m-1})\) is an affine relation, put \(b_i=\sum_{j=i}^{m-1}c_j\) for \(1\le i\le m-1\), so \((b_i)\) is in the kernel of the permuted increment matrix. Expressing \(c_0=-b_1\), the middle \(c_j=b_j-b_{j+1}\), and \(c_{m-1}=b_{m-1}\), shows that the coordinate row vectors of all affine relations are the negatives of the directed edges around the cycle
\[
 0,\ a_{\pi(1)},\ldots,a_{\pi(m-1)},\ 0. \tag{2}
\]
Any two rows of a relation basis are independent by the pair-direction condition: the edges of (2) are distinct unordered pairs. If any \(m-2=d+1\) walk points were affinely dependent there would instead be a nonzero relation vanishing at the two omitted indices, impossible. This proves general position.

A nonvertex is necessarily in the interior of the hull, since lying on a facet would give \(d+1\) points on its hyperplane. It is thus expressible as a strictly positive convex combination of *all* other points (assign initially a sufficiently small weight to their centroid and use interiority for the residual point). Equivalently there is a relation with just that coordinate negative and all others positive. By (2) and reversal of the projection vector if needed, a nonvertex is precisely an edge whose deletion leaves the order given by increasing projection of the planar points in some direction. Conversely any such sort gives a strictly signed relation of the required kind. Thus the multiplicity of the oriented cycle among circular versions of sorted projection orders is exactly the number of original nonvertices, necessarily at most two since the hull has at least \(d+1\) vertices.

There are \(m(m-1)\) projection orders: each unordered pair ties at two antipodal normal directions, all distinct, and a fixed strict total order cannot occur in disjoint angular cells because its inequalities define a convex open cone inside a halfplane. Now consider an oriented cycle with multiplicity two. The two linear orders are related by interchanging two consecutive blocks \(U,V\) (cyclically moving the cut), preserving order within each. Sweep the shorter arc of normals between directions realizing the two orders; it is shorter than \(\pi\) (antipodal orders would be reversals, not rotations). Each pair swaps at most once. The crossed pair normals are therefore precisely those between the blocks, so they constitute one circular run on the projective line. Pair lines and tie normals have the same circular order up to a fixed rotation.

Conversely, for a cut with its cross pairs one consecutive projective run, sweep a lift of that run between directions in the flanking gaps, using an arc shorter than \(\pi\). Only comparisons across the cut reverse. The starting order cannot interleave the blocks: a pattern \(U,V,U\) or \(V,U,V\) would violate transitivity after reversing just cross comparisons. Thus the orders are block concatenations and cyclic rotations of one another. There are two antipodal lifts yielding two reversed oriented cycles, distinct as \(m\ge5\), and no other cycles arise from the cut because the flanking gaps determine the two sorts. Conversely a twice-counted cycle has exactly two deletion edges and therefore determines its cut uniquely. We have exactly \(2C(a)\) cycles counted twice and total multiplicity \(m(m-1)\). There are \((m-1)!\) oriented cycles anchored at zero. This proves all of (1).

## 3. The sharp cut-count range

**Upper bound from five labels.** Restriction of a valid cut to any subset on which it is nontrivial is still valid: delete the other pair entries in its circular list. If three distinct cuts existed, fix an anchor label and orient their binary signatures to be zero there. The three column vectors on the point labels and the all-zero vector are four distinct binary vectors. At most three further labels distinguish all four: each new row splits at least one remaining equality class among these four vectors, and there are at most three splits needed. With the anchor, at most four labels now record three distinct nontrivial unordered cuts; extend to five labels. It therefore suffices to check \(C\le2\) on five labels.

Normalize the initial projection order of five labels to \(0,1,2,3,4\). Over a half-turn, its ten pair swaps are adjacent and yield reversal, and no pair swaps twice. All possible such reduced words can be enumerated by repeatedly swapping an adjacent *increasing* pair. The exact short certificate below (768 words) gives 8 with \(C=0\), 400 with \(C=1\), 360 with \(C=2\), and none with larger \(C\). It verifies also that the zero-cut words are generated from 
\(01,02,34,04,12,14,03,13,24,23\)
by cyclic starting-angle changes with relabeling, and reversal of the angle sweep. It remains to exclude this representative geometrically for the lower bound at five labels.

Put the initial projecting axis along \(x\), so \(x_0<\cdots<x_4\). The order of pair swaps equals the increasing order of their slopes (tie normal has cotangent equal to minus slope). Denote adjacent gaps by \(a,b,c,d'>0\) and adjacent slopes by \(u,v,w,z\). The representative requires \(u<z<v<w\). Normalize \(z=0,v=1\) by an increasing affine change of slopes, put \(u=-r\), and use \(x=ar\), \(P=b+cw\), \(Q=b+c\). Each nonadjacent slope is its length-weighted adjacent average. The required comparisons \(02<34\), \(04<12\), \(12<14<03\), and \(13<24\) give, respectively,
\[
 x>b,\quad P-Q-d'<a+x,\quad P>Q+d',\quad
 P a+x(Q+d')<P d',\quad P d'<b(P-Q).
\]
The two middle inequalities imply \(a+x< P d'/(Q+d')\): use \(a+x<d'+x(P-Q-d')/P\) and \(x<Pd'/(Q+d')\). Combine with the second inequality to obtain \(Q+d'>\sqrt{PQ}\). Also \(d'>bQ/(P-b)\) since \(x>b\). With \(t=P/Q>1\) and \(B=b/Q<1\), the bounds on \(d'/Q\) now imply
\[
 \sqrt t-1 < B(t-1)/t,\qquad B/(t-B)<B(t-1)/t.
\]
Thus \(B>t/(\sqrt t+1)\) and \(B<t(t-2)/(t-1)\), with \(t>2\). If \(t\ge ((1+\sqrt5)/2)^2\), the former contradicts \(B<1\). Below that threshold \((t-2)\sqrt t<1\), so \(t(t-2)/(t-1)<t/(\sqrt t+1)\), another contradiction. Hence \(C\ge1\) for five actual planar points. Changing the starting angle by one swap cyclically shifts the list and relabels the swapped pair; reversing a normalized sweep reverses the list and replaces labels \(i\) by \(4-i\). Both preserve realizability, so the one representative exclusion covers every zero word.

**Examples in all sizes.** Take \((t_i,t_i^2)\) with \(t_i=2^i\) in increasing order. The pair slopes \(t_i+t_j\) are distinct and ordered lexicographically by larger endpoint and then smaller. The split separating the last label and the split separating the last two labels each have a single cross run (one last row, or the two last rows omitting their mutual edge, which is last). Thus \(C=2\) by the upper bound. A five-point example with \(C=1\) is
\((12,5),(10,0),(8,6),(5,8),(11,7)\); the certificate checks its exact direction word and sole cut, \(\{1,2,3\}\) with zero-based labels.

To enlarge an example, place a new label \(p'\) very near an old \(p\) with generic joining direction distinct from all old pair directions. For each other old \(q\), the directions of \(pq,p'q\) are adjacent in the circular list, and the new direction \(pp'\) can be put in any chosen old gap. A valid enlarged cut cannot separate \(p,p'\): that would create at least \(m-1\ge4\) separate bit transitions at the adjacent pairs. If it does not separate them, the restriction is a nontrivial old valid cut, and each adjacency insertion merely duplicates its bit. The sole other insertion, \(pp'\), is an uncrossed bit. Hence inserting within the *inside* of the seed's unique cross run eliminates that cut and gives \(C=0\) at six labels; any further near-insertion preserves absence. Inserting within its uncrossed run instead preserves \(C=1\), and can be repeated. All choices can be rational and generic by avoiding finitely many lines for the new point.

**Exact certificate (Python 3, integers only).**
\[
\]

```python
from collections import Counter
from functools import cmp_to_key

def cuts(word, m=5):
    out = []
    for mask in range(2, 1 << m, 2):  # anchor zero on the zero side
        b = [((mask >> u) ^ (mask >> v)) & 1 for u, v in word]
        if sum(x != y for x, y in zip(b, b[1:] + b[:1])) == 2:
            out.append(mask)
    return out

def words(order, history=()):
    if len(history) == 10:
        yield history
    for i in range(4):
        u, v = order[i:i+2]
        if u < v:
            yield from words(order[:i] + (v, u) + order[i+2:],
                             history + ((u, v),))

tally, zeros = Counter(), set()
for w in words(tuple(range(5))):
    r = len(cuts(w))
    tally[r] += 1
    if r == 0:
        zeros.add(w)
assert tally == {0: 8, 1: 400, 2: 360}

def shift(w):
    u, v = w[0]
    T = {u: v, v: u}
    return tuple(tuple(sorted((T.get(i, i), T.get(j, j))))
                 for i, j in w[1:] + w[:1])

rep = tuple(tuple(map(int,p)) for p in
            "01 02 34 04 12 14 03 13 24 23".split())
orbit = set()
for w in (rep, tuple((4-j, 4-i) for i, j in rep[::-1])):
    while w not in orbit:
        orbit.add(w)
        w = shift(w)
assert orbit == zeros

pts = [(12,5),(10,0),(8,6),(5,8),(11,7)]
a = []
for i, (xi,yi) in enumerate(pts):
    for j, (xj,yj) in enumerate(pts[i+1:], i+1):
        x,y = xj-xi, yj-yi
        if y < 0 or (y == 0 and x < 0):
            x,y = -x,-y
        a.append((i,j,x,y))
def cmp(A,B):
    c = A[3]*B[2] - A[2]*B[3]
    return (c > 0) - (c < 0)
a.sort(key=cmp_to_key(cmp))
assert all(cmp(x,y) == -1 for x,y in zip(a,a[1:]))
assert cuts(tuple((i,j) for i,j,x,y in a)) == [14]

```

## 4. Exchangeable and i.i.d. consequences

For every planar configuration displayed above, translate anchor \(a_0\) to zero, take the rank-two matrix with other rows \(a_i\), and choose a full-rank increment matrix with that column space as its kernel. Thus all conditional cases in (1) actually arise. The generic rank and pair-direction conditions hold almost surely for every iid smooth full-dimensional increment density: the exceptional conditions amount to finitely many polynomial affine-dependence tests on finitely many permuted walks, and each polynomial is nonidentically zero (or, after fixing an admissible matrix, distinct Gale directions are an open dense condition on the Grassmannian). Pick compactly supported smooth increment laws \(\mu_i\) concentrated near the individual deterministic increments of a fixture. Their independently sampled ordered tuple, uniformly permuted, has the same convex-position probability as the fixture, by open stability of every sign in the finitely many generic permutations. Two configurations with different C therefore give different probabilities in this independent-but-permuted experiment.

If the iid probability of all vertices were universal for all smooth compactly supported densities, then for every list of such laws \(\mu_1,\dots,\mu_{m-1}\) it would be constant for their iid mixtures \(\mu=\sum b_i\mu_i\), on the nonnegative simplex \(\sum b_i=1\). By homogeneity the probability integral polynomial on the entire nonnegative cone would equal that constant times \((\sum b_i)^{m-1}\). The coefficient of \(b_1\cdots b_{m-1}\), divided by \((m-1)!\), is exactly the independent-but-permuted probability. It would have to be the same for both fixtures, a contradiction. Hence the iid probability is non-universal in every \(d\ge2\).

**Priority check.** The known complete \(d+2\)-point walk law and its Gale antecedent are credited above. Searches on \(d+3\) points and nonuniversal exchangeable walk hulls did not find this conditional count or the all-dimensional iid nonuniversality. The \(d+3\) appearing in Kabluchko–Panzo §4.3 is a *bridge length* for a cone on only \(d+2\) nonzero generators and is not this next-size affine walk hull. No claim is made here for more than \(d+3\) points.