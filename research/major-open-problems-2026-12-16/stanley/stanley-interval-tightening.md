# Anchored sparse tightening beyond laminar matroids

Research note, 17 December 2026. This strengthens the [dual-laminar construction](stanley-dual-laminar-tightening.md) and includes a tightening that cannot start from a laminar matroid. The base theorem before tightening is already covered by the positroid theorem; proof below gives a different explicit order ideal.

**Theorem.** Let \(N\) be a simple matroid of rank \(2\le K<n\) on a linearly ordered ground set \(E=[n]\), whose bases are the \(K\)-subsets satisfying an upper quota \(|C\cap F|\le d_F\) on each of some ordinary, non-wrapping intervals \(F\). Let \(\mathcal C\) consist of free bases of \(N\) (all their one-element exchanges are legal), pairwise nonadjacent, containing the first element \(e=1\). Remove these bases from \(N\), yielding \(N'\). Then \((N')^*\) satisfies Stanley's independence h-vector conjecture.

The exact scope is ordinary interval upper quotas with the anchor first in that same order; cyclic wrap constraints are not used. The intervals are not assumed laminar.

## 1. Encoding and its right-to-left inverse

Represent a basis \(B\) of \(N^*\) by the 0–1 word selecting its complement \(C\) as zeros. Include the root interval with \(d_E=K\). Call a quota interval tight when it contains exactly \(d_F\) zeros. For a selected position \(b\) (a 1), a swap to an omitted \(z\) is possible exactly when \(z\) lies inside every tight quota interval containing \(b\): only those bounds can obstruct introducing the zero at \(b\). Thus internal passivity with the linear order means an earlier omitted point lies in the intersection of the tight intervals containing \(b\), an interval. Equivalently, the immediately preceding zero globally lies in every such tight interval. Erase the internally active 1's. The core word starts with 0 and has exactly \(K\) zeros; record the lengths \(m_j\) of its following 1-runs as the monomial \(\prod_{j=1}^K x_j^{m_j}\). Total degree is the internally passive count, with degree distribution \(h_{N^*}(t)=t^{r(N^*)}T_{N^*}(1/t,1)\).

Index core symbols \(1,\dots,m\). Decode by scanning ground positions \(k=n,\dots,1\) with a current unconsumed prefix endpoint \(q\) starting at \(m\). For each interval whose right end is \(k\), record a floor at the index immediately before the \(d_F\)-th zero from the right in the current prefix through \(q\), or at 0 if there are fewer. Keep a floor active through the interval's left endpoint. At position \(k\), consume the last available symbol if \(q\) exceeds all current floors (including 0); otherwise fill with a 1 without consumption. Accept exactly if all input symbols are consumed. A recorded floor never exceeds current \(q\) while active. Each interval's capacity is respected, since its active floor forbids consuming more than its last \(d_F\) zeros. An accepted decoded word has exactly \(K\) zeros and is a basis complement. We may discard redundant proper quotas with \(d_F\ge K\) or \(d_F\ge|F|\); simplicity gives \(d_F\ge2\) for any remaining nonsingleton. For the run lemma alone, positive, not necessarily \(\ge2\), capacities suffice as long as the matroid is loopless.

To see the decoder recovers an encoded word, at step \(k\) suppose that positions to its right have been recovered. Each active floor was recorded when its interval's right end was reached, and so with the actual original prefix up to its right end. A tight interval's original core substring begins precisely at its first zero because all earlier 1's within it are active regardless of other intervals. Its recorded floor is the original core index immediately before that first zero. A loose interval records a floor before its left end (its \(d_F\)-th zero, if present, lies outside to the left). If the original position was a zero or passive 1, its core symbol is above every such floor and is consumed. If it was an active 1, some tight interval containing it has no preceding zero; within that interval nothing before the first zero emitted a symbol, so the current endpoint equals the floor of that interval. It fills instead. This gives injection by induction.

Conversely if the decode accepts, any tight decoded interval consumed exactly \(d_F\) zeros. Its floor means it must then consume the \(d_F\)-th zero from the right (through its original recorded endpoint) and nothing before that zero; so in this interval the consumed code begins with 0. Every consumed 1 is therefore passive in every tight interval containing it. For a filled 1 at a positive floor, an active interval with this floor has already consumed all of its recorded suffix to the right of the filled position and cannot consume more to the left. That suffix contains exactly \(d_F\) zeros. Thus the interval is tight and has no earlier zero at that filled position, making it active. At floor 0 no earlier core symbol remains at all, giving the same result from the root. Hence acceptance characterizes the encoded core words.

## 2. Downward closure

Deleting any one symbol 1 induces the nondecreasing, 1-Lipschitz map \(f\) of old to new prefix indices. The zero-cutoff floor function commutes with \(f\) (zero positions are unchanged except for indexing, and \(f(s-1)=f(s)-1\) at any zero position \(s\)). The floor function is nondecreasing in the available prefix endpoint. Check the two decoders side by side. If the new endpoint is at most \(f(q)\), then newly recorded floors and hence every active new floor are at most \(f\) of their counterpart. The next endpoint is the maximum of \((q-1)_+\) and the active floors, and \((f(q)-1)_+\le f((q-1)_+)\). Their update therefore maintains the same bound. Original acceptance forces new acceptance. This proves divisibility closure.

## 3. Purity by crossing uncrossing

If \(b\) is an active 1, intersect all tight intervals containing \(b\), calling the intersection \(I\). It contains a zero: the loopless \(N\) permits some exchange of its basis \(C\) to introduce \(b\), and every such exchange must remove a zero in \(I\). The first such zero \(z\) is after \(b\), and between them there are no zeros. Swap \(b,z\), a valid basis exchange. Fix a tight interval \(F\ni b\) with left endpoint equal to the left endpoint of \(I\). It contains \(z\), remains tight, and originally had no zero before \(z\) between its left endpoint and \(z\).

Consider any newly tight interval \(G\). It contains \(b\) but not \(z\), and ends before \(z\). If \(G\) starts at or after \(F\)'s left endpoint, all its positions precede \(z\) inside \(F\), where old 1's were active already. If \(G\) starts before \(F\), the union \(F\cup G\) starts at \(G\)'s left endpoint and only extends \(G\) to the right. Both sets \(F,G\) are tight for the **new** zero basis with respect to actual matroid rank: a reached quota must equal its set's rank, as the quota bounds every basis and there is a basis reaching it. Rank submodularity and additivity of intersection counts give tightness of \(F\cup G\). It contains \(b,z\), so its count, and hence tightness, is unchanged from the old basis. Any old 1 lacking a preceding zero in new \(G\) lacked one in old \(G\) (the only change inside \(G\) adds \(b\)), and hence in old \(F\cup G\). No earlier exchange outside that rank-tight union was possible. Therefore it was active already. This handles all crossing newly tight intervals.

Old tight intervals either keep their zeros, lose tightness, or move the zero \(z\) earlier to \(b\). Thus no formerly passive 1 becomes active. Such old passive symbols keep their run indices since no zero was between \(b,z\). The new 1 at \(z\) is passive: all now-tight intervals containing it also contain \(b\) (those excluding \(b\) lost a zero), and \(b\) is now a preceding zero. The monomial strictly grows. Iterate until every 1 is passive, of degree \(n-K\). The accepted monomials are pure. Note that the rank-tight union need not be a named quota; its tightness alone makes it an exchange obstruction, by matroid rank.

## 4. Deleting the anchored free tops

The exchange argument for pairwise nonadjacent free-base removals is elementary: if \(D=B-b+y\) is removed, its freeness ensures every other candidate \(B-b+y'\), \(y'\notin B\), is a basis, and these candidates are adjacent to \(D\) so retained. For exchange against one fixed remaining base, if only one choice of \(y'\) is present, that remaining base is the desired candidate. Thus the relaxation inverse really produces a matroid, and the same applies to complements. Any proper subset of a removed basis still extends to some adjacent retained basis, so only the top h-entry decreases, by \(|\mathcal C|\).

Every proper nonredundant quota is loose on a free base: if tight there are \(y\in F\setminus C\) and \(z\in C\setminus F\) (since \(d_F<|F|,K\)); swapping violates it. Thus a removed raw complement word has all 1's passive, because it begins with the common zero at \(e\). Remove its top monomial. For any divisor obtained by deleting one factor \(x_i\), find a distinct adjacent replacement:
* If \(i>1\), move zero \(i\) right one position over the following 1, giving \(x_{i-1}\) times that divisor. Freeness gives a legal basis. A newly tight proper interval contains the new position, not the old position directly to its left, and so begins with the new zero. Therefore the altered raw word is still completely passive.
* If \(i=1\), move zero 2 left one position over the preceding 1, giving \(x_2\) times that divisor. Zero 1 stays at \(e\). A newly tight proper interval excludes the old second zero and ends before it, but by simplicity needs capacity at least 2 if nonsingleton. It therefore already contains a prior zero, which can only be \(e\); it begins with zero. Singleton quotas cannot make a 1 active. Again the altered raw word is top.

The adjacent replacement is not removed. Hence every proper divisor of every removed monomial remains under a top. The lower degrees are exactly unchanged and the remaining order ideal is pure, proving the theorem.

## 5. Non-laminar witness plus exact priority boundaries

Let \(H=\{9,10,11,12,13\}\) in the zero-based order \(0,\dots,13\). Take rank 5 with interval caps 2 on \(\{9,10,11\}\) and \(\{11,12,13\}\), cap 3 on \(H\), and no additional constraints except the root. This is the truncation to rank 5 of the sum of a rank-3 two-line plane (three points on each of two different lines, sharing their intersection point) and the free matroid on the first nine points; this description proves the constraints define a matroid. Indeed in the plane the only dependent triples are the two lines. Call the first point \(e=0\) and partition the next eight points into pairs \(A,B,C,D\). Tighten \(e\) plus each of their five pair-unions except \(CD\), as in the 13-point laminar witness. They are free, pairwise nonadjacent, and anchored. The two size-three crossing circuits are unchanged and contain their own rank-2 flats; any quota enforcing one of those circuits in a laminar presentation must contain its whole triple with capacity 2 (simple, and other points with two of that triple give independent triples). Thus the two triple quotas would be crossing, impossible. Any matroid that could serve as a pre-tightening base in a different free-base representation of \(N'\) has the same independent triples (only rank-five bases change), so no laminar start works for this witness. The minor \(N'/e|_{A\cup B\cup C\cup D}\) is Vámos, nonrepresentable by Ingleton \(15<16\). Thus this is a genuine strict scope extension, not an alternative presentation of the laminar case.

**Explicit comparison to Davis.** In either witness, \(H\) and one of the new circuit-hyperplanes are disjoint proper cyclic flats of \(N'\) (for the 13-point witness \(|H|=4\), rank 2; for the 14-point witness \(|H|=5\), rank 3). Their complements are proper cyclic flats of the investigated dual. A strict half-weight solution on the latter would give weight \(>1/2\) to each of the two disjoint sets, impossible. Cogirth is 3. The rank, ground-set sizes are \((8,13)\), \((9,14)\), respectively, so Davis's small-flat test \(2r(n-c-r+1)<n\) fails, as does the subset version \(2r|S\cap H'|<|S|\) since \(2r>n\) and some hyperplane contains an element of any nonempty \(S\). The uniform large-cogirth test fails. For the flat/laminar-contraction versions, even the weakest weighted threshold calls for every hyperplane inside a rank-\(a\) restriction to carry \(<1/r\). The \(a-1\) heaviest weights jointly lie in a hyperplane, so this needs \(|F|>r(a-1)\), impossible at \(a\ge3\). At rank 2 every flat has size 2: in the 13-point witness every \(\le6\)-subset is independent in the dual, and in the 14-point witness every \(\le7\)-subset is. Verify by extending their complements in \(N'\) to a 5-subset: with at least three outside \(H\) use 2 inside +3 outside, or 1 inside +4 outside if only one is present, or 5 outside avoiding \(e\) if none; with two outside \(H\) in the latter witness all \(H\) is present and has an independent triple. In none of these cases is a removed basis required. Finally restriction cogirth is at most the entire ground-set size and fails all cited quantitative high-cogirth-on-flat thresholds. See [small-flats/cogirth](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/cogirth/), [half-weight including weaker flat hypotheses](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/half/), and [laminar contractions](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/laminar/). This discriminates the conditions, not the broad concepts.

Before tightening, this interval-capacity class is already a set of positroids: use consecutive-ones total unimodularity of the capacity matrix with fixed total and \(0\le x_e\le1\), and [Ardila–Rincón–Williams, Proposition 5.7](https://people.math.harvard.edu/~williams/papers/positroid-ncpartitions.pdf#page=13), then dualize. [He–Lai–Oh](https://doi.org/10.1016/j.ejc.2023.103684) prove the resulting independence h-vectors pure. The explicit run-deletion proof is used beyond this priority boundary, and the examples are outside representable classes. The known condition relating free bases to circuit-hyperplane tightening is not a novelty claim. A targeted search for Stanley + free bases/tightening/relaxation found no exact prior of this anchored result; priority remains provisional. No claims beyond these sufficient conditions.

## 6. Standalone finite reproduction

The following exact enumerator checks the old basis-code injectivity, both new h-polynomials, divisor closure and extension of each non-top monomial. It is a check of the fixtures, not a substitute for §§1–4.

```python
from collections import Counter
from itertools import combinations
from math import comb

def bits(word, E, quotas):
    # word records omitted (=0) positions as a set; bit is 1 iff selected.
    tight = [F for F,d in quotas if len(F & word) == d]
    run, prev = [], None
    for x in range(E):
        if x in word:
            prev = x
            run.append(0)
        elif prev is not None and all(x not in F or prev in F for F in tight):
            run[-1] += 1
    return tuple(run)

def check(hsize, internal, want_h):
    E = 9+hsize
    K = 5
    quotas = [(set(range(E)), K)] + [(set(points),d) for points,d in internal]
    pairs = [set((1+2*j, 2+2*j)) for j in range(4)]
    banned = {frozenset({0}|pairs[i]|pairs[j]) for i,j in combinations(range(4),2) if (i,j)!=(2,3)}
    old = [frozenset(C) for C in combinations(range(E), K)
           if all(len(set(C)&B)<=d for B,d in quotas)]
    assert banned <= set(old)
    all_run = {C: bits(C,E,quotas) for C in old}
    assert len(set(all_run.values())) == len(old)
    remaining = [C for C in old if C not in banned]
    mons = {all_run[C] for C in remaining}
    r = E-K
    for mon in mons:
        for j,x in enumerate(mon):
            if x:
                a=list(mon); a[j]-=1; assert tuple(a) in mons
        if sum(mon)<r:
            assert any(tuple(x+(i==j) for i,x in enumerate(mon)) in mons for j in range(K))
    independent=set()
    for C in remaining:
        B = ((1<<E)-1)^sum(1<<x for x in C)
        s=B
        while True:
            independent.add(s)
            if not s: break
            s = (s-1)&B
    f=Counter(s.bit_count() for s in independent)
    h=tuple(sum(f[j]*(-1)**(i-j)*comb(r-j,i-j) for j in range(i+1)) for i in range(r+1))
    g=Counter(map(sum,mons))
    assert tuple(g[i] for i in range(r+1))==h
    if want_h is not None: assert h==want_h
    return len(old),len(remaining),h

assert check(4, [(range(9,13),2)], (1,5,15,35,70,126,210,294,373))[:2] == (1134,1129)
assert check(5, [(range(9,12),2),(range(11,14),2),(range(9,14),3)],
             (1,5,15,35,70,126,210,330,486,601))[:2] == (1884,1879)
```
