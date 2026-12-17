# Asymmetric signed support beyond the side-product window

Work over \(\mathbb C\). A label is **double** for \(D\) if it occurs in both \(\mathrm{Sym}^2S^D\) and \(\Lambda^2S^D\). Write \(w(\lambda)=\lambda_1\), \(h(\lambda)=\ell(\lambda)\). This note uses the same cyclic markers as [the balanced companion](kronecker-signed-transversal.md), whose bare balanced range is already a consequence of prior numerical estimates. The **asymmetric** statements below go beyond that numerical range.

**Theorem.** Fix \(b\ge 1\). There is \(c_b>0\) such that, for all sufficiently large \(N\), if \(D=D'\vdash N\) has every equal-length row packet of multiplicity \(\le b\), and \(\lambda\vdash N\) is oriented with \(w=w(\lambda)\ge\sqrt N\), \(h=h(\lambda)\), and
\[
           w^2\max(w,h)\le c_b N^2,                 \tag{1}
\]
then **both** \(\lambda\) and \(\lambda'\) are double for \(D\). More generally, if \(b=N^{o(1)}\), every target with \(w\ge\sqrt N\) and \(w^2\max(w,h)\le N^{2-\eta}\) for fixed \(\eta>0\) is double in both orientations eventually. In particular when both target sides are at least \(\sqrt N\) the smaller side may appear as \(w\) in (1). Section 4 gives explicit nonsymmetric high-Durfee labels of width \(\Theta(N^{3/5})\), height \(\Theta(N^{3/4})\), and linear exterior mass on both sides, outside the earlier numerical windows compared in §3.

The proof has two parts. The outer marks transfer any ordinary constituent in the marked cyclic span to both signs of its transpose. To obtain both original orientations uniformly, a full three-column rectangle inside a finite low band supplies a double seed; an antitone pairing on the complement localizes that seed without spoiling a single strict cut. The seed construction works for **every** bounded/subpower-step source, not only sources with an isolated run of equal lengths.

## 1. Orientation-sensitive marked construction

Retain \(M=\lceil\sqrt{2bN}\rceil\), bottom cutoff \(L=32b^3\), largest source row \(W\) and its multiplicity \(k>0\), as in [the balanced companion, §§2–3](kronecker-signed-transversal.md#2-a-two-column-marker-obstruction). Instead of a fixed \(q\sim M^{1/3}\), use any integer \(q\ge \max(64,b+1)\) with \(27q^3\le M\), and group all rows above the finitely many low bands into strict-drop bands of heights in \([q,3q]\). This is possible for all sufficiently large \(N\) in the stated scopes: \(W\ge \sqrt N\), the finitely many low bands have \(O(b^4)\) rows, and \(q\le M^{1/3}/3\). Greedily group at least \(q\) rows, retaining ties, and append an undersized terminal band to the preceding band. The source gap bound \(\le b\) follows from self-conjugacy, so each resulting band's spread is at most \(b\) times its height.

Make the same marks: reverse the column-index-sorted sites of the bottom band, use within-row reflection on ordinary rows, and use the anti shift \(j\mapsto W-j\) for \(j<W\), \(W\mapsto W\), in the maximal-length rows. The bottom band has at most \(b^2L\) low-column sites (columns \(1,\ldots,k\)) versus area at least \(L^2/(8b)\), so reversed matching gives no simultaneous low sites. In the ordinary reflected rows of length \(>L>2k\) and in the anti-shifted maximal rows, no low-low pair occurs; §2 separately verifies this for the new seed band. The two fillings therefore have identical last columns and disjoint unions of their first \(k\) columns. At the top band's lower boundary the pair sums \(W,2W\) of modified rows are at least the usual minimum (shortest length in that top band \(+1\)), since \(q>b\) forces at least two lengths in the top band. Elsewhere the usual strict-drop pair-sum separation applies.

Let \(J^2=1\) be the unitary sign intertwiner on \(S^D\), \(E=J\otimes J\), and \(F\) flip. With a single involutive pairing the marked cyclic module is \(F\)-stable; with the seed in §2 we use the \(F\)-stable sum \(\mathcal C\) of allowed cyclic modules. In either version \(\mathcal C\perp E\mathcal C\). The key proof (valid for mixed coefficients between **any** two pairs with these same marker properties) is as follows. A nonzero inner product of a column-polytabloid with the sign-twisted translate of a second one requires the two systems of column sets to meet pairwise at most once, since a common transposition acts with opposite signs. The zero-one incidence with both margins \(D\) is then the Ferrers matrix, forced by the equality of each prefix row sum with \(\sum_j\min(l,D_j)\). If both tensor factors give nonzero inner products, the common last-column set in the source pair (of size \(k\)) must map entirely into the intersection of the first \(k\) columns of the destination pair, empty by the mark. Thus all mixed coefficients vanish. The two projections \((1\pm E)/2\) are injective on \(\mathcal C\); \(J\otimes1\) changes the label to its transpose, preserves the flip sign on the \(E=+1\) lane and reverses it on the \(E=-1\) lane. Hence ordinary occurrence of \(\lambda'\) in the marked \(\mathcal C\) gives both flip signs of \(\lambda\) in the full square.

**Factor sizes and the asymmetric box test.** The equivariant row-word projection onto terms with the same band sets in both layers gives the outer induction of local cyclic modules, by strict separation of pair sums. For each initial band union, surviving column shuffles preserve the sum of the labels' two original column indices there; among sets of its cardinality that initial union uniquely maximizes the sum. Thus the shuffles stay inside their original bands, and distinct translates with differing ordered band sets have disjoint support. The projection commutes with \(F\) as well as the diagonal group action.

By the [full-column determinant estimate, Horn companion §2](kronecker-horn.md#2-narrow-cyclic-constituents), each band of \(a\in[q,3q]\) rows and spread \(\Delta\le ba\), with \(a^3\le M\), supplies an ordinary type of height \(\le a^2\) and width \(\le\lceil64 M/a\rceil+2a\Delta\). The estimate does not require the pairings to be literal reflection: all but \(2a\Delta\) positions belong to full determinant columns in both layers. On common full positions the symmetric-projector sum is bounded by the geometric mean of the aligned layer sums, using Cauchy–Schwarz. Determinant contractions of \(r\) slots against a unit paired letter have squared norm at most \(a^{-r}/\binom ar\), which cancels the support choice inside each column when averaging over paired letters. This gives a type of width \(<\lceil64M/a\rceil\) on the good positions; ordinary branching adds at most the bad-position count, and Schur–Weyl bounds height by the paired-letter dimension \(a^2\). The finite bottom band has area \(\le bL(L+1)/2\), so any type there has both sides bounded by that quantity. Let \(S\) bound the areas of the other finite bands from §2 as well (there \(S=O(b^7)\)). Choose
\[
 A=\max(9q^2,S),\qquad B=\max((65+2b)M/q,S).
\]
These dominate the height and width bounds: \(2a\Delta\le18bq^2\le 2bM/q\), and a ceiling is absorbed because \(M/q\ge1\). The sizes of the chosen types sum to \(N\), so the [many-factor Horn box criterion](kronecker-horn.md#1-a-many-factor-littlewoodrichardson-box-criterion) gives \(\lambda'\) in their induction, and hence in \(\mathcal C\), whenever
\[
                  3A h(\lambda)+2B w(\lambda)\le N.     \tag{2}
\]
Note the orientation: the target of Horn is \(\lambda'\) with width \(h(\lambda)\) and height \(w(\lambda)\), after which the marker's sign-twist supplies both signs on the actual \(\lambda\).

For (1), choose \(q=\lceil Qw/\sqrt N\rceil\), where \(Q\) is a sufficiently large constant depending on \(b,S\). Since \(w\ge\sqrt N\), \(q\) exceeds the local lower bound and \(S\le9q^2\); \(q\le(Q+1)w/\sqrt N\). By \(w^3\le c_bN^2\), choosing \(c_b\) sufficiently small forces \(27q^3\le M\). In particular \((65+2b)M/q\ge S\) eventually. Since \(M=O_b(\sqrt N)\), choose \(Q\) so \(2Bw\le N/4\). Then \(3Ah\le27(Q+1)^2w^2h/N\le N/4\) by another fixed decrease of \(c_b\). For \(b=N^{o(1)}\), \(S=N^{o(1)}\) and \(M=N^{1/2+o(1)}\), so choose the analogous explicit \(Q=N^{o(1)}\) dominating \(\max(64,b+1,\sqrt S,8(65+2b)M/\sqrt N)\); the polynomial margin \(N^{-\eta}\) gives all the same tests. This proves ordinary occurrence of the chosen \(\lambda'\) in the marked module and proves the double assertion for its transpose \(\lambda\) by the marker injection. The next step obtains two signs in the marked module itself.

## 2. Automatic double seed with every strict projection intact

Keep \(L=32b^3\). Take
\[
     V=512b^2,\qquad U=L+2V,
\]
and isolate a single seed band of all row lengths in \([U,U+V]\). Treat any rows of lengths in \((L,U)\) as one finite band, with ordinary reflection. Group all rows of length \(>U+V\) in the \(q\)-bands of §1, leaving the old bottom band unchanged. The finitely many low bands have \(O(b^4)\) rows and area at most \(S=b(U+V)(U+V+1)/2=O(b^7)\). The outer top marker still works.

Let the seed band have \(a\) rows, smallest length \(s\), largest length \(u\), and mean length \(\bar d\). All endpoints below occur at spacing at most \(b\), since \(W>U+V+b\) eventually. There are at least \(V/(8b)\) distinct lengths in each of \([U,U+V/4]\) and \([U+3V/4,U+V]\): in an interval of length \(V/4\) there are at least \(V/(4b)-1\) such lengths. We have \(s\le U+b\), \(u\ge U+V-b\), and \(a\le b(V+1)\le 2bV\). Each row in the upper quarter lies at distance at least \(V/2\) from \(s\), and each in the lower quarter at distance at least \(V/2\) from \(u\). Hence \(\min(\bar d-s,u-\bar d)\ge V/(32b^2)=16\), and in particular \(a\ge3\).

Choose the odd integer \(d_0=2c+1\) closest to \(\bar d\) (either nearest if tied), so \(|d_0-\bar d|\le1\) and \(d_0\) is at least \(15\) from both endpoints. In both layers reserve the **same fixed label set** for the three columns \(I=[c,c+2]\), and allow arbitrary independent fillings of this entire rectangle \(a\times3\). All three columns, and their immediate neighbors \(c-1,c+3\), are full: \(s\ge U\ge V+6\), \(d_0\le u+1\le s+V+1\), hence \(c+3=(d_0+5)/2\le s\); also \(c-1>k\) because \(s\) is already much larger than \(2b\). On the remaining sites pair antitonically using the column-index-sorted complement list and its reverse, with a fixed tie ordering on both so the pairing is a label involution. This complement is the same diagram as the row-size list \((d_i-3)_i\) after compressing the missing columns.

Here is the strict-cut check on **all** allowed central fillings. In compressed coordinates, the complement's antitone sums are in \([s-2,u-2]\), by comparison to compressed within-row reflection and adjacent exchanges of concordant assignments. If a pair straddles the removed interval, its actual sum is the compressed sum \(+3\), in \([s+1,u+1]\). The two sides of the complement have \(a(c-1)\) and \(\sum_i(d_i-c-2)\) sites. Their difference in absolute value is \(a|d_0-\bar d|\le a\). Thus every antitone pair falling on the left twice consists of two sites in the last left column \(c-1\) (at most the last \(a\) entries of that side are involved); similarly for a right-right pair both sites are in the first right column \(c+3\). Their actual sums \(d_0-3\) and \(d_0+5\) are in \([s+1,u+1]\). For arbitrary central pairings the actual sums are in \([d_0-1,d_0+3]\), again inside \([s+1,u+1]\). Since the cut neighbors have maximum length \(<s\) and minimum length \(>u\), all the strict projection tests remain valid. There are no low-low pairs: one side is beyond \(k\) in a straddling pair, and all same-side excess and central positions are beyond \(k\). The maximal last-column marker is not in this low band.

Use \(\mathcal C\) equal to the sum of the cyclic modules of all these allowed pairs of fillings. Every allowed pair has the markers, so the cross-pair argument in §1 gives \(\mathcal C\perp E\mathcal C\). It is \(F\)-stable: swap the two unrestricted central fillings and use the fixed pairing involutions to undo the swaps in the other bands and in the remaining columns of the seed band. The latter operation only permutes the constant complement labels and preserves the center. The row-word projection is \(S_N\times\langle F\rangle\)-equivariant and yields the induction of the tensor product of the fixed local cyclic modules and the allowed local seed-band span. Indeed at each ordered allocation of band label sets, only the within-band shuffles survive and the seed fillings vary independently of the other local modules. At different allocations the corresponding word supports are disjoint.

**Finite seed and its lift.** Put \(\mu=(3,3,1,1,1)\). Section 5 exactly checks its split multiplicities \((1,1)\) in the square of \(S^{(3,3,3)}\). For any \(a\ge3\), the central rectangle \((3^a)\) has doubly \(\eta_a=\mu+(3(a-3))\), where \(+\) is componentwise addition of partitions and a scalar in parentheses is a one-row partition. Indeed the transpose \((a,a,a)=(3,3,3)+(a-3,a-3,a-3)\) supplies this by the signed Cartan semigroup with a trivial symmetric type on the second factor. Transposing **both source labels** (never the target here) preserves the flip decomposition, because the two source sign twists cancel.

The seed band supplies doubly a single type \(\gamma=\eta_a+\xi\), where \(\xi\) is any one type of the **antitone complement's cyclic module** with either of its occurring flip signs. We justify membership in the **allowed span**, not merely in the ambient square. The paired row-letter realization of the local polytabloid of the seed band factors across the disjoint central and complement label sets: each column antisymmetrization acts wholly on one block. The central span is the entire pair Specht space for \((3^a)\), because its fillings vary unrestricted. The complement is the single pair of fillings for the compressed shape \((d_i-3)_i\), antitone as described, so its cyclic span is flip-stable (the pairing is an involution) and admits at least one type with a flip sign. Complement translates are obtained by permutations of the complement labels alone, so the concatenated central-and-complement module remains in the allowed span under the full diagonal group.

More formally, choose a nonzero highest-weight vector with each designated flip sign in the Schur–Weyl invariant model \(\mathrm{Sym}(A\otimes A\otimes B)\), where the two copies of \(A\) record source row letters, and \(B\) records output letters. Use the central type \(\eta_a\) for the first vector and the chosen type \(\xi\) for the complement's vector. Multiplication is symmetrized concatenation of the three alphabets and is nonzero in this polynomial ring. It adds the three highest weights and multiplies flip signs. Each coefficient of the product upon resolving the third alphabet is a sum of diagonal translates of allowed first-two concatenations, by the preceding antisymmetrization factorization. The resulting copies of \(S^\gamma\) of both flips are therefore in the allowed local seed-band span, as claimed. This is the same local-span safeguard as the [projected Cartan semigroup](kronecker-projected-semigroup.md), not a claim that arbitrary LR types survive an unrestricted cyclic projection.

In Horn induction choose this same \(\gamma\) in either flip sign and fix one flip sign of each chosen type in the other local modules (each is flip-stable, so some sign is present). The induced images have opposite flips and the same ordinary Horn support. Complete reducibility for \(S_N\times\langle F\rangle\) lifts both flip occurrences of \(\lambda'\) from the image to \(\mathcal C\). Already a single sign there yields double \(\lambda\) from the two complementary \(E\)-projections. Thus both orientations are double in the whole stated region.

## 3. Exact theorem scope and priority

[Nwabuisi's v1 Theorem 1.2 and analysis §§5.3,5.5](https://hexagonmath.org/pdf/2612.02414v1#page=37) already imply both signs for the numerical product window \(L_D^2 L_\lambda\ll N^{5/3}\), though his stated signed theorem also counts witnesses on the narrower exterior-area square. See the [priority correction in the balanced companion](kronecker-signed-transversal.md#6-primary-priority-correction-the-product-window-split-is-implicit-already) for the full check of \(g\ge e^{-O(N)}N^{N/3}\) and \(|s-a|\le e^{O(N)}N^{N/4}\). The present directed window is asymmetric and does not rely on that proof. The old Horn companion's asymmetric positivity is ordinary, and cannot transfer the target conjugation through the flip. The exact new ingredient here is the orientation-sensitive marked cyclic quotient together with the automatic double rectangular seed internal to its strict-band span.

The high-probability signed theorem for uniform self-conjugates and the all-degree existential Bessenrodt–Bowman result do not give all these specified sources. The targeted source comparison did not locate the marked asymmetric signed region. This is provisional priority on that region, not a claim of full signed universality or of any new counting bound.

## 4. Explicit genuinely two-sided high-Durfee fixture

Take \(D\) the \(3\times3\) box dilation of the staircase of size parameter \(j\to\infty\), so \(N=9j(j+1)/2\), \(b=3\), \(\Gamma(D)=9j\), and \(L_D=3j\asymp\sqrt N\). Its rows have lengths \(3,6,\ldots,3j\), each with multiplicity three.

Take \(r=\lfloor4\sqrt N/5\rfloor\), \(a_h=\lfloor N^{2/5}\rfloor\), \(a_v=\lfloor N^{1/4}\rfloor\). Form \(\lambda\) from the \(r\times r\) square by distributing \(U=\lfloor(N-r^2)/3\rfloor\) boxes to the right in the first \(a_h\) rows, and \(V=N-r^2-U\) below in the first \(a_v\) columns, each distribution as equal as possible with the larger amounts first. For large \(N\), \(a_h,a_v<r\), so the arms are disjoint and define a partition. The two external areas \(U,V\) differ, so \(\lambda\ne\lambda'\); its Durfee size \(r\) exceeds the source Durfee size \((1/\sqrt2+o(1))\sqrt N\). One has
\[
 w(\lambda)\asymp N^{3/5},\quad
 h(\lambda)\asymp N^{3/4},\quad
 w(\lambda)^2h(\lambda)\asymp N^{39/20},\quad
 L_D^2 L_\lambda\asymp N^{7/4}.
\]
Thus (1) holds for every fixed positive \(c_3\) eventually, whereas the known product window fails by a factor of order \(N^{1/12}\). The \(N^{.51}\) square captures at most \(O(N^{.91}+N^{.76})=o(N)\) arm boxes, so the signed exterior-area guard also fails. The alternative Nwabuisi two-Plancherel-typical-input proof (§6, printed p. 50) imposes an actual input guard \((f^D)^2/N!\ge e^{-N^{2/3}}\), unavailable here: \(\rho_{3j}\subseteq D\subseteq\rho_{3j+2}\), and the hook-length calculation in [Horn companion §4](kronecker-horn.md#4-prior-scope-and-a-separation-of-sufficient-tests) gives \(\log[(f^D)^2/N!]=(2-\log 8)N+O(\sqrt N\log N)\). Earlier deterministic narrow, singleton-rich, and low-Durfee/short-column signed cases miss both orientations (each has \(r^2\) boxes in columns of height \(\ge r\), and at most one singleton column). The alternating-group scalar transfer only grants one of these orientations, not both. The theorem gives both signs on both actual labels of this family.

## 5. Standalone exact seed verifier (Python 3)

The character sum checks \(9!\,g=725760\) and \(9!\,\mathrm{tr}(F)=0\), using the ordinary and class-square traces, hence \((s,a)=(1,1)\). No choice or sampling is involved.

~~~python
from functools import lru_cache
from collections import Counter
from math import factorial, prod

def partitions(n, cap):
    if not n:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for p in partitions(n-k, k):
            yield (k,) + p

@lru_cache(None)
def char(p, c):
    if not c:
        return int(not p)
    ell, r = len(p), c[0]
    beta = tuple(p[i] + ell-i-1 for i in range(ell))
    ans = 0
    for i, x in enumerate(beta):
        y = x-r
        if y >= 0 and y not in beta:
            bb = sorted(beta[:i] + (y,) + beta[i+1:], reverse=True)
            q = tuple(b-ell+j+1 for j, b in enumerate(bb) if b-ell+j+1 > 0)
            ans += (-1)**sum(y < b < x for b in beta) * char(q, c[1:])
    return ans

D, mu = (3,3,3), (3,3,1,1,1)
fac = factorial(9)
g = tr = 0
for c in partitions(9,9):
    z = prod(k**m*factorial(m) for k,m in Counter(c).items())
    square = tuple(sorted((j for k in c for j in
                 ((k,) if k%2 else (k//2,k//2))), reverse=True))
    g += (fac//z)*char(D,c)**2*char(mu,c)
    tr += (fac//z)*char(D,square)*char(mu,c)
assert (g,tr) == (725760,0)
print(g,tr,fac,(g+tr)//(2*fac),(g-tr)//(2*fac))
~~~
