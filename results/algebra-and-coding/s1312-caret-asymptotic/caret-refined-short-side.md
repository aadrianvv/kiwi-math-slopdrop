# Both signs in the short-side range of caret squares

Write \(n=3k^2\) and
\[
 \gamma_k=(3k-1,3k-3,\ldots,k+1,k,(k-1)^2,\ldots,1^2).
\]
Here repeated row lengths are indicated by exponents. This is the self-conjugate caret in [Pak–Panova–Vallejo, Conjecture 3.2](https://arxiv.org/abs/1304.0738). Define
\[
 B_h(k)=\left\lfloor\frac{3k^2-6}{55k/32+1}\right\rfloor,\qquad
 B_w(k)=\left\lfloor\frac{3k^2-12k-4}{55k/32+2}\right\rfloor .
\]

**Theorem.** For \(k\ge20\) and \(\lambda\vdash 3k^2\), if \(\ell(\lambda)\le B_h(k)\) or \(\lambda_1\le B_w(k)\), then \(S^\lambda\) occurs in both flip eigenspaces of the caret square, apart from the three universal symmetric-only targets \((n),(n-1,1),(n-2,2)\) and the sign target. In particular every \(\lambda\) with \(\min(\lambda_1,\ell(\lambda))\le B_w(k)\) is covered, as is **every nontrivial rectangular target in either orientation** for \(k\ge672\). These are independent height and width arguments; the signed support is not assumed to be invariant under transposing a target.

For the last assertion \(B_h(k)\ge B_w(k)\), and a rectangle has shorter side at most \(\sqrt3\,k\). The inequality
\[
 3k^2-12k-4\ge\sqrt3\,k(55k/32+2)
\]
holds at \(k=672\) by squaring positive sides. After division by \(k\) the left-minus-right difference is strictly increasing, since \(3-55\sqrt3/32>0\). The three exceptions occur on the symmetric side by [Bessenrodt–Bowman, Proposition 5.1 and Theorem 5.2](https://arxiv.org/abs/2202.03066), because the caret has more than one corner. Its sign multiplicity is one, with flip \((-1)^{(3k^2-k)/2}\) by their Theorem 6.1 and Durfee size \(k\).

## 1. Packing the ordinary factors

We use the strict row-cut projection and ordinary packet lemmas of the [caret rectangular proof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/algebra/caret-rectangular.md). In addition, the strict row-cut projection is flip-equivariant: the condition that the two top label sets match is symmetric between the layers; then the resulting flip is the product of the flips on the separated tensor factors. Thus a double type in one factor combines with ordinary types in the other factors to give a double type in the induction whenever the Littlewood–Richardson coefficient is positive.

Write \(k=2p+\epsilon\), where \(\epsilon=0,1\), and set \(d=\lceil p/8\rceil\). The top source pairs are
\[
 (s_i,s_i-2),\quad s_i=3k-1-4i,\quad 0\le i<p.
\]
There are singletons \(k\) and, if \(\epsilon=1\), \(k+1\), and duplicates \((j,j)\) for \(1\le j<k\). Let \(\pi\) exchange the first two consecutive blocks of \(d\) indices by translation, fixing later indices. The reference plan assigns the trigger \(j_i^0=p+1-\pi(i)\) to pair \(i\), then annexes any of \(2i+\epsilon,\,2i+1+\epsilon\) in \([p+2,k-1]\). A group with a trigger and its annexes supplies every output of height at most four, so for support it can be replaced by four balanced trivial factor sizes (Young's rule).

We need two modifications. In the **height** proof, keep all pairs and use triggers \(j_i^0+1\), annexing exactly the indicated labels in \([p+3,k-1]\); this leaves \(1,2\) out. In the **width** proof, leave the first two pairs independent, and for \(i\ge2\) use triggers \(j_i^0+3\), annexing the indicated labels in \([p+5,k-1]\); this leaves \(1,\ldots,4\) out. The two unused trigger labels in \([5,p+4]\) are separate duplicate groups, each contributing a trivial factor of size at most \(k+8\). The annex map is injective and covers the specified interval in both modifications.

Here is arithmetic for both plans. The trigger condition is \(3(j_i+2)\le s_i-2\). For the largest shift \(j_i=j_i^0+3\), the left side in its equivalent form \(3j_i+4i\le3k-9\) is at most \(4p+11\) for \(i\ge2d\), and at most \(3p+11+5d\) for \(i<2d\). Both are \(\le6p-9\) for \(p\ge10\) (use \(d\le(p+7)/8\) for \(p\ge11\), and check \(p=10\) directly). For the latter bound the second exchanged block contributes \(i+3d\le5d-1\); this slightly loosens the bound stated in the earlier ordinary article without affecting its conclusion. If a pair has no annexes in the reference plan, its reference max balanced size is
\[
 \left\lceil\frac{3k+p-1-4i-\pi(i)}2\right\rceil
 \le (3k+p-d)/2\le55k/32 .
\]
If it has annexes, then \(i\ge p/2\ge2d\) and its total annex label sum is at most \(4i+1+2\epsilon\). The reference max is at most \(\lceil(3k+p-i+2\epsilon)/2\rceil\le13k/8+3/2\le55k/32\) for \(k\ge20\). Shrinking an annex list cannot increase its demands. Thus the modified max sizes are at most \(55k/32+1\) for height and \(55k/32+2\) for width. The singleton and unused duplicate factors obey these bounds as well.

## 2. Short height: one six-letter signed packet

Let \(D=(2,2,1,1)\) be the strict bottom row block of the caret. In the reflection module \(W(D)\), type \((3,2,1)\) occurs in both signs by the exact six-letter check in §5. The remaining source, using the height plan of §1, supplies all output types of area \(n-6\) and height at most \(B_h(k)\). Indeed their first \(t\) rows sum to at least \(t(n-6)/B_h(k)\) up to their height, hence they dominate the balanced factor list of §1. If \(\lambda\) contains \((3,2,1)\), choose a target \(\beta\) with \(c^\lambda_{(3,2,1),\beta}>0\) by branching. It has height at most \(\ell(\lambda)\), since \(\beta\subseteq\lambda\) by symmetry of the LR coefficient. The signed strict cut now proves the claim. In this height range a target of width at most two is impossible: its area would be at most \(2B_h(k)<4k<3k^2\). Thus every nonhook of height at least three in this range has \(\lambda_1\ge3\), \(\lambda_2\ge2\), and contains \((3,2,1)\). All width-two targets are handled in §4.

For a two-row target \((n-j,j)\), \(j\ge3\), remove one copy of each of the source rows \(4,3,2,1\), as a row-union component \(\rho_4\). It supplies the double type \((7,3)\) when \(j=3,4\) and \((5,5)\) when \(j\ge5\), by the [refined staircase theorem](../s0047-bessenrodt-bowman-split-kronecker-squares/kronecker-refined-all.md). The componentwise target remainder is a partition of height at most two, and dominates the remaining source's equal-row packet list: its first row is at least \(n/2-5>3k-1\), and all packet sizes are at most \(3k-1\). These ordinary row packets follow from strict cuts and Young's rule. The sign-compatible row-union semigroup combines the factors. For a hook \((n-j,1^j)\) with \(j\ge2\) in the height range we have \(j<2k\). Choose \(4\le a\le k\) with \(N_a=a(a+1)/2\ge j+2\). The source contains \(\rho_a\) as a row-union component, and this supplies the double hook \((N_a-j,1^j)\) by the same refined theorem. The target remainder is a single row of size \(n-N_a\), supplied trivially by the remaining source. This treats all short-height exceptions to the six-letter argument without assuming a target conjugation rule.

## 3. A narrow projected two-path factor

For the width proof we work with column packets of the actual self-conjugate source and the [OpenAI projected separation lemma, Lemma 5.1](https://mathcommunity.github.io/oai-math-revised/papers/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf#page=16). A factor of column lengths \(q+2,q\), \(q\ge1\), already supplies the ordinary horizontal sums of any two height-at-most-four types of sizes
\[
 t_1=2\lceil q/2\rceil+1,\qquad t_2=2\lfloor q/2\rfloor+1
\]
when projected to outputs \([q,q+3]\). This narrow bound (not the general \([q,2q+3]\) interval) allows simultaneous separation of **all** the top pairs.

Here is a surviving word. Pair letters \(1,\dots,q\) occur twice in each layer, and \(q+1,q+2\) are the singleton letters. Split the pairs into two odd paths. If \(q\) is even, use odd first-layer labels and even second-layer labels in the first path, and the complementary parities in the second. If \(q\) is odd, use the odds in both layers in the longer path and the evens in both layers in the shorter. Along each path, from the first-layer singleton to the second-layer singleton, the first-layer pair labels decrease and the second-layer pair labels increase. Their minima are either 1 or 2. By direct pairing the internal outputs \(a+b-1\) are always \(q\) or \(q+2\); the endpoints with singleton labels in \(\{q+1,q+2\}\) lie in \([q+1,q+3]\). Assign the two singleton labels in opposite orders in the two layers (so a singleton path, when \(q=1\), has output 4). The two sign twists in [OpenAI, Lemma 5.2](https://mathcommunity.github.io/oai-math-revised/papers/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf#page=17) identify this coordinate line with the tensor product of its two odd-path alternating generators. Both paths have the full ordinary height-four support (their Lemma 4.5). In the sign-twisted dual, the position orbit of their product detects each horizontal sum by the common-basis product argument of the ordinary caret proof. The pair-output projection thus supplies it ordinarily. The labels \(t_1,t_2\) are exactly those in that proof for \(s=q+2\), so its trigger lemma applies unchanged.

For a pair of equal lengths \(j,j\), projection to constant output \(j\) supplies all even-row types of height at most four: choose the coordinate word in which the first-layer labels \(1,\ldots,j\) each occur twice and the second-layer letter there is \(j+1-a\) for first-layer letter \(a\). The two equal-letter block sets coincide. Its sign-twisted dual tensor is therefore the repeated symmetric form on the four-dimensional pair-letter space for source rows \((j,j)\), exactly the ordinary caret even-lemma generator. This gives both the trivial type and the even-row support needed for annexation. Single length \(u\) contributes its trivial type at output \(u\) as usual. The intervals for successive unequal pairs are disjoint because their values \(q=s_i-2\) differ by four; all those intervals lie above the singleton and duplicate outputs after the same ordered separation.

## 4. Short width: the twisted flip

Here we use the [twisted flip test for self-conjugate sources](../s0047-bessenrodt-bowman-split-kronecker-squares/kronecker-refined-hstz-large-explicit.md#2-a-twisted-flip-test). In this argument allocate ordinary support to \(\lambda'\) using its column heights \(h_i=\lambda_i\). If the bottom source packet consists of **all** original source columns of height at most \(a\), and the unrelated top packet is exactly the first \(a\) source columns, the test supplies both signs on the **desired target \(\lambda\)** whenever bottom output height exceeds top output height. It is an orthogonality test on a specified projected induction, not a transfer of an already signed type to its transpose. Local constituent choices can be lifted within fixed packet allocations by separation, and taking induction of the first \(a\) separately projected factors before testing preserves this lift.

First let \(10\le w=\lambda_1\le B_w(k)\). Take \(a=4\). The bottom packet uses the doubled lengths \(1,\ldots,4\), hence as a partition is \(\rho_4+\rho_4\). Project to outputs \([1,4]\); both cyclic staircase copies have ordinary sign and trivial support in that alphabet. By the [projected semigroup lemma](../s0047-bessenrodt-bowman-split-kronecker-squares/kronecker-projected-semigroup.md), their rowwise sum gives bottom type \((11,1^9)\), of area twenty and height ten. Place its height-ten column in the first target column, and its ten singleton columns in ten other distinct target columns. There are enough columns since \(\ell(\lambda)\ge n/w\). The first two unequal source pairs comprise the first four source columns. Use the narrow projected support of §3 on these top pairs, leaving each pair's two odd-path factors of height at most four separate for allocation. Each of the two assigned pair types has height at most four, so the top induced type will have at most eight rows, strictly below bottom height ten.

The total top area is \(12k-16\). Sort the remaining target column heights after the bottom reservation and put them alternately in two groups \(A,B\). Both groups have area at least \((n-20-w)/2\), by telescoping the differences in the sorted list, and every height is at most \(w\). Assign the first path of each top pair only to \(A\), the second only to \(B\). For this purpose replace each path type by four balanced colors of its area, each allowing at most one unit per column. Each group has eight colors whose maximum demand is at most \(\lceil(3k-1)/4\rceil\). For each \(1\le t\le8\le w\), its capacity truncated at \(t\) per column is at least \(t(n-20-w)/(2w)\), larger than the total largest \(t\) demands: indeed the width bound gives
\[
 (n-20-w)/(2w)\ge 55k/64+1/2+(12k-16)/(2w) \ge (3k+2)/4 .
\]
Integral bipartite Hall therefore assigns all these top colors. Since within each unequal pair the two assigned paths are on disjoint target columns, that pair's column list is the union of the two path lists, exactly a horizontal sum as in §3. They are genuine ordinary local types, with no arbitrary packet-rank assertion.

Next apply the width packing plan to all the middle factors. The top and bottom have already consumed \(12k+4\) units. The middle capacities total \(n-12k-4\), and all are still at most \(w\). Each remaining color may use any column, at most once. For a cut selecting \(t\le w\) colors, the sum of column capacities truncated at \(t\) is at least \(t(n-12k-4)/w\), no smaller than the sum of the \(t\) largest demands by \(w\le B_w(k)\). For \(t>w\) the full capacity is available. Hence integral Hall assigns the middle. By columnwise Littlewood–Richardson positivity (split each column by Pieri and add horizontally), the prescribed ordinary top, middle and bottom types induce to contain \(\lambda'\). Ordered separation and the twisted flip test now prove both signs on \(\lambda\).

For \(2\le w\le9\), use \(a=2\), with bottom \(C_2=\rho_2+\rho_2\) in the alphabet \([1,2]\). At \(w=2\) choose the bottom \((2,1)+(3)=(5,1)\) of height two, reserving a height-two column and four singleton columns. Use the first unequal source pair as one top trivial factor (the two paths can both be trivial), of height one. For \(w\ge3\), choose the bottom \((1^3)+(3)=(4,1,1)\) of height three, reserving its height-three column and three singleton columns. The first two source columns are each used as separate trivial factors, so the induced top height is at most two. The rest of the source can be grouped into equal-height constant-output packets, which supply trivial factors; each demand is at most \(6k-4\), allowing for the first large pair at \(w=2\). After the bottom reservation the remaining area is \(3k^2-6\). The same unrestricted Hall test works since \((3k^2-6)/9\ge6k-4\) for \(k\ge20\). This finishes the short-width proof, including hooks. Width one is the sign exception.

## 5. Replaying the six-letter packet

For the bottom shape \(D=(2,2,1,1)\) put \(u=e_p\otimes e_q\) in the row-tabloid model, with \(q\) the row reflection of \(p\). For the irreducible type \(\mu=(3,2,1)\) the central character projector gives nonzero signed components exactly when the corresponding integer
\[
 \sum_{g\in S_6} \chi^\mu(g)
   \big(\langle e_p,ge_p\rangle\langle e_q,ge_q\rangle
   \ \pm\ \langle e_p,ge_q\rangle\langle e_q,ge_p\rangle\big)
\]
is positive. The omitted normalizing factor is positive. The only nonzero character values needed are 16 on \(1^6\), 1 on \((5,1)\), and \(-2\) on each of \((3,3),(3,1,1,1)\), by Murnaghan–Nakayama. The class-aggregated ordinary and flip dot products respectively are \((2304,64),(4096,-11264),(640,7040),(-5760,640)\), giving \(25600,76800\). Here is a standalone enumeration of those signed products (the same projector family was used in the signed staircase work).

~~~python
from itertools import permutations, product
from math import prod
shape = (2,2,1,1)
cells = [(i,j) for i,a in enumerate(shape) for j in range(a)]
pos = {ij:t for t,ij in enumerate(cells)}
def sign(p):
    return (-1)**sum(p[i] > p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def tabloids(reflect):
    cols = [[pos[i,a-1-j if reflect else j] for i,a in enumerate(shape) if j<a]
            for j in range(shape[0])]
    out = {}
    for ps in product(*(list(permutations(range(len(c)))) for c in cols)):
        word = [None]*6
        for c,p in zip(cols,ps):
            for j,l in enumerate(p):
                word[c[l]] = j
        assert tuple(word) not in out
        out[tuple(word)] = prod(sign(p) for p in ps)
    return out
def cycle(g):
    seen = set(); lengths = []
    for i in range(6):
        if i not in seen:
            t=0
            while i not in seen:
                seen.add(i); t+=1; i=g[i]
            lengths.append(t)
    return tuple(sorted(lengths,reverse=True))
def inner(Q,g,R):
    return sum(s*Q.get(tuple(word[j] for j in g),0) for word,s in R.items())
p,q = tabloids(False),tabloids(True)
chi = {(1,1,1,1,1,1):16, (5,1):1, (3,3):-2, (3,1,1,1):-2}
G=F=0
for g in permutations(range(6)):
    c=chi.get(cycle(g),0)
    G += c*inner(p,g,p)*inner(q,g,q)
    F += c*inner(p,g,q)*inner(q,g,p)
assert (G+F, G-F) == (25600,76800)
~~~

## Prior scope

The [ordinary rectangular and short-side companion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/algebra/caret-rectangular.md) proves ordinary inclusion up to \(\lfloor96k/55\rfloor\) and all rectangles, without signs. [Li, §4.3](https://arxiv.org/abs/1811.10967) gives ordinary hooks and a conditional ordinary double-hook reduction. [Nwabuisi, Theorem 5.9](https://hexagonmath.org/pdf/2612.02414v1) gives both signs eventually in an exterior-area window, already including eventually the balanced rectangles of bounded aspect ratio. The uniform short-side theorem above additionally includes very eccentric nontrivial rectangles and long first-row or first-column types outside that window. It does not settle the full caret conjecture. The narrow pair-word construction and twisted rank test are required only for the width direction.

Exact replays also checked both arithmetic packing plans for all \(20\le k\le3000\) (5,962 parameter-plan pairs), the two narrow coordinate words for all \(1\le q\le1000\) (2,000 words), and the squared rectangular cutoff at \(k=672\). These replays merely check the written arithmetic and are not needed for the unbounded proof.
