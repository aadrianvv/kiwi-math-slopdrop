# Elementary evaluation of the zero-excess part of the actual-core coefficient

**Companion.** In the [actual-core expectation expansion](linial-meshulam-core-surplus-actual-expansion.md), the types with \(v-f=d\) have a closed signed tree generating function. Their full contribution to the \(n^{d-1}\) coefficient can be evaluated by elementary functions of the small fixed point and derivative moments, leaving only the explicitly convergent types with \(v-f=d-1\) as a series. In particular the leading coefficient can be identified without the d2/d3 core-rank correction. The same high-density expansion proof consequently works in every fixed \(d\ge2\) where its explicit rate bound holds and the signed small-tree sums below converge, for example \(c\ge10(d+1)\log(d+1)\) (and the old \(d=2,3,\ c\ge30\) range). No improved density near onset, extra terms, or fluctuation claim.

## 1. Tree types and their exact Möbius sign

Use notation of the actual-core surplus expansion. If \(v-f=d\) for a connected allowed type \((U,F)\), a rooted alternating discovery tree uses every top and introduces a fresh vertex at every step: \(v\le d+t\le d+f\), so equality forces both. A new top then has only its parent row old, because every other facet contains its new vertex. Thus the **entire** incidence of \(U,F\) is a tree. Conversely any such distinct-label joint tree with at least two selected rows per top is a leading allowed type. Starting with a root row, include its \(d\) vertices. Every child top introduces one original label, and its \(a\ge1\) child rows are an arbitrary nonempty subset of its \(d\) other facets. Earlier incidence cannot change under this introduction, because every newly born row includes that fresh label. The same description from a root top applies with its \(d+1\) initially chosen labels.

For a fixed incidence tree write \(k_\sigma\ge2\) for the degree of its top node \(\sigma\), and \(\omega=\prod_{\sigma\in F}(-1)^{k_\sigma-2}\). We claim its Boolean Möbius coefficient \(\varphi(U,F)\) is exactly \(\omega\). For \(W\subseteq U\), membership of a row in the largest allowed subset of \(W\), ignoring the designated parent top, obeys the rooted Boolean recursion: the row itself must lie in \(W\), and at each child top at least one of its other row children must be feasible in that child's independent subtree. This follows by composing relative closed forests; they all peel when tops have at least two selected rows. Conversely any relative allowed subset containing the root splits into such feasible children. Expand in the Boolean row variables \(1_{r\in W}\). Because branches in this incidence tree are disjoint, this recursion gives a multilinear polynomial. A child top OR of \(k_\sigma-1\) subtree indicators has full monomial coefficient \((-1)^{k_\sigma-2}\), in addition to the coefficients of its child polynomials. Thus the full-row monomial coefficient for membership of any one chosen root row is \(\omega\).

For a chosen top \(\sigma\), its touching the largest allowed subset of \(W\) is exactly the event that at least two of its \(k_\sigma\) rooted row messages, each ignoring \(\sigma\), are feasible. Any two can be glued through \(\sigma\), and closure forbids exactly one. The polynomial for this event has coefficient \((k_\sigma-1)(-1)^{k_\sigma}\) on the product of all its input indicators, by subtracting the zero and exact-one indicator polynomials from 1. Other top-node full coefficients multiply as before. Thus the full-row monomial coefficient of the touching event is \((k_\sigma-1)\omega\). The rank functional is the sum of membership indicators of rows less the sum of touching indicators of tops. Its full-row monomial coefficient is the Boolean Möbius coefficient, and equals
\[
           \omega\left(s-\sum_{\sigma\in F}(k_\sigma-1)\right)=\omega
\]
since the incidence tree has \(s+f-1\) edges. This proves the claimed sign, not just an upper estimate.

## 2. Signed dissymmetry identifies the leading term

Give each row an auxiliary weight \(q\) and each top weight \(c\), apart from its sign. Let \(D(q,c)=\sum_{v-f=d}\varphi(\mathcal I)c^fq^s/A(\mathcal I)\) over the unrooted leading types. A rooted row tree with its \(d\) initial labels pinned has signed tree series \(T=T(q,c)\) satisfying
\[
 T=q\exp\!\left[c\sum_{a=1}^d\binom da(-1)^{a-1}T^a\right]
             =q\exp[c(1-(1-T)^d)].                             \tag{1}
\]
As usual the unordered distinct top children divide by the factorial of their number. The same normalization follows by counting labeled trees on each finite size, pinning the designated root labels in order and removing the \(d!\) redundant root label orders. After \(q=e^{-c}\) and in the high-density ranges stated above, the absolute rooted tree series is bounded by the fixed supersolution \(2e^{-c}\) for its positive recursion \(q\exp[c((1+T)^d-1)]\); this remains true on a neighborhood of those parameters. There the polynomial derivative is less than one by the same small bound. Thus the signed solution is the small real solution \(t\) at \(q=e^{-c}\), and all differentiations below are legitimate under absolute convergence.

Put \(X=1-T,\ L=c[X^{d+1}-1+(d+1)T]/(d+1)!\). The three rooted counts are:
* distinguished row: \(T/d!\);
* distinguished top: \(L\), since a root top chooses \(k\ge2\) rooted row subtrees, sign \((-1)^{k-2}\), on its \(d+1\) initial labels;
* distinguished incidence (a top and one of its selected rows): \(cT(1-X^d)/d!\), giving the same top polynomial with a specified row in it.

Incidence-tree Euler identity \(s+f-(s+f-1)=1\) gives
\[
 D(q,c)=\frac{T+cT X^d+\tfrac c{d+1}(X^{d+1}-1)}{d!}.          \tag{2}
\]
Combining \(q=e^{-c}\) with the ambient leading term \([c/(d+1)-1]/d!\) gives precisely
\[
                \frac{cX^{d+1}/(d+1)+ct X^d-X}{d!}
\]
at the smaller root, with no imported homology/cohomology input. Thus the high-density expected-core theorem itself extends to any fixed \(d\ge2\) satisfying its absolute-rate criterion and this small-root check. For the explicit universal range \(c\ge10(d+1)\log(d+1)\), both hold: \((1+1/(d-1))^d\le2e\) makes the actual-core rate at most \(40e^2/(d+1)^7<1\) at the displayed lower endpoint, decreasing thereafter. The small-root bound follows from \(c[(1+2e^{-c})^d-1]<\log2\) and its differentiated strict contraction, immediate there from \(c d e^{-c}\ll1\). That \(c>c_d\) follows already from \(c_d\le d+1\) (the dimension-of-boundary bound on all possible rows and the sampled top count). The previous d2,d3 high range is likewise well inside the small-root branch.

## 3. Closed form for the leading-tree contribution at the next order

Use \(q=e^{-c}\) in the final formulas, but differentiate \(D(q,c)\) keeping \(q\) fixed. Write \(t=T\), \(x=1-t\), \(z=c t x^{d-1}\), and denote the weighted sum over leading types of \(W(\mathcal I;c)=\varphi c^f e^{-cs}/A\) by evaluation against this tree series. Marking one row or top gives
\[
 \sum W s=\frac{t}{d!},\qquad \sum W f=L,\qquad
 \sum W f(f-1)=L_2:=\frac{c^2 t(1-x^d)^2}{d!(1-dz)}.           \tag{3}
\]
Indeed the second moment counts two distinguished ordered distinct tops and equals \(c^2\partial_c^2 D=c\,\partial_c L-L\). Differentiate (1) at fixed \(q\): \(T_c=T(1-X^d)/(1-dcT X^{d-1})\); this and \(L_T=c(1-X^d)/d!\) give (3).

Let \(A_{\rm ov}=\sum_{\tau}(k_\tau-1)\) over all potential old-label tops touching \(U\), with \(k_\tau=|\{\text{rows in }U\text{ contained in }\tau\}|\). Then \(a=-d s-f-A_{\rm ov}\), by counting the total \(s(v-d)\) old-label incidences before collapsing duplicates. A nonprescribed top can use at most two of the rows: if it contained at least three, at least two contain its latest-introduced label, and both rows with that label (with none later) must have been born at that label's introducing top; these two rows determine that prescribed top, a contradiction. Consequently
\[
 A_{\rm ov}=\sum_{\text{ridges }R}\binom{\deg_U(R)}2
       -\sum_{\sigma\in F}\left(\binom{k_\sigma}2-(k_\sigma-1)\right).
\]
The second weighted sum is the distinguished-top polynomial with the displayed factor. For the first, the rows containing a fixed ridge of size \(d-1\) form a connected subtree using the tops that contain two such rows. This follows by their introduction chronology: a new row containing an already present ridge must attach through a parent containing that ridge, and if the newly introduced vertex belongs to the ridge at most two such rows first appear together at that top. A top can meet at most two rows extending the same fixed ridge. Thus an unordered pair of such rows is half the count of an oriented positive-length path keeping the ridge. Choose the root row and one of its \(d\) ridges. At each step the distinguished child that keeps the ridge is the unique other facet of the top containing that ridge; arbitrary other selected children sum to the signed weight \(c(1-T)^{d-1}\). The child subtree contributes a factor \(T\), so each distinguished step has net \(z\); the root contributes \(T/d!\). Distinguishing an outgoing top in the unordered top collection simply appends its marked weight to the exponential series for the ordinary siblings, avoiding any factorial overcount. Summing path lengths gives the first term of
\[
 A_*:=\sum W A_{\rm ov}
 = \frac{d}{2d!}\frac{t z}{1-z}
   -\frac{c}{(d+1)!}\sum_{k=2}^{d+1}
           \binom{d+1}{k}(-1)^{k-2}
            \left(\binom{k}{2}-(k-1)\right)t^k .                 \tag{4}
\]

Finally \(v=d+f\) for these types, and the per-type first expansion factor is
\(B=-\binom{v}{2}-c a-c^2s/2\). Their contribution to the \(n^{d-1}\) coefficient of the actual-core expectation is therefore
\[
      \sum_{e=d}W B
        =-\binom d2 D+(c-d)L-\tfrac12 L_2+c A_*
                                     +(cd-\tfrac12 c^2)\frac{t}{d!}.          \tag{5}
\]
Add the ambient coefficient \((d-1-c)/(2(d-1)!)\) and the original absolutely convergent direct sum over \(v-f=d-1\) to obtain the total coefficient. Formula (5) only simplifies the leading-tree part of that series; it does not replace the non-tree excess list by a closed-form expression.