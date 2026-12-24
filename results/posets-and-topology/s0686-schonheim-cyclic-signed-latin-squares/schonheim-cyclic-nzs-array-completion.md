# Schönheim's non-zero-sum array: exact completion criterion

## 1. Source and exact scope

J. Schönheim posed two questions in [BCC17.15 / DM357, editor P. J. Cameron's primary compilation, pp. 45–46](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=45); an [alternate copy on the editor's site](https://maths.qmul.ac.uk/~pjc/bcc/allprobs.pdf#page=45) has the same wording. The 17th conference was in 1999; [Cameron's bibliography](https://cameroncounts.github.io/web/publ/) records its problem section in *Discrete Mathematics* **231** (2001), 469–478. The primary compilation is the exact text checked here, rather than a separate scan of the journal section.

Work modulo \(2m+1\). A row of length \(m\) is \(m\)-NZS when every nonempty consecutive block has nonzero sum. The first question asks for an array whose row indexed by \(i\) takes the cyclic list beginning immediately after \(b_i\), omits \(b_i\), and appends \(c_i\). The \(c_i\)'s must be a permutation of \(b_1,\ldots,b_m\) up to individual sign changes. The preceding paragraph exhibits the setting of a zero-total signed permutation that is \((m-1)\)-NZS in its original order, but the displayed question does not explicitly attach that assumption to \(b\). With no hypothesis on \(b\), the assertion is false even for signed permutations: for \(m=4\), \(b=(1,2,3,4)\), the row omitting \(b_1\) already contains \(2+3+4=0\bmod9\) before a final entry can be chosen. The theorem below answers the natural zero-total reading affirmatively and gives the exact necessary and sufficient condition for any signed permutation. It does not address the separate fixed-sign-pattern question on p. 46.

## 2. A half-set boundary matching

**Lemma.** Let \(G\) be a finite abelian group of odd order \(2m+1\) and \(P\subset G\) have size \(m\). One can assign the \(m\) nonzero inverse pairs \(\{d,-d\}\) of \(G\) bijectively to the points of \(P\) so that at each point \(p\) at least one of the two assigned translates \(p+d,p-d\) lies outside \(P\). The outside destinations need not be distinct.

**Proof.** In the bipartite graph of inverse pairs and points of \(P\), join a pair to a point whenever one of the two translates exits \(P\). Suppose a set of \(s\) pairs has fewer than \(s\) neighboring points. Let \(A\subset P\) consist of the points not neighboring any of those pairs, and let \(D\) be the union of the \(s\) pairs and \(\{0\}\). Then
\[
 |A|+s>m,\qquad |D|=2s+1,\qquad D=-D,\qquad A+D\subset P .
\]
In particular \(A\ne\varnothing\). Write \(H=\operatorname{Stab}(A+D)\), \(h=|H|=2t+1\), and \(|G/H|=2q+1\), so \(m=qh+t\). Because \(A+D\) is \(H\)-periodic, its containment in \(P\) gives \(|A+D|\le qh\). The image of \(D\) in \(G/H\) is symmetric and contains zero. In the odd-order quotient its nonzero elements pair off under negation, so its size is \(2u+1\) for some \(u\ge0\). In particular \(2s+1\le(2u+1)h\), so \(s\le uh+t\). By [Kneser's addition theorem, in the form stated and proved by DeVos](https://arxiv.org/abs/1303.3539),
\[
 qh\ \ge\ |A+D|\ \ge\ |A+H|+|D+H|-h
 \ \ge\ |A|+2uh.
\]
Consequently \(|A|+s\le(q-u)h+t\le m\), a contradiction. Hall's theorem supplies the matching. \(\square\)

## 3. The exact array criterion

**Theorem.** Suppose \(b=(b_1,\ldots,b_m)\) is a signed permutation of \(1,\ldots,m\) modulo \(2m+1\). The cyclic-deletion array in §1 is completable if and only if every nonempty proper cyclic block of \(b\) has nonzero sum.

**Proof.** Every block of length less than \(m\) occurs in one of the prescribed prefixes of length \(m-1\), so the condition is necessary.

If the total sum of \(b\) is nonzero, set \(c_i=b_i\). Every completed row is a cyclic rotation of \(b\), and its nonempty blocks have nonzero sum by the hypothesis and the total-sum check.

If the total is zero, put \(p_i=\sum_{j<i}b_j\) for \(1\le i\le m\), with cyclic subscripts. The \(p_i\) are distinct by the proper-block condition, \(p_{i+1}=p_i+b_i\) holds also across the wrap, and they form a set \(P\) of size \(m\). Start the row omitting \(b_i\) at the point \(p_{i+1}\). Its prescribed \(m-1\) steps visit every point of \(P\) exactly once and end at \(p_i\). Assign to \(p_i\) its matched inverse pair from the lemma and take \(c_i\) to be a representative leading outside \(P\). The \(m+1\) partial-sum points of the resulting row (translated by its initial point) are distinct, exactly the \(m\)-NZS condition. Each inverse pair is used once; these pairs are exactly the magnitudes \(1,\ldots,m\). \(\square\)

If the initial signed permutation has zero total and is \((m-1)\)-NZS only in its usual linear order, every proper wrapping block has a nonempty complementary nonwrapping block, and their sums are negatives. This verifies the cyclic hypothesis under exactly the natural assumption preceding the question.

The proof works verbatim with any finite odd-order abelian \(G\) if \(b\) lists one representative of each nonzero inverse pair. The matching condition here is weaker than a rainbow matching across the cut \(P,G\setminus P\), because the argument does not ask for distinct outside destinations. Standard group matching results specifying a fixed set of signed summands are not what is used. Focused searches for DM357, Schönheim's non-zero-sum array, and this half-set matching criterion did not locate an exact earlier solution; searches for DM357 and Schönheim in the competing solved-conjectures index were also empty. For a related but different line of investigation see Costa, Della Fiore, Ollis and Rovner-Frydman, [*On Sequences in Cyclic Groups with Distinct Partial Sums*](https://arxiv.org/abs/2203.16658), on finding an ordering of one prescribed set, not on simultaneous completion of already prescribed cyclic rows.
