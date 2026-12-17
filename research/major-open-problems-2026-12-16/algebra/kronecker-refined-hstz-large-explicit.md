# An explicit range for the doubly optimal HSTZ square

This proves the Bessenrodt–Bowman 10.3 assertion for the [OpenAI staircase enlargement](https://mathcommunity.github.io/oai-math-revised/papers/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf) whenever its index is \(m\ge22\). Thus every degree \(n\ge275\) is covered: the last eligible even degree below an index of 22 is \(N_{23}-2=274\), and the last odd degree below such an index is \(N_{22}-2=251\). The present proof does not assert coverage of the remaining intermediate indices. It does not use a purported invariance of split multiplicities under transposing the target (such invariance is false).

Set \(N_i=i(i+1)/2\). Choose the largest \(m\) with \(N_m\le n\) and \(N_m\equiv n\bmod 2\). Write \(n=N_m+2r\), \(b=\lfloor r/2\rfloor\), \(s=1+(r\bmod 2)\), \(K=2m-1\), \(T=K+r\), and let \(L\) be the self-conjugate partition with columns
\[
 m+b+s-1,\ m+b-1,\ m-2,\ldots,3,\ 2^{b+1},\ 1^s.
\]
We have \(r\le(m-1)/2\) for odd \(m\) and \(r\le3m/2+2\) for even \(m\). The case \(r=0\) is the [signed staircase theorem](kronecker-refined-all.md). In the rest assume \(r>0\).

**Theorem.** For \(m\ge22\) the square of \(S^L\) contains every target in both flip signs, except the three ordinary targets \((n),(n-1,1),(n-2,2)\), which occur only in the symmetric square, and \((1^n)\), which has exactly one occurrence in the whole square.

## 1. Precise representation inputs

Use the column-alternating-word realization and Lemma 5.1 of the ordinary OpenAI paper. A group of columns can be projected to prescribed outputs \(a+b-1\) of the pair letters \((a,b)\); ordered disjoint intervals separate packet positions globally. The lemma gives a quotient containing the **full induction** of local projected images, with different packet allocations in disjoint sectors. Every projection commutes with the flip when the same packets are used in each layer. We use:
* two adjacent column lengths project on their own length interval to all shapes of their total size with at most four rows (Lemma 5.3);
* two lengths \(q+2,q\) project to \([q,2q+3]\) and give all shapes of size \(2q+2\) with at most four rows and some odd-height column (Lemma 5.4);
* a column of length \(u\) projects to output \(u\) and supplies \((u)\) (Lemma 5.5 discussion). Equal lengths grouped together supply the trivial type by position averaging.

The bottom packet \(C_k=(1^s,2^{b+1},3,\ldots,k)\) in column-length notation equals \(\rho_k+(b+s-1,b)\) by rowwise addition. Here \(\rho_k=(k,k-1,\ldots,1)\). Projection to \(a+b-1\le k\) preserves the cyclic staircase square support on \(\rho_k\). Indeed the coordinate word giving \((i,j)\) at each cell \((i,j)\) of the staircase survives. The signed dual coordinate-line description in OpenAI Lemma 5.2 sends its two equal-letter block partitions to the ordinary cyclic row/column generator, with equal intertwiners in both factors and cancelling sign twists. In particular flip is preserved. The [signed staircase theorem](kronecker-refined-all.md) (cyclic part) gives both signs there if \(k\ge8\), the label has height at least three, and it is not sign or the hook \((k,1^{N_k-k})\). For \(k=2,3\) we use only ordinary full cyclic support, which is the ordinary paper's Theorem 2.4.

The following semigroup operation holds in an exchange-invariant pair-letter subspace: if the projected square at \(\theta\) has \(\mu\) in a prescribed flip sign, and at \(\theta'\) has \(\eta\) in another, then the projected square at \(\theta+\theta'\) has \(\mu+\eta\) in the product sign. To see it, realize multiplicities as highest-weight vectors in the symmetric algebra on \(A\otimes A\otimes B\) by Schur–Weyl. Letter projection is the induced algebra map onto the symmetric algebra on the allowed pair-letter subspace tensored with \(B\). The two projected vectors remain nonzero upon multiplication by the integral-domain property; weights add and flip signs multiply. This proof does not require the letter subspace to be Borel-stable. For \(k\ge3\) every letter of either short two-row factor is 1 or 2, so the short square is wholly retained. Use Bessenrodt–Bowman Theorems 7.8, 7.11: for \(r\) even it supplies any shape of at most four even rows, and for \(r\) odd any shape of at most four rows. For \(k=2\) we only need the trivial shape \((r)\) from this short factor. Project its length-two columns to output 2 by anti-alignment and its possible singleton to output 1. Their trivial components induce a module containing the trivial representation, already in the output range \([1,2]\).

We also use horizontal addition for LR positivity: if each column of a target is apportioned by integer heights among output types, sorting the heights within each allocation gives an induction containing that target. Columnwise LR holds for one single column by Pieri and then add horizontally (OpenAI Lemma 2.3). When a packet supplies all partitions of its area \(u\) of height at most four, one may replace it by four balanced trivial factor sizes summing to \(u\), from Young's rule. Thus assign each of four colors to at most one cell per target column; their collective load per column gives a packet type of height at most four. The colors individually are just an allocation device. The top even-area two-column packet when \(s=2\) additionally needs one odd load, enforced expressly below.

## 2. A twisted flip test

Choose an orthogonal sign intertwiner \(J\) of \(S^L\), so \(Jg=\operatorname{sgn}(g)gJ\) and \(J^{-1}\) is also a sign intertwiner. Put \(F'=(J^{-1}\otimes J)F\), the conjugate of flip \(F\) by \(J\otimes 1\). It commutes with diagonal relabeling. A submodule \(X\) with \(\langle X,F'X\rangle=0\) supplies, after the twist by \(J\otimes1\), both signs of the **transposes** of all its types: either flip projection is injective on the twisted subspace.

Group the first \(k\) source columns together as a top packet and columns of height \(\le k\) as a bottom packet. Assume they are disjoint, and the intervals in Lemma 5.1 separate them from any intervening packets. In an allocation of labels to packets, choose local projected output types and lift their product inside the tensor square of the column-alternant packet modules. Semisimplicity gives a local equivariant lift in the span of pairs of column polytabloids respecting that packet allocation in **both** layers. Do the same equivariantly at all allocations. The global projection maps the different allocations to disjoint sectors, so the submodule formed by their sum is exactly the full induction of the chosen local types.

If the bottom type has more rows than the top type, this submodule \(X\) is orthogonal to \(F'X\). To check one block of the pairing, expand vectors of each allocation in column polytabloid pairs. A factor \(\langle x,Jy\rangle\) vanishes if one column of \(x\) and one column of \(y\) share two labels: their common transposition negates \(x,y\) but fixes \(Jy\). Otherwise the zero-one column incidence matrix with margins \(L\) is the Ferrers matrix, since the total in its first \(i\) rows attains the upper bound \(\sum_j\min(i,L_j)\) for every \(i\). This forces the bottom labels of one allocation to lie within the top group of the other allocation in each layer, because each label in a column of height \(\le k\) meets only one of the first \(k\) columns in a transversal pair. If this containment fails the block vanishes outright. If it holds, the block intertwines the subgroup on that bottom label set, preserving both allocations, and compares the stated bottom type against restriction of the other top type. Branching cannot increase the row count, so they have no shared type. This proves the twisted test.

## 3. Low first-four-row sum: use the twisted test

Write \(W_j=\lambda_1+\cdots+\lambda_j\) and \(H_i=\lambda'_1+\cdots+\lambda'_i\) for the desired target (zeros padded). Suppose first \(W_4\le2m+3\), and \(\lambda_1\ge6\). We construct the untwisted allocation for its transpose, with column capacities \(h_i=\lambda_i\). For nonhooks \(h_2\ge2\). If the target is a hook, we apply this section only for \(\lambda_1\le2m-4\), the complementary hooks being handled in §6.

Take bottom \(k=3\) and \(\mu_0=(1^6)\) on the staircase part; reserve six cells of column one for it. Take the top three columns as the top group, supported as the two large lengths plus a trivial at length \(m-2\). Its chosen type has at most five rows, whereas bottom \(\mu_0+\eta\) has exactly six. The middle lengths \(4,\ldots,m-3\) are paired from the largest inward, each pair supplying four balanced color demands, leaving the smallest length alone if necessary. The large pair contributes four balanced demands of total \(T\), or \(T-1\) when \(s=2\). In the latter case choose one designated original target column \(j\ge5\); allocate exactly one large-pair cell there and forbid its four remaining colors from \(j\). The length \(m-2\) contributes one color. Thus the number of colors is
\[
 D=2m-7-\epsilon,\qquad \epsilon=(m-6)\bmod 2.
\]
All demand sizes are between 2 and \(m-2\): the smallest pair has lengths at least 4 and 5, and \(T\le3m/2+2+2m-1\le4(m-2)\) for \(m\ge22\).

Every resulting residual column capacity will be \(\le D\). Indeed \(h_2\le\lfloor(2m+3)/2\rfloor\le D\). For the nonhook case the original \(h_1\le2m-1\) since \(h_2+h_3+h_4\ge4\), so after reserving six the only possible excess is one, and that requires odd \(m\) and \(\lambda=(2m-1,2,1,\ldots,1)\). Handle that one shape separately below. In the small-width hook case \(h_1\le2m-4\) already. There are at least five positive columns, because \(n>W_4\). Write \(q=h_4\ge1\), \(p=\lfloor(2m+3)/4\rfloor\), so every tail column has height \(\le q\le p\).

Choose the remaining short allocation from tail columns \(i\ge5\), avoiding designated \(j\) if any. If \(r\) is even, fill pairs of consecutive tail columns with equal heights, each at most four and their common capacities. If \(r\) is odd any allocation of the remaining short cells up to four per column suffices. For the even pairing of sorted clipped heights \(c_i\), the capacity \(2\sum_i c_{2i}\) is at least \(\sum_i c_i-4\), by telescoping alternately decreasing differences (including the unmatched last term if any). At worst we excluded two tail columns of height at most \(p\); the paired capacity is at least \(4(n-W_4-2p)/p-4\), since \(\min(4,h_i)\ge4h_i/p\) for tail columns. This is \(>r\): using \(p\ge m/2\), \(p\le(m+1)/2\), and \(r\le3m/2+2\), the bound is at least \(4m-28-24/m\). Taking all fills in integer steps (even total sizes for paired allocation) proves existence. The designated parity column can now receive its one reserved top token.

Let \(z_i\) be the remaining capacities, whose total is exactly the total demand. For any subset of \(t\) colors with \(a\) large-pair colors, Hall's capacitated unit-edge test requires its demand at most
\[
 \sum_{i\ne j}\min(t,z_i)+\min(t-a,z_j)
\]
when \(s=2\), otherwise \(\sum_i\min(t,z_i)\). This follows by fixing the subset on the source side of a flow cut and minimizing each column contribution; integral max-flow applies. The forbidden loss from the unrestricted capacity is at most \(\min(a,t)\le4\), and zero if \(t\ge q+4\).

For \(t\le q\), the four leading columns retain at least
\(3t+\min(t,(q-7)_+)\); only the first lost six. The tail has area at least \(N_m+r-2m-4\) (subtract short demand \(r\) and the one possible designated token). Hence the unrestricted capacity is at least
\[
 t\frac{N_m+r-2m-4}{q}+3t+\min(t,(q-7)_+) \ \ge (m-1)t .
\]
For \(q\le7\) even the tail ratio alone exceeds \(m-1\). For \(q\ge8\), replace \(q\) in the denominator by \(p\): the ratio plus 3 is at least \(m+(2r-8)/m\) for even \(m\) and \(m-1+(2r-4)/(m+1)\) for odd \(m\). The possible odd-case loss of \(2t/(m+1)\) is at most one, paid by the first-column term. Since demand is at most \((m-2)t\), the forbidden loss is harmless.

For \(q<t\le D\), let \(E(t)=\sum(z_i-t)_+\). At most three leading columns exceed \(t\). If at most one does then \(E(t)\le D-t\), while the omitted \(D-t\) colors have total demand \(\ge2(D-t)\). When the forbidden loss could be positive \(t\le q+3\), so \(D-t\ge4\). If at least two columns exceed \(t\), then \(E(t)\le2m-3-q-2t\), by the first-four bound and the six reserved cells in column one. Again \(2(D-t)\) pays this with surplus at least \(2m-13+q>4\). These establish every cut inequality. The allocated top type has rank at most five, the bottom rank six, and the twisted test proves both signs for the desired (untransposed) target.

### The single exceptional capacity

If odd \(m\) and \(\lambda=(2m-1,2,1,\ldots,1)\), use \(k=4\) but change no source. Take sign \((1^{10})\) on the bottom staircase and the trivial \((r)\) on the short factor, on disjoint columns of the transpose: reserve ten in the first column and choose \(r\) distinct singleton columns for the short factor. Top first four source columns give the large pair and the adjacent pair of lengths \(m-2,m-3\) and top rank \(\le8<10\). Pair \(5,\ldots,m-4\) as before; odd \(m\) gives \(D=2m-9\) colors in total. The first residual column is \(2m-11\); all others are \(\le2\). For \(s=2\), place the reserved odd token in an additional singleton column, so the four forbidden color edges on that column cost nothing. For \(t\ge2\) at most the first column exceeds \(t\); its excess is \(\le D-t\), paid by the omitted colors. For \(t=1\) even the surviving singleton columns suffice, at least \(n-(2m+1)-r-1=N_m+r-2m-2\ge m-2\), exceeding the maximum demand. Thus the same twisted proof works. The bottom staircase and short columns are disjoint, as the rowwise semigroup requires.

### Width two through five

If \(\lambda_1\le5\) and is larger than one, use the same twisted test with bottom \(k=2\); the transpose capacities are all \(\le5\) and there are at least \(n/5\) positive ones. For width 2 choose bottom staircase type \((2,1)\) and the large pair as a single trivial top type \((T)\), permissible also at \(s=2\) because it has odd-height columns. For widths 3–5 choose sign \((1^3)\) on the bottom staircase; the top consists of two individually trivial, separately projected large columns and has rank at most two. In both cases choose the short type \((r)\) and allocate it to \(r\) distinct columns excluding the at most two used for the bottom staircase type. This is possible since \(n/5-2\ge r\). Use paired middle lengths \(3,\ldots,m-2\) and the usual balanced demands. After the \(r+3\) deletions, for \(t\le\lambda_1\) the capacity is at least \(t(N_m+r-3)/\lambda_1\). This bounds every demand sum of \(t\) colors: the largest demand is at most \(T\) for width 2 and at most \(7m/4+2\) for widths 3–5, which are less than the respective area-based ratios for \(m\ge22\). For \(t>\lambda_1\) all capacities saturate. Thus the chosen top has fewer rows than the bottom and the twisted conclusion follows. No top parity gate is needed for these widths.

## 4. Direct band transfer when \(W_4\ge2m+4\)

We now work **directly** with \(\lambda\), assuming a nonhook of height and width at least three, the other cases being dealt with separately. Reserve three cells in its first column and two in its second column. Write \(h\) for the decreasing rearrangement of the capacities remaining after these reservations. Removing five cells loses at most five from any column prefix sum or any capacity sum. In particular \(\sum_i\min(4,h_i)\ge W_4-5\ge K\).

The marked-alphabet projection of OpenAI Lemma 4.3 is flip-equivariant: mark the **same** alphabet in each layer, and transposition of the source cell coordinates fixes the triangle \(D\) and its complement \(F\) setwise. Full projected induction therefore carries the product of the triangle and complement flips, even when only one sign is known on the complement. This follows directly by applying the flip on the generating product \(w_{m-2}\otimes u_F\) in the initial allocation and then translating; on each factor it is the corresponding local swap, and it commutes with diagonal relabeling. The two cyclic factors are individually flip-stable since their row and column block sets are interchanged by the coordinate transposition, with compatible natural orders.

Test \(d=4,q=8\) in OpenAI Proposition 4.1 on these reduced capacities (\(4\cdot8+7+4\le K\)). The **complement construction** in §4.5 only uses the capacity inequalities, not the total size of the diagram. It supplies a complement shape of size \(K+2r\) within the reduced capacities whenever \(\sum_{i\le8}\max(0,\lfloor(h_i-4)/2\rfloor)\ge r\). Put its column loads back on the original columns, and take as triangle type the sorted-column residual of size \(N_{m-2}\). It contains a column of height at least three and a second of height at least two by the reservations, so it is neither excluded cyclic hook. It has both signs on the triangle. Columnwise LR and the flip-equivariant projected induction give both signs for \(\lambda\).

If the direct test fails, \(H_8\le S:=2r+43\): indeed \(h_i\le 2\max(0,\lfloor(h_i-4)/2\rfloor)+5\), so the reduced prefix is \(\le2r+38\), and the reservation cost is at most five. We now handle this failure by another direct projected allocation.

## 5. Direct allocation when \(H_8\le2r+43\)

Use the original \(\lambda\) columns \(h_i=\lambda_i'\). Keep the same reserve of three and two in the first two columns for the staircase remainder. Put \(p=\lfloor S/8\rfloor,\ q=h_8\), so \(1\le q\le p\), with at least nine positive columns since \(n>S\). Set \(k\ge8\) to be the least integer satisfying
\[
 N_k-2k\ge\max(p+4,S-2m+p+5).
\]
For \(s=2\), choose a tail column \(j\ge9\), consume one top cell there and put its remaining \(h_j-1\le q-1\) cells into the staircase remainder; exclude it from the other allocations. For \(s=1\) no parity token or exclusion is needed. The short \(\eta\) is allocated in the tail \(i\ge9\), avoiding any excluded column, with paired even amounts for even \(r\), arbitrary amounts up to four otherwise. The available paired capacity is at least \(4(n-S-p)/p-4=4(N_m-43)/p-8>r\). The final strict inequality follows using \(p\le(3m+47)/8\), \(r\le3m/2+2\), and \(11.5m^2-84.5m-1846>0\) for \(m\ge22\).

Pair consecutive remaining middle lengths \(k+1,\ldots,m-2\), largest inward, leaving the smallest alone if necessary. Take four balanced demands per pair, one for the singleton if any, and four balanced demands for \(T\) (or \(T-1\) in the parity case). This gives \(D=2m-2k-\epsilon\) colors with \(\epsilon=(m-k-2)\bmod2\). We verify below that \(k\le m-2\), and that the small cuts hold. Write \(z_i\) for the available capacities and \(A_t\) for the sum of the \(t\) largest demands. Total capacity exceeds total demand by an unused amount \(B\ge N_k-4-p\ge0\), after accounting for the five reserves and the at most \(p-1\) unused cells of the parity column. For \(q<t\le D\), only the first eight columns can exceed \(t\). Thus \(E(t)=\sum(z_i-t)_+\le \max(0,S-t)\). The choice of \(k\) gives \(S-D\le B\), so \(E(t)\le B+(D-t)\). The other \(D-t\) demands are all positive, so this is enough for the cut inequality.

We must moreover use **disjoint target columns** for the bottom staircase type and the bottom short type; the rowwise sum of these types is the union, not the componentwise sum, of their columns. Let \(Q\) be the columns on which the short allocation uses positive height. Enforce that their remaining capacities \(z_i\) are used **in full** by the real colors. Add a dummy color of demand \(B\) that may fill any amount in each column outside \(Q\) and none inside \(Q\). Cuts not containing the dummy are precisely the ordinary cuts discussed here; cuts containing it require
\[
 E_Q(t):=\sum_{i\in Q}(z_i-t)_+\ \le\ A_D-A_t
\]
for a subset of \(t\) real colors, since the total capacity is \(A_D+B\) and the outside-\(Q\) columns cost their full capacity in the cut. This is automatic for \(t\ge q-1\) since any selected tail column loses at least one unit. For \(0\le t<q-1\), fill \(\eta\) in descending tail order, up to four cells per column, with a final possibly partial column if \(r\) is odd. If \(r\) is even pair consecutive descending tail columns and fill equal heights in each pair, stopping with a possibly partial pair. Then
\[
 E_Q(t)\le
 \lfloor r/4\rfloor(q-4-t)_+ +
 (2-\mathbf1_{s=2})(q-1-t)_+ +6\mathbf1_{\{s=1,\ t<4\}} .
 \tag{**}
\]
Indeed each filled-to-four column is paid by the first term. In the odd case a single partially filled column can have residual; the other columns receiving less than four are filled to their own height. In the even case at most two high columns are potentially affected by a partial pair or a pair crossing from height \(\ge4\) to height \(<4\). Apart from those high columns, in each fully used lower pair the smaller height is exhausted, and the sum of residual differences over those pairs is at most three by telescoping the descents of a list of heights at most three. A final partial lower pair can leave at most four cells if both original heights are at most three; more precisely if both have height three and one was allocated each it can leave four, and the preceding fully used lower pairs then have difference zero. In general before a partial low pair of smaller height \(u\) the prior complete low pairs contribute at most \(3-u\) by telescoping, and the final low pair contributes at most \(3+u-2\), totaling at most four. The loose bound six also covers a partial pair crossing the high/low threshold. All low residues vanish for \(t\ge4\). This proves (**). The checker below verifies its comparison with \(A_D-A_t\) through \(m=100\), and also verifies \(p\le D+1\).

For larger \(m\), \(D\ge2m-2\lfloor m/4\rfloor-1>p\), \(N_k\le m^2/32+m/8\), and the omitted demands are at least \(N_m+r-N_k-1-(m-2)t\). The right side of (**) is at most \((3m/8+5/2)((3m+39)/8-t)+6\), since \(p\le(3m+47)/8\). Compare these affine functions at \(t=0\) and \(t=(3m+39)/8\); the respective lower-minus-upper differences (even dropping \(+r\)) are at least \((21m^2-153m-1228)/64>0\) and \(3m^2/32-15m/4+11/4>0\) for \(m>100\). This verifies the extra cuts uniformly.

For \(1\le t\le\min(q,D)\), the tail after short and parity allocations has area at least \(N_m-r-43-\mathbf1_{s=2}q\). Six of the first eight columns remain wholly untouched; the first two lose at most three and two. Therefore the following lower bound on capacity suffices:
\[
 \frac{t(N_m-r-43-\mathbf1_{s=2}q)}q
   +6t+\min(t,(q-3)_+)+\min(t,(q-2)_+)\ \le\ \sum_i\min(t,z_i).
 \tag{*}
\]
For \(22\le m\le100\), the integer verifier at the end checks \(k\le m-2\) and that the ceiling of (*)'s left side is \(\ge A_t\), for all indicated parameters. It uses no partition enumeration. For \(m>100\), even \(k\le\lfloor m/4\rfloor\) because the required right-hand side in the choice of \(k\) is \(\le (11m+463)/8\), while \(N_{\lfloor m/4\rfloor}-2\lfloor m/4\rfloor\ge m^2/32-5m/8+2\). Every single demand is \(\le m-2\): middle pairs, the possible singleton \(k+1\), and the top balanced colors all satisfy this bound. The tail ratio alone is at least \(m-2\), since \(N_m-r-43\ge (m-1)p\), as follows from \(m^2-52m-313>0\) and the bounds on \(p,r\). This proves all cuts.

An integral allocation now leaves the prescribed three and two cells in the staircase remainder \(\mu\) of exact size \(N_k\), giving its two cyclic signs. In the bottom packet it coexists with \(\eta\) by projected semigroup, and the prescribed top parity condition is satisfied as needed. Intervals are disjoint, so induction gives both signs directly on \(\lambda\).

## 6. Boundary targets and assembly

For a two-row target \((n-j,j)\) with \(j\ge3\), remove rows of sizes \(4,3,2,1\) from \(L\) as one row-union component (each is present, and remove only one copy). This is \(\rho_4\). Use its exact double type \((7,3)\) for \(j=3,4\), and \((5,5)\) for \(j\ge5\); their two multiplicities are respectively \((11,4)\), \((4,2)\) by [the verified staircase character calculation](kronecker-refined-all.md). The remaining target is a two-row partition dominating the equal-row packet sizes of the leftover source: its first row is \(\ge n/2-5\), whereas the longest original row and the repeated row-size packet are at most \(7m/4+2\). Transpose that leftover source, project each equal column-size packet to constant output, and apply Young's rule for ordinary occurrence. The sign-preserving row-union semigroup property follows by applying the unprojected polynomial argument and noting that transposing a **source** preserves both flip signs. This settles these two-row targets without any claim about their transposes. The three exceptional ordinary labels exist by the ordinary theorem for this \(L\), and cannot occur in the exterior square by the Bessenrodt–Bowman multiplicity-free restriction argument at sizes 0,1,2. The sign character appears once by self-conjugacy.

For a hook of height at least three and actual width \(W\ge T+r+m-1\), use \(C_{m-2}\) and the large pair only. Spend \(T+r\) on singleton columns for the large pair's trivial type and the short trivial type; the large pair's trivial type also meets the odd-height-column condition when \(s=2\). The remaining staircase type retains its height and has width at least \(m-1\), hence both signs. For \(2m-3\le W<T+r+m-1\), the hook height is at least \(N_m-3m+4\ge2r+7\). In the direct band construction take \(q=1\): place \(d+2r\) cells in the first column and \(K-d\) path cells in different singleton columns. Choose \(1\le d\le4\) so \(W-K+d\ge2\) and \(W-K+d\ne m-2\), which is possible from \(W\ge K-2\). The band clearance \(K\ge 7+2d\) holds. The staircase residue has height at least three and width \(W-K+d\), hence both signs. Smaller hook widths are eligible in §3 (including its width-two through five section). This covers all hooks.

For any remaining shape use §3 if \(W_4\le2m+3\), then §§4–5 otherwise. This completes the proof.

## 7. Exact small-cut arithmetic used in §5

Run in any ES2022-compatible JavaScript runtime. All arithmetic here stays in exactly represented integers. Sorting demands and then using cross multiplication tests every small cut. For a lower bound rational \(v\), the sufficient inequality \(\lceil v\rceil\ge A_t\) is exactly \(v>A_t-1\).


```javascript

let tests=0, extra=0;
for(let m=22;m<=100;m++){
 const N=m*(m+1)/2;
 for(let r=1;r<=(m%2?(m-1)/2:3*m/2+2);r++){
  const odd=r%2,T=2*m-1+r,S=2*r+43,p=Math.floor(S/8);
  let k=8;
  while(k*(k+1)/2-2*k<Math.max(p+4,S-2*m+p+5)) k++;
  if(k>m-2) throw Error('bottom too big');
  const dem=[];
  const pack=a=>{for(let j=0;j<4;j++)dem.push(Math.floor(a/4)+Number(j<a%4));};
  let l=m-2;
  for(;l>=k+2;l-=2) pack(2*l-1);
  if(l===k+1) dem.push(l);
  pack(T-odd);
  dem.sort((a,b)=>b-a);
  let A=[0]; for(const a of dem) A.push(A[A.length-1]+a);
  if(p>dem.length+1) throw Error('short column residual too large');
  for(let q=1;q<=p;q++)for(let t=0;t<=Math.min(q,dem.length);t++){
   const E=t<q-1 ? Math.floor(r/4)*Math.max(0,q-4-t)+(2-odd)*Math.max(0,q-1-t)+6*(1-odd)*Number(t<4) : 0;
   if(E>A[dem.length]-A[t]) throw Error('mandatory short-column cut');
   extra++;
   if(!t)continue;
   const L=t*(N-r-43-odd*q)+q*(6*t+Math.min(t,Math.max(0,q-3))+Math.min(t,Math.max(0,q-2)));
   if(L<=(A[t]-1)*q) throw Error(JSON.stringify({m,r,k,q,t,L,A:A[t]}));
   tests++;
  }
 }
}
console.log('PASS', tests, extra);

```
