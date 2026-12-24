# Schönheim's cyclic signed permutations and simultaneous signed Latin squares

[Schönheim, BCC16.24 / DM337 (1997), printed p. 40](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=40) calls a permutation of \(1,\ldots,n\) NZS if its terms can be signed so that no nonempty block of consecutive terms has sum zero modulo \(2n+1\). Part (b) asks for a Latin square all of whose rows are NZS. Part (c) asks for a permutation all of whose rotations are NZS.

**Theorem.** For every \(n\ge1\), there is an explicit cyclic permutation satisfying part (c). Its rotation Latin square admits a single signing of its cells that works simultaneously in every row and every column, strengthening part (b). The signs implementing different rotations need not be rotations of a single signed \(n\)-term list. Part (a), the classification of all NZS permutations, is not claimed; §3 gives a fixed local obstruction and infinitely many orders with non-NZS permutations.

## 1. An antipodal step cycle

For \(r\ne0\) in \(\mathbb Z/(2n+1)\), its **length** is the unique member of \(\{1,\ldots,n\}\) congruent to either \(r\) or \(-r\). For \(n\ge2\), put \(j=\lceil n/2\rceil\) and define
\[
 x_i=\begin{cases}
 (-1)^{i-1}i,&1\le i\le j,\\
 (-1)^i i,&j<i\le n .
 \end{cases}
\]
Consider the oriented cyclic vertex list
\[
 (x_1,\ldots,x_n,-x_1,\ldots,-x_n).
\tag{1}
\]
All \(2n\) vertices are distinct residues: \(x_i,-x_i\) are exactly the two representatives up to sign of length \(i\). The steps of the first half are \(d_i=x_{i+1}-x_i\) for \(i<n\), and \(d_n=-x_1-x_n\). The second half has exactly the steps \(-d_1,\ldots,-d_n\) in the same order, including the final return to \(x_1\).

For \(i<n\), the step length is the fold of the positive odd number \(2i+1\) at \(2n+1\), except \(i=j\), where consecutive \(x_i\)'s have the same sign and length 1. The folds of \(3,5,\ldots,2n-1\) are the distinct values \(2,\ldots,n\): lower odd representatives stay odd and upper odd representatives fold to the even ones. If \(n\) is even, then \(2j+1=n+1\) folds to \(n\), and \(x_n=n\) gives \(d_n=-(n+1)\) of length \(n\). If \(n\) is odd, then \(2j+1=n+2\) folds to \(n-1\), and \(x_n=-n\) gives \(d_n=n-1\). Thus \(d_n\) puts back precisely the length removed at \(i=j\). It follows that the first half's lengths \(a_i=|d_i|_{2n+1}\) form a permutation of \(1,\ldots,n\). For \(n=1\), use the cycle \(1,-1\) on the nonzero residues of \(\mathbb Z/3\), whose first step has length 1.

In particular (1) is a directed rotational terrace (both vertices and directed steps list the nonzero residues). The additional property used here is that the second half is the pointwise negative of the first in the **same** order. Any \(n\)-step window in (1) has pairwise distinct \(n+1\) successive vertices because it traverses strictly less than the full \(2n\)-cycle. All its consecutive sums are therefore nonzero mod \(2n+1\): each is the displacement between different vertices. The step lengths from windows starting at the first \(n\) vertices are exactly the \(n\) cyclic rotations of \((a_1,\ldots,a_n)\). Representing each step by its unique nonzero integer in \([-n,n]\) gives the required signs in part (c).

## 2. One sign array for both directions

Index the \(n\times n\) square by \(0\le r,c<n\). In cell \((r,c)\) put the signed representative of the cycle step with zero-based index \(r+c\) in the \(2n\)-step list, and let its unsigned entry be the absolute value, i.e. \(a_{1+((r+c)\bmod n)}\). Each row and column contains every symbol once. With the signs just defined (not independently chosen row by row), row \(r\) reads a consecutive \(n\)-step window starting at index \(r\), and column \(c\) reads one starting at index \(c\). Hence the same signing serves both axes.

**Priority and scope.** Ordinary rotational terraces for odd cyclic groups are classical, and merely citing one does not show that its windows have permuted lengths. This half-turn construction adapts the strong-half-cycle zigzag of [Buratti–Del Fra, p. 116](https://doi.org/10.1016/S0012-365X(02)00463-6), reproduced in [Preece, Theorem 2.1](https://ajc.maths.uq.edu.au/pdf/43/ajc_v43_p253.pdf): their phase change is one position earlier and their \(n\)-step cycle closes to \(+x_1\), giving total zero, which cannot sign an NZS row. The applicable antecedent for *some* orders is [Martin–Ollis, Theorem 2.1](https://ajc.maths.uq.edu.au/pdf/63/ajc_v63_p346.pdf#page=6) (credited there to Ollis–Willmott, 2014): their Property A likewise yields a same-order negated second half, and their Theorem 3.1 supplies Property A for cyclic orders \(2n+1\equiv1\pmod4\). Thus the existence and this signed-square consequence for even \(n\) already follow from those results, as also do scattered additional cases from their other Property A constructions. They explicitly note failure of Property A for \(\mathbb Z/7\), not failure of its consequent terrace condition. The simple antipodal formula above works uniformly without Property A in all orders. Focused searches by problem number and terms for signed Latin squares and rotational terraces did not locate the full (b),(c) consequences or the all-order antipodal formula in prior sources.

## 3. A local obstruction (not a classification for part (a))

The prefix \(1,7,6,2,4\) cannot be signed without a zero block modulo 15. Normalize the first sign to \(+\) by simultaneous negation. In the table the last column lists the previously unaccounted-for four trailing signs covered by the given block pattern or its overall negative. This partitions all sixteen possibilities.
\[
\begin{array}{c|c|r|l}
\text{positions}&\text{sign pattern}&\text{ordinary sum}&
\text{newly covered trailing signs}\\\hline
2\!:\!4&+++&15&++++,\ ---+,\ +++-,\ ----\\
1\!:\!3&+-+&0&-+++,\ -+-+,\ -++-,\ -+--\\
3\!:\!5&+--&0&+-++,\ --++,\ ++--\\
2\!:\!5&++-+&15&++-+,\ --+-\\
1\!:\!4&++--&0&+--+,\ +---\\
1\!:\!5&++-+-&0&+-+-
\end{array}
\]
In particular \((1,7,6,2,4,3,5)\) is not NZS at \(n=7\). More generally, for any positive odd \(s\) and \(n=(15s-1)/2\), putting \((s,7s,6s,2s,4s)\) consecutively in any permutation gives the same obstruction modulo \(2n+1=15s\). These are valid distinct symbols because \(7s\le n\).