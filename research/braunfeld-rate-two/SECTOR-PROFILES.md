# Exact profiles of the two three-sector actions

This sharpness companion is independent of the global lower-bound arguments in [THREE](THREE.md) and [SECTORS](SECTORS.md). Write \(C_n\) for the number of orbits on unordered \(n\)-sets of the three-sector action, and \(B_n\) when the action also allows reflection. For \(n\ge1\),
\[
 C_n=\frac1n\sum_{\substack{r\mid n\\3\nmid r}}\varphi(r)\,3^{n/r-1},
 \qquad
 B_n=\frac{C_n}{2}+
 \begin{cases}
  3^{(n-1)/2}/2,&n\text{ odd},\\
  3^{n/2-1},&n\text{ even}.
 \end{cases}
\]
In particular \(C_n\sim 3^{n-1}/n\) and \(B_n\sim 3^{n-1}/(2n)\). This is an exact calculation for two examples, not evidence that the general classification follows from finite orbit counts.

On the circle of circumference three, fix one point of the set as coordinate zero. Sort the members by their coordinates modulo one, and call their sector numbers \(j_0=0,j_1,\ldots,j_{n-1}\) in \(\mathbb Z/3\). A match preserving the anchor may change the fractional positions arbitrarily in increasing order and must preserve the sector numbers. Record successive differences \(d_i=j_{i+1}-j_i\), and set \(d_{n-1}=-1-j_{n-1}\). The last difference includes the one-unit wrap around the base circle. Their sum is \(-1\) modulo three and they recover all the anchored sector numbers. Moving the anchor to the next point subtracts its sector number from points ahead of it and subtracts one extra from those that wrap, so the difference word simply rotates. Every word with the indicated sum is realizable by choosing points in the dense sectors in the required fractional order.

Burnside's lemma on rotations gives the first formula: a rotation of order \(r\) fixes repetitions of a block of length \(n/r\), and the block sum \(s\) must satisfy \(rs=-1\) modulo three. There are no such words if \(3\mid r\); otherwise there are \(3^{n/r-1}\). Under reflection the order of the differences reverses without a change of sign, since both traversal and sector coordinates reverse. On any reflection of the word positions, a fixed word is constant on cycles of lengths one and two. Both lengths are invertible modulo three, so exactly a third of the fixed ternary words have the required sum. For odd \(n\) each reflection has \((n+1)/2\) cycles; for even \(n\), half have \(n/2\) cycles and half \(n/2+1\). Averaging over the dihedral action gives the second formula.

For a concrete check, for \(n=1,\ldots,10\) the two sequences are respectively
\[
 1,2,3,8,17,42,105,278,729,1978,
 \qquad
 1,2,3,7,13,30,66,166,405,1070 .
\]
They already differ at \(n=4\). See [Nguyen Van Thé, §8](https://www.impan.pl/shop/publication/transaction/download/product/89133#page=24) for the standard circle structures.
