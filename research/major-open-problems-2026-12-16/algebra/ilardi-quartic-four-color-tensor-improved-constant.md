# A \(4.598\) upper coefficient for quadratic quartic Gorenstein algebras

In the [same-paper disproof of the conjectured constant \(6\)](ilardi-cerminara-gondim-zappala-quadratic-gorenstein-quartic-constant.md), the upper coefficient can be improved to
\[
  \limsup_{r\to\infty}\frac{\nu_K(r)}{r^{2/3}}
  \ \le\
  \frac{40}{49}\left(\frac{6\cdot49}{22}\right)^{2/3}
  = 4.597061823\ldots <4.598                                               \tag{1}
\]
over every infinite field of characteristic zero or two, and in all but finitely many positive characteristics. The earlier, wholly structural bound \(5.489\) remains valid over every infinite field. The new input is a standalone finite linear-algebra certificate for only the four-color condition in the same construction. There is no conjecture of equality in (1).

In the certificate the four colors all have dimension \(7\), and their six pair relation spaces are spanned by nine binary tensors each. Their products with the other two color spaces span the whole \(7^4\)-dimensional four-color component. The [standalone replay](ilardi-quartic-four-color-tensor-replay.js) gives the coefficients explicitly (six lists of nine bit masks, in the indicated lex order on the two slots), forms all \(6\cdot9\cdot7^2=2646\) relation rows on the \(2401\) product coordinates, and performs ordinary row elimination over \(\mathbb F_2\). The rank is \(2401\). This exact rank implies that some \(2401\times2401\) minor of the same \(0,1\) integer matrix is odd, in particular nonzero over characteristic zero and in all but finitely many other characteristics. Over any of those fields, if a pair span has fewer than nine dimensions, harmlessly enlarge it to nine.

For the variable sizes \(n_i=n\) or \(n+1\) in the [all-codimensions companion](ilardi-cerminara-gondim-zappala-quadratic-gorenstein-quartic-all-codimensions.md), write each of the four spaces as \((K^7\otimes U_i)\oplus E_i\), with \(\dim E_i\le6\). On the four core factors, tensor the certificate pair subspaces with the respective \(U_i\otimes U_j\). After reordering tensor factors, the spanning assertion above tensored by \(U_1\otimes\cdots\otimes U_4\) proves the four-color quotient vanishes on the core. Include all pair coordinates that meet either remainder \(E_i,E_j\); this kills every four-color product involving a remainder and costs only \(O(n)\) extra relations per pair. Therefore \((9/49)n_i n_j+O(n)\) pair relations suffice in the local four-color witness. Given any fixed \(\delta\) strictly between \(9/49\) and \(1/4\), these counts can be padded to the prescribed \(\delta n_i n_j+O(n)\) for all large \(n\).

The local triple witness, module-presentation argument, global nonempty-open intersection and exact codimension tuning are unchanged. Letting \(D\) tend to infinity and \(\delta\) decrease to \(9/49\) in their coefficient proves (1).

The small witness is nearly optimal for this particular equal-density four-color spanning strategy. For four equal \(n\)-dimensional spaces with \(c\) relations per pair, the two opposite pair-relation blocks have dimensions \(cn^2\) and intersect in dimension \(c^2\). Grouping the six blocks into the three opposite pairings bounds their total span by \(6cn^2-3c^2\). Hence four-color spanning requires \(c/n^2\ge 1-\sqrt{2/3}=0.183503\ldots\), while \(9/49=0.183673\ldots\). This is only a local obstruction for the method, not a lower bound for \(\nu_K\).
