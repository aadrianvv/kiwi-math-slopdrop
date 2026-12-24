# Sharp large-characteristic strong Lefschetz for Artinian quotients of rational normal curves

**Theorem.** Let \(m\ge1\), let \(S=k[u,v]\), and let \(A\) be any standard-graded Artinian quotient of the \(m\)-th Veronese \(S^{(m)}=\bigoplus_{j\ge0}S_{mj}\), where \(S_{mj}\) is assigned degree \(j\). Put \(e=\max\{j:A_j\ne0\}\). If \(\operatorname{char} k=0\) or \(\operatorname{char} k=p>e\), then a geometrically general linear form of \(A\) is strong Lefschetz: all its power maps have maximal rank. Over an infinite field a Lefschetz form exists over \(k\). The bound \(p>e\) is sharp as a universal guarantee for every \(m\), including already full-embedding-dimension Gorenstein examples at \(p=e\) for every odd prime.

**Consequence for the ternary order-two problem.** A nonsingular plane conic has coordinate ring \(S^{(2)}\) over an algebraic closure. Together with the two singular-quadric proofs in [the main manuscript](ternary-gorenstein-quadratic-relation-strong-lefschetz.md), this gives full SLP for every ternary graded Artinian Gorenstein algebra with a quadratic relation whenever \(p>e\), without a restriction on the quadric's rank. In particular it settles exactly the order-two slice of [Abdallah–Altafi–Iarrobino–Seceleanu–Yaméogo, Conjecture 3.10](https://arxiv.org/pdf/2203.01258#page=14), which asks about the first centered map at this characteristic threshold for all codimension-three graded Gorenstein algebras. This is the same order-two package, not a claim for algebras with no quadratic relation.

The Veronese transfer itself is classical: compare [Altafi, Theorems 4.3/4.5](https://arxiv.org/pdf/2007.10684#page=8) in characteristic zero for Gorenstein quotients coming from reduced finite point sets on a rational normal curve or a plane conic, with the stipulated sum-of-powers coefficients and socle-degree bound. The characteristic-zero part below is also an immediate use of the classical binary SLP for arbitrary Artinian quotients. The modular input here is a maximal-rank theorem for generic equal jets in an arbitrary binary linear series of degree \(<mp\), replacing the larger characteristic bound from applying binary SLP directly.

## 1. Binary equal-length jets

Over characteristic \(p>0\), let \(V\subset k[t]_{\le n}\) be any linear subspace, \(1\le s<p\), and \(n<mp\). At \(m\) geometrically general distinct finite points the simultaneous order-\(<s\) Hasse jets have rank
\[
                             \min\{\dim V,ms\}.                 \tag{1}
\]
It suffices to work after algebraic closure. Put \(r=\min\{\dim V,ms\}\), and take an \(r\)-dimensional subspace with an echelon basis \(f_i\) of distinct leading exponents \(d_i\), with leading coefficients rescaled to one. The family of bases \(T^{d_i}f_i(t/T)\) is polynomial in \(T\), specializes at zero to the monomials \(t^{d_i}\), and for \(T\ne0\) gives the original subspace up to dilation. If an \(r\)-minor for the monomials is nonzero at some distinct points, its determinant polynomial in \(T\) stays nonzero at a suitable \(T\ne0\). Dilation then transfers the nonzero minor to the original subspace (rescaling the evaluation points and multiplying rows and columns by nonzero scalars). Thus it suffices to prove (1) for the \(r\) distinct monomials \(t^{d_i}\).

Give the variables \(\alpha_m,\ldots,\alpha_1\) lexicographic priority in that order. Choose block sizes \(r_m,\ldots,r_1\) recursively: with \(j\) blocks remaining and \(r'\) columns left, the highest remaining block gets \(\lceil r'/j\rceil\) columns, leaving the same rule for \(j-1\). These are balanced sizes and each is \(\le s\). Use the \(r_j\) jet rows of orders \(0,\ldots,r_j-1\) at point \(\alpha_j\). Their entries on a monomial of exponent \(d\) are
\[
                               \binom dh\alpha_j^{d-h}.
\]
The entry is zero if \(h>d\). In the Laplace expansion of the resulting square determinant by row blocks, the coefficient from assigning \(E_j\) of size \(r_j\) to block \(j\) is, up to sign, a product of the block determinants of \(\binom dh\), times the monomial
\[
               \prod_j\alpha_j^{\,\sum_{d\in E_j}d-\binom{r_j}{2}}.
\]
Every exponent there is nonnegative because the assigned exponents are distinct nonnegative integers. Since \(h<p\), \(\binom dh\) is a polynomial in \(d\bmod p\) of degree \(h\) with leading coefficient \(1/h!\). Each block coefficient is therefore a nonzero Vandermonde factor exactly when its residues are distinct.

Each residue occurs at most \(m\) times since \(0\le d\le n<mp\). At a stage with \(j\) blocks remaining and residue multiplicities at most \(j\), a feasible next block must take one exponent from every residue occurring exactly \(j\) times. There are at most \(\lfloor r'/j\rfloor\) such residues and at least \(\lceil r'/j\rceil\) distinct residues altogether. Every choice of the required size \(r_j\) with distinct residues containing all these forced residues is extendible: the remaining multiset has multiplicities at most \(j-1\), and the same two counts establish the induction. In particular, to maximize the highest remaining \(\alpha_j\)-exponent, choose the largest exponent of every forced residue and the largest available residue representatives for the remaining slots. This choice is unique: for each residue its best representative is unique, and the optional representatives are distinct, so only the largest sum's prescribed top list attains the maximum. Recurse on the remainder. Thus the lexicographically largest monomial arising from a nonzero block assignment occurs exactly once and has nonzero coefficient. The determinant is not identically zero, even after imposing that the points be distinct, proving (1).

## 2. Multiplication in binary quotients and Veronese transfer

Let \(B=S/I\) be a binary homogeneous quotient. For \(n\ge ms\), \(n<mp\), and \(1\le s<p\), a geometrically general binary form \(q\) of degree \(m\) satisfies
\[
                        q^s:B_{n-ms}\longrightarrow B_n
                         \quad\text{has maximal rank}.            \tag{2}
\]
Indeed choose its \(m\) distinct roots in a finite affine chart. Reduction to the simultaneous length-\(s\) jets in degree \(n\) has kernel \(q^sS_{n-ms}\). By (1) the cokernel in (2) has dimension \(\max(0,ms-\dim I_n)=\max(0,\dim B_n-\dim S_{n-ms})\). If \(I_{n-ms}=0\) this is exactly the required maximal-rank dimension. If \(I_{n-ms}\ne0\), the Hilbert function of the binary quotient is nonincreasing from degree \(n-ms\), so both the displayed dimension and the required one are zero. To see the monotonicity directly, multiplication of any nonzero binary subspace \(I_j\) by \(u,v\) increases its dimension by at least one: if the two injective images coincided, dehomogenizing would give a nonzero finite-dimensional polynomial space invariant under multiplication by the affine coordinate, which is impossible by highest degree. This gives \(\dim I_{j+1}\ge\dim I_j+1\).

Write \(A=S^{(m)}/J\) and \(B=S/JS\). The multiples involving total degree divisible by \(m\) use coefficients of degree divisible by \(m\); hence \((JS)_{mj}=J_j\) and \(A=B^{(m)}\). For \(0\le i<j\le e<p\), take \(n=mj\) and \(s=j-i\) in (2). The map there is precisely multiplication by the \(s\)-th power of \([q]\in A_1\) from \(A_i\) to \(A_j\). Each rank condition is a nonempty polynomial open condition on \(q\); because there are only finitely many maps with nonzero target, the same general \(q\) works for them all. The tests descend from an algebraic closure, and if \(k\) is infinite a simultaneous nonzero rank-minor polynomial has a nonvanishing \(k\)-point. In characteristic zero, \(B\) is Artinian since it is standard graded and \(B_{m(e+1)}=0\), and the same conclusion is immediate by choosing \(q=\ell^m\) for a classical binary strong Lefschetz element \(\ell\) of \(B\). For finite fields no claim is made here about a rational point of the Lefschetz open set.

## 3. Sharpness

For any \(m\ge1\) and prime \(p\), one may truncate \(S^{(m)}\) after degree \(p\) and keep in degree \(p\) only the monomial \(u^a v^{mp-a}\) with \(0<a<mp\) and \(p\nmid a\) (for instance \(a=1\)). This is a graded quotient, since killing the other top monomials and all higher degrees is an ideal. Its top degree is exactly \(p\). In characteristic \(p\), every degree-one element has zero \(p\)-th power, since all monomials of \(q^p\) in \(S_{mp}\) have \(u\)-exponent divisible by \(p\). The map from degree zero to degree \(p\) fails maximal rank.

For every odd \(p\) and \(m\ge1\), choose \(m\le a\le mp-m\) with \(p\nmid a\), possible by taking one of \(m,m+1\). Set
\[
             B=k[u,v]/(u^{a+1},v^{mp-a+1}),\qquad A=B^{(m)}.
\]
Then \(\dim A_1=m+1\), since neither generator cuts any degree-\(m\) monomial. The binary complete intersection has socle in degree \(mp\) with sole monomial \(u^a v^{mp-a}\). Its perfect pairings in complementary degrees restrict to perfect pairings between the Veronese degrees \(i,p-i\), so \(A\) is Gorenstein with socle degree \(p\). The same Frobenius argument gives failure of strong Lefschetz. For \(m=2\) and primes \(p\ge7\), \(a=5\) gives the explicit ternary complete intersection \(k[X,Y,Z]/(XZ-Y^2,X^3,Z^{p-2})\), with a single quadratic relation, nonsingular conic, and socle degree \(p\).