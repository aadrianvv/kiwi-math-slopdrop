# Weak Lefschetz for codimension-three Gorenstein algebras in socle degrees seven and eight

Proposed proof, 19 December 2026 UTC. Not externally refereed.

**Theorem.** Over every field of characteristic zero, every standard graded Artinian Gorenstein algebra of embedding dimension three and socle degree seven or eight has the weak Lefschetz property.

This settles the next two degrees of the codimension-three question as posed, for example, by [Boij–Migliore–Miró-Roig–Nagel–Zanello, Introduction, Lemma 2.4 and Corollaries 2.5/3.12](https://arxiv.org/pdf/1302.5742), J. Algebra 403 (2014), [DOI](https://doi.org/10.1016/j.jalgebra.2014.01.003). Their methods settle degrees at most six and reduce the general problem to the compressed odd-socle case. [Miró-Roig 2025](https://doi.org/10.1112/blms.70142) and [Javadekar 2026](https://arxiv.org/abs/2608.27232) establish the at-least-three-peaks case, which does not include the compressed socle-seven vector \((1,3,6,10,10,6,3,1)\). Targeted searches for this vector and socle degrees seven and eight did not locate the full result. The general codimension-three conjecture, the next odd socle degree nine, positive characteristic, and the strong Lefschetz property in degrees seven/eight are not asserted here. The argument uses moving apolar kernels, but the low-dimensional skew-polarization and plane-quartic analysis below are different from numerical Hilbert-vector unimodality.

## 1. The moving kernel must be a skew-polarized ternary quartic

The theorem can be checked over \(\mathbb C\): choose a finitely generated field of definition of the Macaulay dual form and embed it in \(\mathbb C\); the relevant nonzero minors descend and the original characteristic-zero field is infinite. By BMMNZ Lemma 2.4 it is enough in degree seven to prove weak Lefschetz for the compressed Hilbert vector above. Write \(A=S/\operatorname{Ann}(F)\) with \(S=\mathbb C[x,y,z]\) acting by constant-coefficient differentiation on a ternary septic \(F\) (use upper-case coordinates for inverse forms when distinction is needed). In particular \(I=\operatorname{Ann}(F)\) satisfies \(I_3=0\) and \(\dim I_4=5\). It suffices that \(L:A_3\to A_4\) be an isomorphism: the quotient by \(L\) is standard graded, so surjectivity propagates upwards, and Gorenstein duality gives injectivity downwards.

For the parameter \(t=(t_1,t_2,t_3)\), put \(L=t_1x+t_2y+t_3z\). Use the perfect pairing to identify \(A_4=A_3^*\). The middle map is a symmetric \(10\times10\) matrix \(B(t)\) linear in \(t\), from the pairing \(u,v\mapsto (Luv)F\). Suppose it is generically of corank \(q>0\). Its kernel Plücker coordinates have a primitive vector of homogeneous polynomial entries of some common degree \(m\): take a nonzero column of the complementary-size compound matrix, with the fixed complementary signs, and divide by its gcd. More explicitly, the rank-\((10-q)\) compound of \(B\) has rank one and is symmetric. It is of the form \(d(t)p(t)p(t)^{\mathsf T}\), where \(p\) represents the exterior line of the row space, with primitive polynomial entries, and \(d\) is rational a priori. For any irreducible divisor one coordinate of \(p\) is a unit at that divisor, so an entry \(d p_i^2\) shows there is no pole. Hence \(d\) is polynomial and complementary Plücker coordinates for the kernel have degree \(m\) with
\[
 2m\le 10-q.
 \tag{1}
\]

The injective catalecticant \(A_3\to\operatorname{Sym}^4 \mathbb C^3,\ g\mapsto gF\) sends the kernel for \(L\) into \(\operatorname{Sym}^4(\ker t)\). In bundle notation over the parameter plane, put \(\mathcal U=\ker[\mathcal O^3\xrightarrow{t}\mathcal O(1)]\). The Plücker vector therefore gives a nonzero section of \((\bigwedge^q\operatorname{Sym}^4\mathcal U)(m)\). The containment holds first generically, hence everywhere since this is a subbundle. A section of \(\operatorname{Sym}^s\mathcal U(a)\) is a polynomial \(G(t,v)\), homogeneous of degrees \((a,s)\), satisfying \(\sum t_i\partial_{v_i}G=0\); it vanishes unless \(a\ge s\). Indeed \(\sum t_i\partial_{v_i}\), \(\sum v_i\partial_{t_i}\), and \(\deg_t-\deg_v\) are the usual \(\mathfrak{sl}_2\) operators on the finite-dimensional total-degree space. A vector killed by the raising operator has nonnegative weight.

Since \(\det\mathcal U=\mathcal O(-1)\), every summand \(\operatorname{Sym}^s\mathcal U\otimes(\det\mathcal U)^j\) in the exterior power has \(s+2j=4q\) and needs twist \(m\ge s+j\ge2q\). Here one uses the usual irreducibles of polynomial \(\mathrm{GL}_2\) representations, or decomposes into \(\mathrm{SL}_2\) irreducibles and tracks the scalar weight \(4q\). This contradicts (1) if \(q\ge3\). For \(q=2\), the exterior square of \(\operatorname{Sym}^4\) is \((\operatorname{Sym}^6\otimes\det)\oplus(\operatorname{Sym}^2\otimes\det^3)\): the weights give dimensions \(7+3\), or this follows from the alternating terms of Clebsch–Gordan. Thus \(m\ge5\), again contradicting (1). We have \(q=1\) and \(m=4\).

Write the homogeneous degree-four polynomial kernel vector as \(g(t)\in S_3\). Then \(G(t,v)=g(t)F(v)\) has bidegree \((4,4)\) and is killed by the raising operator above. Weight zero makes it invariant under the entire \(\mathrm{SL}_2\) acting on the pair \(t,v\). It follows that
\[
                       G(t,v)=P(t\times v)
 \tag{2}
\]
for a nonzero ternary quartic \(P\). For an elementary descent, all pairs with the same nonzero \(w=t\times v\) are ordered bases of \(w^\perp\) with the same exterior product and form an \(\mathrm{SL}_2\)-orbit. On \(w_3\ne0\) a section is \(t=(1,0,-w_1/w_3)\), \(v=(0,w_3,-w_2)\); permute coordinates on the other patches. The resulting rational function of \(w\) is regular outside the origin, hence polynomial (a denominator in lowest terms could not have its divisor contained in one point). Homogeneity gives degree four.

Let \(M(P)\) be the \(15\times15\) ordinary coefficient matrix of \(P(t\times v)\), rows indexed by degree-four monomials of \(t\) and columns by those of \(v\). Let \(E\subset\operatorname{Sym}^4\mathbb C^3\) be the span of its coefficient polynomials in \(v\); in particular \(\dim E=\operatorname{rank}M(P)\le10\). Write \(K_4(P)=E^\perp\subset S_4\) under differentiation. Equivalently, the matrix of \(S_4\to\mathbb C^{15}\) defining \(K_4(P)\) multiplies the column of exponent \(\alpha\) of \(M(P)\) by \(\alpha!\). Since \(E\subset A_4^*\), 
\[
               I_4\subset K_4(P),\qquad \operatorname{rank}M(P)=10\ \Longrightarrow\ I_4=K_4(P).
 \tag{3}
\]
These statements are invariant under coordinates: \((At)\times(Av)=(\det A)A^{-\mathsf T}(t\times v)\), and \(A\mapsto(\det A)A^{-\mathsf T}\) is onto \(\mathrm{GL}_3(\mathbb C)\) (choose the required scalar square root). Thus we may change coordinates and scale \(P\) in a normal form. Rank cannot increase under a limit of such changes.

## 2. A smooth flex or bitangent of \(P\) is enough

All fixed-form ranks used here and below are certified by a short expansion/elimination program (Appendix); the variable-parameter steps are explained explicitly.

**Hyperflex.** If the plane curve of \(P\) has a smooth point at which the tangent has contact four, choose it to be \([0:0:1]\) with tangent \(x=0\). Rescale so \(P(0,y,z)=y^4\) and \(xz^3\) has coefficient one. Weights \((-3,0,1)\) on \(x,y,z\) give highest-weight limit \(xz^3+y^4\), of skew-polarization rank at least eleven. This contradicts (3).

**Ordinary flex.** If a smooth point has tangent contact exactly three, put the point at \([0:0:1]\) and its tangent at \(x=0\), with the residual intersection at \([0:1:0]\). Rescale so the leading form for weights \((-2,0,1)\) is \(P_0=xz^3+y^3z\). It has rank ten. In order of decreasing weight, the possible lower terms are
\[
     xyz^2;\quad xy^2z;\quad xy^3,\ x^2z^2;\quad x^2yz;\quad x^2y^2;\quad x^3z;\quad x^3y;\quad x^4 .
\]
The tangent condition for \(P_0+\epsilon D\) in the rank-at-most-ten locus is that the bilinear form of \(M(D)\) vanish on \(\ker M(P_0)\times\ker M(P_0)\), as follows by eliminating an invertible ten-row block. The same condition applies to the first nonzero lower-weight term of a degeneration, by reading the first nonzero Taylor coefficient of the Schur complement. To compute it with ordinary differential operators, a basis for \(K_4(P_0)\) is
\[
 z^4,\ y^2z^2,\ xz^3-y^3z,\ 4xyz^2+y^4,\ 3x^2z^2+2xy^3 .
 \tag{4}
\]
Multiply each coefficient by its monomial factorial before feeding it to the coefficient matrix on both sides. The following entries of the resulting restricted \(M(D)\), in this order of basis, suffice:
\[
\begin{array}{c|c|r}
D&\text{entry}&\text{value}\\ \hline
xyz^2&(5,5)&-288\\
xy^3&(4,5)&-288\\
x^2z^2&(4,5)&96\\
x^2yz&(3,5)&144\\
x^2y^2&(2,5)&48\\
x^3z&(3,4)&-288\\
x^3y&(1,5)&-288\\
x^4&(1,4)&576
\end{array}
\]
Thus the \(xyz^2\) term is absent. A shear of \(y\) by a multiple of \(x\) removes the \(xy^2z\) term without changing higher weights. The two next coefficients, \(c\,xy^3+d\,x^2z^2\), satisfy \(d=3c\); a shear of \(z\) by a multiple of \(x\) removes both without changing higher weights. All remaining weights are distinct, and the corresponding monomial is not tangent by the same table, so they are absent. Therefore \(P\) is equivalent to \(P_0\). By (3), (4) are in \(I_4\). Modulo their ideal \(z^3\) annihilates all quadrics: the factors containing \(z\) or \(y^2\) are immediate; \(xz^3=y^3z\), compared after multiplication with \(4xyz^2=-y^4\) and \(3x^2z^2=-2xy^3\), gives \(xy z^3=x^2 z^3=0\). Hence \(z^3S_4\subset I_7\), so \(z^3\in I_3\) by the perfect pairing, a contradiction.

**Ordinary bitangent at two distinct smooth points.** With tangent \(z=0\), normalize
\[
 P=x^2y^2+z(x^3+y^3)+z^2(Ax^2+Bxy+Cy^2)+z^3(Dx+Ey)+F_0z^4 .
 \tag{5}
\]
The distinct points are the coordinate points of \(z=0\). Smoothness makes the \(x^3z,y^3z\) coefficients nonzero, and separate coordinate rescalings set them to one after making the first coefficient one. Shearing \(x,y\) by multiples of \(z\) removes the other two coefficients of \(z\). In \(M(P)\), the highest anti-diagonal by \(z\)-degree comes from \(x^2y^2\). Pivot on the nine monomials
\[
 z^4,\ yz^3,\ xz^3,\ y^2z^2,\ xyz^2,\ x^2z^2,\ xy^2z,\ x^2yz,\ x^2y^2 .
\]
The invertible nine-by-nine matrix has exactly the indicated constant anti-diagonal blocks: each pivot monomial is paired with its unique nonzero partner in \(M(x^2y^2)\), and ordering rows by decreasing \(z\)-degree and columns by their partners makes the matrix triangular by these blocks. The residual Schur matrix \(R\), in order \(y^3z,y^4,xy^3,x^3z,x^3y,x^4\), has entries
\[
 R_{11}=R_{44}=-9/4,\quad R_{14}=B-9/4,\quad R_{12}=0,\quad R_{23}=9/4+7B/4 .
 \tag{6}
\]
They follow by elimination and are independently checked symbolically in the Appendix. Rank at most one would require \(R_{14}^2=R_{11}R_{44}\), or \(B=0,9/2\). It would also force the second row to vanish, since \(R_{11}\ne0\) and \(R_{12}=0\), giving \(B=-9/7\). Impossible. So (5) has rank at least eleven.

## 3. Every irreducible plane quartic has one of these contacts

The following argument also handles rational singular quartics. Let \(C\) be irreducible, with normalization genus \(g\). The plane-line series pulls back to a basepoint-free \(g^2_4\), with ramification weight \(\nu+\tau-3\) at a branch of multiplicity \(\nu\) and tangent contact \(\tau\). Its total weight is \(3(4+2g-2)=6+6g\): the Wronskian of three sections and their first two derivatives is a section of the cube of the line-series bundle times the cube of the canonical bundle, and local vanishing orders \(0,\nu,\tau\) give that weight in characteristic zero.

The weight over a singular point is at most twice its local \(\delta\) invariant, strictly less if \(\delta\ge2\). To check this, an irreducible quartic has multiplicity at most three at any point. At a transverse node the two smooth branches have contact at most three (the other branch consumes one), so total weight at most two. If the two smooth branches have a common tangent, both contacts equal two by Bézout and their weight is zero. A single multiplicity-two branch has weight at most three; for \(\delta=1\) it is an ordinary cusp, contact three and weight two. For total multiplicity three, \(\delta\ge3\), so \(\delta=3\) by the genus formula. This uses the elementary local inequalities \(\delta_{\text{branch}}\ge\binom{\nu}{2}\) (blowup) and intersection multiplicity of two branches at least the product of their multiplicities, together with the sum formula for \(\delta\). Three smooth branches must then be pairwise transverse and have contact at most two. Two branches must be an ordinary cusp and a transverse smooth branch, with contacts at most three and two respectively. A single multiplicity-three branch has contact four and weight four. In all these cases the asserted strict bound holds.

If there is no smooth flex, the total weight is at most \(2\sum\delta=2(3-g)\), hence equality holds, \(g=0\), and there are exactly three ordinary nodes or cusps. Each node branch has tangent contact three. Let \(n\) be the number of nodes and \(c=3-n\) the number of cusps. The dual curve has degree \(12-2n-3c=6-c\), by a generic polar (the contributions at a node and ordinary cusp are respectively two and three). The Gauss map in characteristic zero is birational onto the dual curve: at a general tangent-line image, its dual tangent recovers the original point by differentiating the tangent incidence. Thus the dual normalization has genus zero. For a branch with local orders \((\nu,\tau)\), the dual slope and intercept have orders \((\tau-\nu,\tau)\) by differentiation. All smooth nonflex branches of \(C\) and all original cuspidal branches give smooth branches of the dual. The \(2n\) node branches give ordinary dual cusps \((2,3)\), at distinct places unshared with others: a tangent at such a branch consumes all four intersections at the original node; an original cusp tangent consumes three and cannot be tangent to another point. The arithmetic genus of a degree \(6-c\) plane curve exceeds \(2n\) for \(c=0,1,2,3\) (the excesses are \(4,2,1,1\)). Some dual singularity must therefore identify two smooth branches coming from distinct original smooth nonflex points. This is an ordinary bitangent. The preceding section consequently rules out every irreducible \(P\).

## 4. Reducible quartics that are not binary

All forms are over \(\mathbb C\). The rank conclusions for the fixed forms displayed in this section are included in the exact Appendix certificate.

**An irreducible cubic and a line.** Every smooth cubic has nine ordinary flexes, for instance by the same Wronskian count in degree three and genus one; not all are on the added line. A nodal cubic can be put in form \(x^3+y^3+xyz\): put the node at \([0:0:1]\) with transverse tangent cone \(xy\), shear \(z\) to remove mixed binary cubics and rescale the two nonzero pure cubic terms. Three distinct smooth flexes are the points on \(z=0\) (their tangents have contact three, equivalently substitute them in its Hessian). Unless the added line is \(z=0\), there is an ordinary flex of the quartic off the line. In the exceptional case the form is \(z(x^3+y^3+xyz)\), whose rank is at least fourteen. A cuspidal irreducible cubic has form \(xz^2+y^3\): put the cusp at \([1:0:0]\) with tangent \(z=0\), shear \(y\) by \(z\) and then \(x\) by \(y,z\), and rescale. The smooth flex \([0:0:1]\) is on the added line only if that line has equation \(ax+by=0\). Diagonal rescalings preserving the cubic up to scalar reduce that factor to \(x,y,\) or \(x+y\); their ranks are respectively at least \(13,12,13\). This handles the cubic factor.

**Two irreducible conics.** A double nonsingular conic is equivalent to \((xy+z^2)^2\) of rank fifteen. For two distinct conics, a common tangent touching at distinct points is an ordinary bitangent of the union: neither contact can be on the other conic, by its degree two. If every common tangent touches at the same point on the two conics, all four dual intersections are shared contacts. At a shared contact the original and dual intersection multiplicities are the same. In coordinates tangent to the two graphs \(y=f_i(x)\), their second derivatives are nonzero. The inverse functions \(x_i(m)\) to the slopes \(f_i'(x)\) differ at order one less than the original contact order. Their dual intercepts \(f_i(x_i(m))-m x_i(m)\) have derivatives \(-x_i(m)\), proving the equality of intersection orders. Therefore the original conics meet either with two contacts of order two or with one of order four, with no remaining intersections. In the first case, take \(z=0\) to be the secant joining the two points; in the second, take it as the common tangent. The restriction of \(z^2\) to the first conic has the same divisor as the second conic, hence the second is a linear combination of the first and \(z^2\). In the tangent case normalize the pair to \(xz+y^2\) and \(xz+y^2+b z^2\); the substitution \(x\mapsto t^{-1}x,\ z\mapsto tz\) degenerates their product to a double conic. In the secant case the form is
\[
 P=(xy+z^2)(xy+c z^2),\qquad c\ne0.
\]
To see rank at least eleven, use monomial weight \(i-j\) for \(x^i y^j z^k\); the matrix pairs weights \(w,-w\). The weight-zero block in order \(z^4,xyz^2,x^2y^2\) is
\[
 \begin{pmatrix}0&0&1\\0&4&2(1+c)\\1&2(1+c)&6c\end{pmatrix}
\]
of rank three. The weight-one to weight-minus-one block is \(\begin{pmatrix}0&-2\\-2&-(1+c)\end{pmatrix}\), of rank two; the weight-two to weight-minus-two block has entry \(1\), and the weight-four to weight-minus-four block has entry \(c\). Counting their transposes gives at least \(3+4+2+2=11\).

**An irreducible conic and two lines.** A double line times a conic is, according as the line is secant or tangent, \(z^2(xy+z^2)\) or \(z^2(xz+y^2)\). The former has rank at least twelve. The latter has rank at least ten, and \(K_4(P)\) contains \(z^4,xz^3,yz^3\). Under our rank-at-most-ten assumption, (3) then gives \(z^3S_1\subset I_4\), so the class of \(z^3\) lies in the socle and must be zero below degree seven, contrary to \(I_3=0\).

For distinct lines \(x=0,y=0\), if their intersection is on the conic, its equation is \((ax+by)z+q_2(x,y)\). Shearing \(z\) by linear terms and rescaling gives \(xz+y^2\) when one line is tangent, or \((x+y)z+xy\) when both are secant; nondegeneracy makes the residual binary term nonzero. Both products with \(xy\) have rank at least twelve. If their intersection is off the conic, complete the square in \(z\) to obtain the conic \(z^2+a x^2+bxy+c y^2\). Both lines tangent means \(a=c=0,b\ne0\), yielding \(xy(z^2+xy)\) of rank at least thirteen. With one tangent line the form degenerates to this one by an opposite rescaling of \(x,y\) eliminating the one remaining pure square, preserving \(xy\) and \(z\). If both \(a,c\) are nonzero, rescale to
\[
 P=xy(z^2+x^2+bxy+y^2).
\]
Exchange \(x,y\) and change the sign of \(z\); the commuting involutions split the coefficient bilinear form into four blocks. In the even-\(z\), exchange-odd block, the two vectors \(y^2z^2-x^2z^2,\ xy^3-x^3y\) give the submatrix \(\begin{pmatrix}-2b&2\\2&0\end{pmatrix}\) of rank two. In the even-\(z\), exchange-even block, the submatrix on \(z^4,xyz^2,xy^3+x^3y,x^2y^2\) has rows \((0,0,-2,b),(0,4b,0,2),(-2,0,0,0),(b,2,0,0)\), of rank four. In the odd-\(z\) blocks use respectively the differences and sums of the three exchanged pairs \((yz^3,xz^3),(y^3z,x^3z),(xy^2z,x^2yz)\). The determinants are \(2(6+4b)^2-8\) and \(8-2(6-4b)^2\). Both have at least rank two and their determinants have disjoint zero sets. Thus the two odd blocks have total rank at least five, giving at least eleven overall. These blocks are computed in the ordinary monomial coefficient convention (opposite signs of transposed bases do not affect rank).

**Only line factors.** If the form is not binary and there is a repeated line, it is equivalent to \(x^2yz\). Its rank is at least ten, and \(K_4(P)\) contains \(x^4,x^3y,x^3z\); (3) contradicts \(I_3=0\) as for the tangent double line above. Four distinct lines with no triple concurrence give \(xyz(x+y+z)\) of rank at least eleven. With exactly three concurrent, the form is \(xyz(x+y)\), of rank at least ten. The following five independent quartics are in \(K_4(P)\), so the rank is exactly ten:
\[
 x^4,\ y^4,\ z^4,\quad A=2x^3y+3x^2y^2+2xy^3,\quad
 B=2x^3z+3x^2yz-3xy^2z-2y^3z .
\]
They generate all of \(S_7\) in degree seven. Indeed modulo the pure fourth powers, the only degree-seven monomials have exponents that are permutations of \((3,3,1)\) or \((3,2,2)\). The monomial \(x^3y^3z\) is killed by \(x^2zA\), and \(x^3y^2z^2,x^2y^3z^2\) by \(xz^2A,yz^2A\) (the two-by-two determinant is \(5\) up to sign). For the three remaining monomials \(x^3yz^3,xy^3z^3,x^2y^2z^3\), the relations \(z^3 A,xz^2 B,yz^2 B\) have determinant \(-75\). By (3) this would give \(A_7=0\), impossible. Arrangements with all lines concurrent are binary and are treated next.

## 5. Binary forms and completion of the proof

Suppose \(P\) is binary. After a fixed invertible binary rotation write
\[
 P(t\times v)=Q(t_3X-t_1Z,\ t_3Y-t_2Z)
\]
for a binary quartic \(Q\), with inverse variables \(v=(X,Y,Z)\). By expansion, the span \(E\) of the coefficient forms in \(v\) is the direct sum in \(Z\)-degree \(j\) of \(Z^j\) times the order-\(j\) binary derivatives of \(Q\). Hence \(K_4(P)\) is precisely the degree-four part of the binary apolar ideal of \(Q\) extended to \(S\).

If \(Q\) has two essential variables, its apolar algebra is the binary complete intersection \((2,4)\) or \((3,3)\), by symmetry and the second apolar entry (a codimension-two Gorenstein ideal is a complete intersection). In the first case the degree-four extension has dimension seven and contains \(qS_2\) for a nonzero binary quadric \(q\). Thus \(\dim(I_4\cap qS_2)\ge4\), and the polar quintic \(qF\) has second apolar entry at most two. By Macaulay growth and degree-five duality its embedding dimension is at most two, giving some nonzero linear \(p\) with \(pqF=0\), against \(I_3=0\). In the \((3,3)\) case the extended degree-four ideal is \(q_1S_1+q_2S_1\) of dimension six. Each nonzero \(q\in\langle q_1,q_2\rangle\) therefore gives a quartic \(qF\) with at most one essential variable by (3), since multiplication \(qS_1\to A_4\) has rank at most one. But \(q\mapsto qF\) is injective on cubics, and a two-dimensional linear space cannot consist of pure fourth powers and zero: the sum of two independent powers is not a pure power. This too is impossible.

Finally, if \(P\) is a pure power, take \(E\) to be all binary quartics in \(X,Y\). The moving \(G(t,v)\)'s are pure powers whose support points sweep that line. Products \(g(t)g(t')\) for distinct support points are annihilated by all of \(A_1\), since the two linear annihilators span \(A_1\). Their degree is six, below the socle, so all are zero by density and hence the corresponding subspace of \(A_3\) is square-zero. Its annihilator in \(S_3\) consists of all cubics divisible by \(z\): test against \(S_1\) using the perfect degree-\((6,1)\) pairing, and use that \(E\) is the full binary quartic space. Square-zero now implies that \(E\) is contained in the span of the six second derivatives of the sextic \(H=F_Z\).

Here is the one-normal-variable obstruction to that containment. Modulo binary quartics these six columns would have rank at most one. If the highest \(Z\)-degree \(m\) of \(H\) is \(2,3,\) or \(4\), a tangential second derivative has leading \(Z\)-degree \(m\) and a mixed derivative leading degree \(m-1\). Both leading parts are nonzero by positive tangential degrees and are independent after projection. If \(m=5\), use a mixed column of degree four and the pure normal second derivative of degree three. If \(m=6\), a shear of \(Z\) by a binary linear form removes the degree-five part without altering the hypotheses. The projected \(H_{ZZ}\) has degree four. All projected mixed derivatives have degree at most three and must vanish, eliminating every component of degree \(2,\ldots,4\). The projected tangential second derivatives now have degree at most one and must also vanish, eliminating degree one. The remaining binary rank is at most three. If \(m=1\), the nonzero normal-degree-one coefficient gives at least one projected tangential direction, so the binary part of the span has at most two dimensions from combinations of the three tangential columns, two from mixed columns, and zero from the pure normal second derivative. If \(m=0\) only the three tangential columns contribute. In no case is the binary rank five. This excludes the last form \(P\).

The middle map is therefore an isomorphism for general \(L\) in the compressed socle-seven case. BMMNZ Lemma 2.4 gives every socle-seven algebra, and their Corollary 2.5 gives every socle-eight algebra in embedding dimension at most three (the lower embedding dimensions have WLP). Thus the theorem follows.

## Appendix. Exact finite certificates

The following standalone JavaScript checks all fixed-form rank lower bounds by expanding the sixteen terms from the four signed cross-product factors and eliminating modulo 101. This certifies the characteristic-zero lower bounds, since the matrices have integer entries. It also checks the stated kernel vectors and flex entries exactly over the integers and the bitangent Schur identities symbolically over the rationals. The parameter-dependent lower bounds in §4 are already explicit small matrices.

```js
"use strict";
// M(P) of P(t2 v3-t3 v2, t3 v1-t1 v3, t1 v2-t2 v1).
const exp = d => { const out = []; for (let i=0;i<=d;i++) for (let j=0;j<=d-i;j++) out.push([i,j,d-i-j]); return out; };
const e4=exp(4), e3=exp(3), e7=exp(7), key=a=>a.join(",");
const index=(E)=>new Map(E.map((a,i)=>[key(a),i])), i4=index(e4),i7=index(e7);
const zero=(h,w)=>Array.from({length:h},()=>Array(w).fill(0));
const pos=[[1,2],[2,0],[0,1]];
const tensors=e4.map(a=>{
  const M=zero(15,15), slots=[];
  a.forEach((v,i)=>{for(let j=0;j<v;j++) slots.push(pos[i]);});
  for(let mask=0;mask<16;mask++){
    const L=[0,0,0],V=[0,0,0]; let s=1;
    slots.forEach(([i,j],k)=>{if((mask>>k)&1){L[j]++;V[i]++;s=-s;}else{L[i]++;V[j]++;}});
    M[i4.get(key(L))][i4.get(key(V))]+=s;
  }
  return M;
});
const tensor=e=>tensors[i4.get(e)];
const fac=[1,1,2,6,24], factorial=a=>a.reduce((v,k)=>v*fac[k],1);
const nums=P=>{
  const A=zero(15,15);
  for(const [a,c] of P) tensor(a).forEach((row,i)=>row.forEach((v,j)=>A[i][j]+=c*v));
  return A;
};
const mod=x=>((x%101)+101)%101, ok=(b,msg)=>{if(!b)throw Error(msg);};
const inv=x=>{let y=1,k=99;while(k){if(k&1)y=mod(y*x);x=mod(x*x);k>>=1;}return y;};
function rank(Q) {
  const A=Q.map(r=>r.map(mod)); let h=0;
  for(let j=0;j<A[0].length&&h<A.length;j++){
    let i=h; while(i<A.length&&!A[i][j])i++; if(i===A.length)continue;
    [A[i],A[h]]=[A[h],A[i]]; const u=inv(A[h][j]);
    for(let k=h+1;k<A.length;k++) if(A[k][j]){
      const q=mod(A[k][j]*u); for(let l=j;l<A[0].length;l++)A[k][l]=mod(A[k][l]-q*A[h][l]);
    }
    h++;
  }
  return h;
}
const a="1,0,3",b="0,3,1",c="0,2,2",d="2,1,1",e="1,2,1",f="1,1,2",h="2,2,0";
const table=[
 ["hyperflex",11,[[a,1],["0,4,0",1]]],
 ["ordinary flex limit",10,[[a,1],[b,1]]],
 ["nodal cubic with flex line",14,[["3,0,1",1],[b,1],[f,1]]],
 ["cuspidal cubic times x",13,[["2,0,2",1],["1,3,0",1]]],
 ["cuspidal cubic times y",12,[[f,1],["0,4,0",1]]],
 ["cuspidal cubic times x+y",13,[["2,0,2",1],["1,3,0",1],[f,1],["0,4,0",1]]],
 ["double conic",15,[[h,1],[f,2],["0,0,4",1]]],
 ["conic with secant double line",12,[[f,1],["0,0,4",1]]],
 ["conic with tangent double line",10,[[a,1],[c,1]]],
 ["conic with two lines crossing on it, one tangent",12,[[d,1],["1,3,0",1]]],
 ["conic with two secants crossing on it",12,[[d,1],[e,1],[h,1]]],
 ["conic with two distinct tangents",13,[[f,1],[h,1]]],
 ["four distinct lines, no concurrence of three",11,[[d,1],[e,1],[f,1]]],
 ["four distinct lines, concurrence of three",10,[[d,1],[e,1]]],
 ["double line with two other nonconcurrent lines",10,[[d,1]]],
];
for(const [name,r,P] of table)ok(rank(nums(P))===r,name);
function differential(v){return v.map(([a,c])=>[i4.get(a),c*factorial(e4[i4.get(a)])]);}
function annihilates(P,operators){
  const A=nums(P);
  for(const q of operators){const Q=differential(q);for(const row of A)ok(Q.every(([i])=>i>=0)&&!Q.reduce((s,[i,v])=>s+row[i]*v,0),"quartic kernel");}
}
const Kflex=[[["0,0,4",1]],[["0,2,2",1]],[["1,0,3",1],["0,3,1",-1]],
             [["1,1,2",4],["0,4,0",1]],[["2,0,2",3],["1,3,0",2]]];
annihilates([[a,1],[b,1]],Kflex);
annihilates([[a,1],[c,1]],[[["0,0,4",1]],[["0,1,3",1]],[["1,0,3",1]]]);
annihilates([[d,1]],[[["4,0,0",1]],[["3,0,1",1]],[["3,1,0",1]]]);
const K3=[[["4,0,0",1]],[["0,4,0",1]],[["0,0,4",1]],
          [["3,1,0",2],["2,2,0",3],["1,3,0",2]],
          [["3,0,1",2],["2,1,1",3],["1,2,1",-3],["0,3,1",-2]]];
annihilates([[d,1],[e,1]],K3);
const J7=K3.flatMap(q=>e3.map(u=>{
  const v=Array(36).fill(0);
  for(const [a,c] of q){const E=e4[i4.get(a)].map((t,j)=>t+u[j]);v[i7.get(key(E))]+=c;}
  return v;
}));
ok(rank(J7)===36,"degree-seven ideal span");
function bilinear(P,u,v){const M=nums(P);return u.reduce((s,[i,a])=>s+a*v.reduce((t,[j,b])=>t+b*M[i][j],0),0);}
const H=Kflex.map(differential);
for(const [t,i,j,v] of [[f,5,5,-288],["1,3,0",4,5,-288],["2,0,2",4,5,96],
                        [d,3,5,144],[h,2,5,48],["3,0,1",3,4,-288],["3,1,0",1,5,-288],["4,0,0",1,4,576]])
  ok(bilinear([[t,1]],H[i-1],H[j-1])===v,"flex tangent table");
// Exact rational symbolic arithmetic for the six-by-six Schur complement.
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function rat(n,d=1n){if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return [n/g,d/g];}
const qa=([a,b],[c,d])=>rat(a*d+b*c,b*d),qm=([a,b],[c,d])=>rat(a*c,b*d);
function sum(A,B,c=[1n,1n]){const U={...A};for(const k in B){const v=qa(U[k]||[0n,1n],qm(B[k],c));if(v[0])U[k]=v;else delete U[k];}return U;}
function times(A,B){let U={};for(const x in A)for(const y in B){const k=[...x+y].sort().join("");U=sum(U,{[k]:qm(A[x],B[y])});}return U;}
const BT=Array.from({length:15},()=>Array.from({length:15},()=>({})));
for(const [t,k] of [[h,""],["3,0,1",""],[b,""],["2,0,2","A"],[f,"B"],[c,"C"],[a,"D"],["0,1,3","E"],["0,0,4","F"]])
  tensor(t).forEach((row,i)=>row.forEach((v,j)=>{if(v) BT[i][j]=sum(BT[i][j],{[k]:[BigInt(v),1n]});}));
const ip=tensor(h),rows=e4.map((_,i)=>i).filter(i=>ip[i].some(Boolean)).sort((i,j)=>e4[j][2]-e4[i][2]);
const cols=rows.map(i=>ip[i].findIndex(Boolean));
const rest=["0,3,1","0,4,0","1,3,0","3,0,1","3,1,0","4,0,0"].map(k=>i4.get(k));
for(let t=0;t<rows.length;t++){
  const i=rows[t],j=cols[t],P=BT[i][j];
  ok(Object.keys(P).length===1&&P[""],"constant bitangent pivot");
  const s=rat(-P[""][1],P[""][0]);
  for(const u of [...rows.slice(t+1),...rest]) for(const v of [...cols.slice(t+1),...rest])
    BT[u][v]=sum(BT[u][v],times(BT[u][j],BT[i][v]),s);
}
for(const [i,j,V] of [[0,0,{"":[-9n,4n]}],[3,3,{"":[-9n,4n]}],[0,3,{"":[-9n,4n],"B":[1n,1n]}],
                       [0,1,{}],[1,2,{"":[9n,4n],"B":[7n,4n]}]])
  ok(!Object.keys(sum(BT[rest[i]][rest[j]],V,[-1n,1n])).length,"bitangent Schur identity");
console.log("PASS: fixed ranks",table.map(([name,r])=>name+"="+r).join("; "),"; exceptional kernels, degree-seven span, flex tangent and bitangent Schur identities.");
```
