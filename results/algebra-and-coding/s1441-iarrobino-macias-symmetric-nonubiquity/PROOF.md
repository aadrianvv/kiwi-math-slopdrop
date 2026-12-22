# Non-ubiquity of local Gorenstein symmetric decompositions

**Theorem.** Over every field and in every embedding dimension \(r\ge3\), an Artinian local Gorenstein algebra \(A\) can have a pair of initial symmetric Hilbert rows \((H_A(0),H_A(1))\) that is never the complete symmetric decomposition of any Artinian local Gorenstein algebra \(B\). The example has socle degree eight for \(r=3\) and may already have socle degree six for \(r=4\). In the latter instance even the sum \(H_A(0)+H_A(1)=(1,4,3,4,5,2,1)\) is not the Hilbert function of any such algebra.

This proves the non-ubiquity conjecture posed in [Iarrobino–Macias Marques, 2018 preprint, Question 1(b) and Question 2.24](https://arxiv.org/pdf/1812.03586#page=50), published as [J. Pure Appl. Algebra 225 (2021), 106496](https://doi.org/10.1016/j.jpaa.2020.106496). Their §1.8, Example 1.48 and Theorem 1.49 in the preprint give partial non-ubiquity: the prohibited completion there has an additional restriction on its dual generator. Their later [2021 preprint, pp. 7, 36 and Question 3.19](https://arxiv.org/pdf/2112.14664#page=39) still leaves unrestricted non-ubiquity open; its non-realizability examples do not give a realizable partial decomposition. We remove every restriction on the proposed completing dual generator. The later question also asks for the least possible embedding dimension; the theorem gives at most three; the separately proved [binary companion](iarrobino-macias-nonubiquity-minimum-embedding-dimension.md) proves the exact minimum three.

We use the usual equicharacteristic category with residue field \(k\). All dual powers below are divided powers; evaluation takes the constant term after contraction. In particular no characteristic restriction or infinitude of the field enters.

## 1. The first row from the two leading terms

Let \(A=k[[x,y,z_1,\ldots,z_s]]/\operatorname{Ann}F\), with socle degree \(j=2m\), \(m\ge3\). A subscript on \(F\) denotes its homogeneous component. Let \(P=k[x,y]\), and let \(D\) denote the binary divided-power module. Suppose \(H(0)\) is the compressed binary row, \(H(0)_i=\min(i+1,2m-i+1)\) for \(0\le i\le2m\). Then \(F_{2m}=g\in D_{2m}\) after a linear coordinate change: the embedding dimension of the graded apolar algebra of \(F_{2m}\) is \(2\), so choose the \(z_a\) to span its linear annihilator. The binary catalecticant is injective in degrees \(i\le m\) and in degree \(m\) is an isomorphism \(P_m\to D_m\). Write \(J=(z_1,\ldots,z_s)\) in the full polynomial ring.

For clarity, if \(\mathfrak m\) is the maximal ideal of \(A\), the filtration \(C(a)_i\subset \mathfrak m^i/\mathfrak m^{i+1}\) is the image of \(\mathfrak m^i\cap(0:\mathfrak m^{j+1-a-i})\), and \(Q(a)_i=C(a)_i/C(a+1)_i\). For \(i\le m\), there is an exact image formula
\[
  H(1)_i
  =\dim_k \operatorname{im}\left[
    J_i\longrightarrow
     \left(k_{\mathrm{DP}}[X,Y,Z_1,\ldots,Z_s]\right)_{2m-i-1}/(P_{i+1}\circ g),
    \quad p\longmapsto p\circ F_{2m-1}\right].                                      \tag{1}
\]
Indeed an element of order at least \(i\) annihilates \(\mathfrak m^b\) exactly when its contraction on \(F\) has degree less than \(b\). Thus a degree-\(i\) representative in \(C(1)_i\) must contract \(g\) to zero, which says \(p\in J_i\). It represents \(C(2)_i\) if and only if a degree-\((i+1)\) change in its lift cancels the next contraction, exactly the quotient in (1). This also shows that choices already representing zero in \(\mathfrak m^i/\mathfrak m^{i+1}\) do not affect the formula.

Suppose now \(H(1)_{m-1}=0\). Since \(P_m\circ g=D_m\), (1) says that all degree-\((m-1)\) derivatives with at least one \(z\) are binary on \(F_{2m-1}\). If a monomial of \(F_{2m-1}\) had at least two transverse factors, reserve one such factor and choose a degree-\((m-1)\) submonomial of the remaining factors containing a transverse factor. Its contraction produces a nonbinary monomial, and for this fixed derivative distinct dual monomials cannot cancel. Consequently
\[
      F_{2m-1}=g'+\sum_a Z_a b_a,\qquad g'\in D_{2m-1},\quad b_a\in D_{2m-2}.
\]
In particular (1) for \(i=m-2\) becomes the dimension of the image of
\[
     (p_a)_a\in\bigoplus_a P_{m-3}\longmapsto
     \sum_a p_a\circ b_a \pmod {P_{m-1}\circ g}\quad \text{in }D_{m+1}.               \tag{2}
\]

## 2. The Schur complement and a two-dimensional obstruction

Under the preceding hypotheses we claim
\[
               H(2)_{m-1}=0 \quad\Longrightarrow\quad H(1)_{m-2}\le1.                 \tag{3}
\]
Let \(V=P_m\) with the nondegenerate symmetric pairing
\(\langle u,v\rangle=(uv\circ g)(0)\). For \(r\in P_{m-2}\) define \(L_a(r)\in V\) by
\[
              \langle L_a(r),v\rangle=(r v\circ b_a)(0)\qquad(v\in V).
\]
The polynomial \(u_a(r)=z_a r-L_a(r)\) contracts \(F\) to degree at most \(m-1\): its degree-\(m\) piece was canceled by construction and the degree-\((m+1)\) piece already vanishes. It therefore represents a class in \(C(2)_{m-1}\). If \(H(2)_{m-1}=0\), this class can be represented by an element of \(\mathfrak m^{m-1}\) annihilating \(\mathfrak m^{m-1}\) (the definition of \(C(3)_{m-1}\)). The change of lift belongs to \(\mathfrak m^m\) and hence is killed by \(u_b(s)\) for every \(s\in P_{m-2}\). Thus the product of the original two classes vanishes in \(A\). Taking its constant contraction against \(F\) gives the Schur-complement equation
\[
        \langle L_a(r),L_b(s)\rangle
        =(z_a z_b r s\circ F_{2m-2})(0) .                                            \tag{4}
\]
Indeed the two cross terms and the final term use only degrees \(2m-1\) and \(2m\) and combine to minus the indicated pairing. The right side in (4) has no restriction beyond using the product \(rs\); in particular all coefficients of \(F_{2m-2}\) are allowed.

On \(V\oplus V\) use the nondegenerate alternating form
\(\omega((U,V_1),(U',V'_1))=\langle U,V'_1\rangle-\langle V_1,U'\rangle\).
The subspace \(M=\{(xq,yq):q\in P_{m-1}\}\) is isotropic by commutativity and has dimension \(m\). Since \(\dim(V\oplus V)=2m+2\), \(M^\perp/M\) is nondegenerate alternating of dimension two. For every \(a,p\in P_{m-3}\), the vector \((L_a(xp),L_a(yp))\) lies in \(M^\perp\): pairing with \((xq,yq)\) exchanges \(xy\) between two factors. And (4) applied to \(xp,yq\) and \(yp,xq\) makes all these vectors pairwise isotropic. Their image in the two-dimensional quotient therefore spans at most a line, in every characteristic.

Finally the rank of the map \((p_a)\mapsto \sum_a(L_a(xp_a),L_a(yp_a))\bmod M\) equals the rank in (2). In fact a tuple maps into \(M\) exactly when some \(q\in P_{m-1}\) satisfies
\(x\circ(\sum_a p_a\circ b_a-q\circ g)=y\circ(\sum_a p_a\circ b_a-q\circ g)=0\), by the nondegenerate binary catalecticant in degree \(m\). The expression has degree \(m+1>0\), so the two vanishing contractions mean the expression itself is zero. This proves (3).

## 3. Witnesses in every embedding dimension

In three variables take \(m=4\), \(g=X^{[4]}Y^{[4]}\), and
\[
                   F=g+Z\big(X^{[6]}+Y^{[6]}\big).
\]
The compressed binary \(H(0)\) is \((1,2,3,4,5,4,3,2,1)\). Formula (1) gives \(H(1)_1=1\), \(H(1)_2=2\), \(H(1)_3=0\): the two contractions of \(X^{[6]}+Y^{[6]}\) by \(x,y\) are the two pure degree-five powers, independent modulo \(P_3\circ g\), and \(P_4\circ g=D_4\). The rest of \(H(1)\) follows by symmetry about \(7/2\), giving \((0,1,2,0,0,2,1,0)\), with a trailing zero at degree eight. Any proposed algebra with those same two rows must by (3) have \(H(2)_3>0\). Thus the pair really occurs, but no algebra can have it as its complete decomposition.

For \(r=s+2\ge4\), choose any \(m\ge3\) with \(s\le2m-4\). Use \(g=X^{[m]}Y^{[m]}\) and \(F=g+\sum_{a=1}^s Z_a b_a\) with \(b_1=X^{[2m-2]}, b_2=Y^{[2m-2]}\). Complete these to \(s\) elements independent in \(D_{2m-2}/(P_2\circ g)\); the quotient has dimension \(2m-4\) and the two indicated elements are distinct monomial classes outside \(P_2\circ g\). Formula (1) yields \(H(1)_1=s\), so the actual embedding dimension is \(s+2\). It also gives \(H(1)_{m-1}=0\), and \(H(1)_{m-2}=2\) because the two pure degree-\((m+1)\) powers obtained by contractions of \(b_1,b_2\) are independent modulo \(P_{m-1}\circ g\) (the latter space consists of the mixed monomials of degree \(m+1\)). Again (3) prohibits every completion with no further row.

For \(r=4,m=3\) the two rows are \((1,2,3,4,3,2,1)\) and \((0,2,0,0,2,0)\). Suppose some local Gorenstein algebra instead has the mere sum \(H'=(1,4,3,4,5,2,1)\), and let \(H'_a\) be its actual symmetric rows. For \(a>0\), \(H'_a(0)=0\) (a unit is not in \(0:\mathfrak m^j\)); each row is symmetric about \((6-a)/2\). Degree five therefore gives \(H'_0(1)=2\). Degree four gives \(5=H'_0(2)+H'_1(1)\le3+2\) by the binary bound and the tangent dimension four. Hence \(H'_0(2)=3,\ H'_1(1)=2\), and every higher row vanishes at degree one. Degree two now forces all other rows to vanish there, in particular \(H'_1(2)=H'_2(2)=0\). Degree three receives no other contribution: \(H'_1(3)=H'_1(2)\), \(H'_2(3)=H'_2(1)\), \(H'_3(3)=H'_3(0)\). Thus \(H'_0(3)=4\), its binary top row is compressed, and (3) contradicts \(H'_1(1)=2\). This last argument concerns only the stated sum; non-ubiquity itself is a claim about the full rows, not their sums.