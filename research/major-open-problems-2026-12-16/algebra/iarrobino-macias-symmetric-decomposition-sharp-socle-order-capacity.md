# Sharp order dimension, cardinality and width at each Gorenstein socle degree

Fix a field \(k\) and a socle degree \(e\ge2\). For a local Artinian Gorenstein Hilbert function \(H\) of socle degree \(e\), let \(\mathfrak D(H)\) be its realizable symmetric-decomposition poset in the Iarrobino rank-control order. Set
\[
                        S_e=\left\lfloor\frac{(e-2)^2}{4}\right\rfloor .
\]
Every such poset embeds, with the induced order, into a product of \(S_e\) finite chains. Conversely for every \(n\ge1\) and \(e\ge4\), one fixed \(H\) over \(k\) of socle degree \(e\) has \(\mathfrak D(H)\) containing an induced \([0,n]^{S_e}\). The length of this \(H\) is \(2+C_e n\), with a positive constant \(C_e\) depending only on \(e\), not on the field. Thus:

* The maximum order dimension at a fixed \(e\ge4\) is exactly \(S_e\).
* For a finite poset \(P\) with at least two elements, the *least* socle degree permitting \(P\) as an induced subposet of some \(\mathfrak D(H)\) is
\[
                    2+\left\lceil2\sqrt{\dim_{\mathrm{ord}}P}\right\rceil .
\]
* For fixed \(e\ge4\), among \(H\) of socle degree \(e\) and length at most \(L\), the maximum cardinality and the maximum width are respectively \(\Theta_e(L^{S_e})\) and \(\Theta_e(L^{S_e-1})\) as \(L\to\infty\). For \(e\le3\) the poset is a singleton. In particular degree five is the first with incomparable decompositions, allows arbitrarily wide antichains, and has sharp quadratic cardinality and linear width.

These give exact extremal and induced-order answers to aspects of [Iarrobino–Macias Marques, 2021, §3.4 Question 3.24(i),(iii)](https://arxiv.org/html/2112.14664v1#S3.SS4). They do not enumerate \(\mathfrak D(H)\) for every \(H\), characterize the \(H\)'s with chain decomposition poset, or imply any irreducible-component count. The companion [Boolean construction](iarrobino-macias-symmetric-decomposition-boolean-universality.md) supplies the initial quartic switch, credits its known constituent profiles, and gives a shorter construction when the socle degree can grow with the Boolean dimension.

## 1. The sharp upper bound on the number of order coordinates

For a Gorenstein algebra \(A\), let \(N_A(i,b)\) be the rank of the Frobenius pairing restricted to \(\mathfrak m^i\times\mathfrak m^b\). As in equations (2.3)–(2.5) of the question paper, these are exactly the order coordinates, and determine the symmetric rows by mixed differences. They are symmetric in \(i,b\), and zero if \(i+b>e\). If one index is zero, the rank is just the dimension of the other power. If one index is one, its perpendicular is the socle, so for \(0\le b\le e\),
\[
 N_A(1,b)=\dim\mathfrak m^b-1,
\]
again fixed by \(H\). (The socle is in every such power.) Consequently the only potentially variable coordinates, up to symmetry, are
\[
                   2\le i\le b,\qquad i+b\le e .
\tag{1}
\]
Their number is \(\sum_{i=2}^{\lfloor e/2\rfloor}(e-2i+1)=S_e\), with the empty sum zero. Every coordinate is an integer between zero and \(|H|\), giving an order embedding into \([0,|H|]^{S_e}\). This proves the cardinality upper bound. An antichain contains at most one element for each choice of all but one coordinate, proving the width upper bound when \(S_e>0\). For \(e=0,1\) uniqueness also follows directly from the one possible local Gorenstein Hilbert decomposition.

## 2. Isolate a switch at each coordinate

Write \(A_0,A_1\) for the all-field quartic pair from the Boolean companion, obtained from \(X^{[3]}Y+\epsilon Y^{[4]}+ZY^{[2]}\) for \(\epsilon=0,1\). They share the Hilbert function \((1,3,3,2,1)\); the only difference of their rank arrays is
\[
              N_{A_1}(i,b)-N_{A_0}(i,b)=\mathbf1_{\{i=b=2\}} .
\tag{2}
\]
To shift (2), tensor with a standard graded Artinian Gorenstein algebra \(B\) of socle degree \(d\) and Hilbert function \(h(v)\). In the tensor product's maximal-ideal filtration the summand \(A_\epsilon\otimes B_v\) has order-\(i\) part \(\mathfrak m_{A_\epsilon}^{(i-v)_+}\otimes B_v\). The Frobenius product pairing couples this summand only to \(A_\epsilon\otimes B_{d-v}\); the pairing on its \(B\) factors is perfect. Hence, by choosing dual bases on those factors,
\[
 N_{A_\epsilon\otimes B}(i,b)
    =\sum_{v=0}^{d} h(v)\,
      N_{A_\epsilon}\big((i-v)_+,(b-d+v)_+\big).
\tag{3}
\]
The shifted switch is supported on the antidiagonal \(i+b=d+4\) and has entry \(h(v)\) at \((i,b)=(2+v,2+d-v)\).

For a fixed \(d\) and \(0\le h\le D:=\lfloor d/2\rfloor\), choose the binary monomial complete intersection
\[
 B_{d,h}=k[u,v]/(u^{h+1},v^{d-h+1}).
\]
Its Hilbert function \(h_h(s)=\min(s+1,d-s+1,h+1)\), \(0\le s\le d\), follows by counting monomials in the two-sided exponent box (the \(h=0\) case is univariate). Put \(h_{-1}=0\) and \(h_{D+1}=h_D\). The difference \(h_h-h_{h-1}\) is the interval indicator \(1_{\{h\le s\le d-h\}}\). Therefore
\[
             2h_h-h_{h-1}-h_{h+1}
              =1_{\{s=h\ \text{or}\ s=d-h\}},
\tag{4}
\]
counting the center once when \(h=d-h\). The boundary conventions make this identity valid also for \(d=0,1\).

Realize (4) as a single switch as follows. Take the needed disjoint copies of \(A_\epsilon\otimes B_{d,j}\), one for each unit of the absolute coefficient of \(h_j\) in (4), after combining identical indices. For the switch's off state, set \(\epsilon=0\) on each positive-coefficient copy and \(\epsilon=1\) on each negative-coefficient copy. In its on state use the opposite choices. Their Hilbert functions do not change between states. Upon taking their connected sum, (3) and (4) say the change in \(N\) is precisely +1 at both coordinates \((2+h,2+d-h)\) and its transpose, or only once at the diagonal. Indeed rectangular ranks for positive order indices add under connected sum: mixed products are zero between distinct maximal ideals and their socle identifications quotient out subspaces in the restricted radical. The common Hilbert function after connected sum follows by taking the sum of corresponding powers and subtracting the dimension of the socle-difference subspace, which depends only on the socle degrees. Both facts, including the Gorenstein and tensor checks, are also proved in the Boolean companion.

For every coordinate in (1), take \(d=i+b-4\), \(h=i-2\). This ranges through \(0\le d\le e-4,\ 0\le h\le\lfloor d/2\rfloor\), giving exactly one isolated switch at that coordinate, and all factors have socle degree at most \(e\). Take \(n\) independent copies of each such switch and make one connected sum of all the factors. One can equivalently flatten all these groups before making the connected sum: the maximal-ideal summands and the common identified socle are then the same. In the coordinate for a switch let any \(0,\ldots,n\) of its copies be on. The rank-control array changes by exactly that number at that coordinate, independently of all other coordinates. The Hilbert function is fixed. The largest factor socle degree is \(e\), since a coordinate with \(i+b=e\) was included. Each copy of a factor has length \(10(h+1)(d-h+1)\); connected-sum lengths add after subtracting two per factor and restoring two at the end. Thus the length is \(2+C_e n\) as stated, and the constructed decompositions form the induced grid.

Take \(n\) of order \(L/C_e\) to obtain the cardinality lower bound. In the \(S_e\)-dimensional grid any level of coordinate sum is an antichain; there are \(S_e n+1\) such levels and \((n+1)^{S_e}\) elements. This gives the matching width lower bound. Finally the least number of chains whose product contains a finite poset as an induced subposet is its order dimension: a realizer gives coordinate ranks in its linear extensions, and a product embedding gives linear extensions sorting by each coordinate with a fixed linear extension to break ties. So the two embedding results make \(S_e\ge\dim_{\mathrm{ord}}P\) both necessary and sufficient. This gives the exact degree formula and maximum dimension.

## 3. The exact quartic count relative to graded feasibility

For \(H=(1,r,s,t,1)\), the top row must be \((1,t,q,t,1)\) for some graded quartic Gorenstein middle value \(q\) in embedding dimension \(t\). Center three then forces row \(H(1)=(0,s-q,s-q,0)\), and center two forces the singleton \(H(2)_1=r-t-(s-q)\). Consequently the possible decompositions correspond exactly to the graded-feasible \(q\)'s in
\[
                        s-(r-t)\ \le q\le s .
\]
Sufficiency follows by taking any such quartic top and adding \(s-q\) disjoint pure cubic variables and \(r-t-(s-q)\) disjoint pure quadratic variables to its dual generator: this is the connected sum with those univariate factors, so the two younger rows have exactly the stated sizes. Equivalently, the only nontrivial order coordinate is \(N(2,2)=q\), so the quartic poset is always a chain. This is a low-degree consequence of the standard symmetric decomposition and connected-sum construction, not a new graded quartic feasibility theorem. For example, taking \(n\) copies of the quartic switch gives \(H=(1,3n,3n,2n,1)\) and exactly \(n+1\) profiles: all \(q=2n,\ldots,3n\) are attained by those copies, and the displayed interval rules out all others.
