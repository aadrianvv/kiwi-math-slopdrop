# A numerical characterization of local strong Lefschetz Hilbert functions

**Theorem.** Let \(H=(1,h_1,\ldots,h_j)\) be a finite positive integer sequence with \(h_1=r\), where \(j\ge1\). Over any infinite field \(k\), \(H\) is the maximal-ideal Hilbert function of an equicharacteristic local Artinian Gorenstein \(k\)-algebra with a strong Lefschetz Jordan element if and only if the following tests pass.

1. \(H\) is unimodal. Write \([s_u,e_u]=\{i:H_i\ge u\}\) for its nonempty superlevel intervals and put \(d_u=s_u+e_u\). Every \(d_u\le j\).
2. For every integer \(0\le D\le j\), the sequence
   \[
           p^{(D)}_i=\#\{u:s_u=i,\ d_u\ge D\}                                      \tag{1}
   \]
   is an O-sequence in at most \(r-1\) variables, that is, a Hilbert function of a standard graded quotient of a polynomial ring in \(r-1\) variables. These are finite Macaulay tests.

Necessity holds over every field. The construction also works over finite fields of size greater than \(N(N+1)/2\), where \(N=\max_i H_i\). For \(H=(1)\) use the residue field itself. When \(H\) is symmetric and unimodal, \(d_u=j\) for every \(u\), so the condition is the ordinary SI condition. [Altafi, Proc. Amer. Math. Soc. 150 (2022), Theorem 3.2](https://arxiv.org/pdf/2007.10684#page=6) gives this symmetric **standard graded** characterization in characteristic zero, by sums of same-degree powers and mixed Hessians. [Iarrobino's generic-power method, 1994 Theorem 5.8, as discussed in Iarrobino–Macias Marques §1](https://arxiv.org/pdf/1812.03586#page=6) uses mixed powers to construct local symmetric decompositions. Our criterion treats arbitrary nonsymmetric \(H\), uses exact *nested* starts of all centers, and constructs the entire filtered Lefschetz module. It builds on the companion resolving both parts of their [Question 2.32](https://arxiv.org/html/2112.14664v1#Thmquestion2.32); it does not characterize Hilbert functions of arbitrary local Gorenstein algebras without strong Lefschetz.

## 1. Necessity and the nested monomial test

For a strong Lefschetz element \(\ell\), the companion shows the intervals are uninterrupted, \(d_u\le j\), and the row \(Q(a)\) consists of the strings with \(d_u=j-a\). More precisely \(C(a)\) consists of the strings with \(d_u\le j-a\), in the common graded \(k[\bar\ell]\)-decomposition of \(G=\operatorname{gr}_{\mathfrak m}A\). Quotient out \(C(j-D+1)\), using \(C(j+1)=0\), then \(\bar\ell\). The first quotient keeps exactly the strings with \(d_u\ge D\), and the second keeps only their starting beads. Its Hilbert function is \(p^{(D)}\), and it is a standard graded quotient of \(G/(\bar\ell)\). This latter ring is generated in degree one by \(r-1\) generators since \(\bar\ell\ne0\). This proves necessity.

Conversely, from the O-sequences take the standard-monomial downsets \(\mathscr D_D\) of the lex ideals with the indicated Hilbert functions in \(r-1\) variables. They are nested since the counts in each degree are nested, and the lex standard monomials of any fixed degree form the initial segment in one fixed ordering from smallest to largest. Let \(\mathscr D=\mathscr D_0\) and for each monomial exponent \(\beta\in\mathscr D\) write
\[
        s_\beta=|\beta|,\qquad d_\beta=\max\{D:\beta\in\mathscr D_D\},\qquad
        e_\beta=d_\beta-s_\beta .
\]
Then the multiset of pairs \((s_\beta,e_\beta)\) is exactly the prescribed multiset of intervals, by the differences \(p^{(D)}_i-p^{(D+1)}_i\). In particular \(d_\beta\ge2s_\beta\). Also \(d_\eta\le d_\beta\) whenever \(\eta\ge\beta\) coordinatewise. We construct the algebra from this one weighted downset.

## 2. Newton points and a filtered Laurent pairing

Write \(t=x_0\) and use variables \(x_1,\ldots,x_{r-1}\) for the other coordinates. For each coordinate \(i\) choose distinct nodes \(a_{i,0},a_{i,1},\ldots\) up to the largest exponent of that coordinate in the downset. Take grid points \(P_\eta=(1,a_{1,\eta_1},\ldots,a_{r-1,\eta_{r-1}})\) for \(\eta\in\mathscr D\). Let \(N_\beta\) be the evaluation vector of the affine Newton polynomial
\[
       \prod_{i=1}^{r-1}\prod_{b<\beta_i}(y_i-a_{i,b}),
\]
normalized so \(N_\beta(P_\beta)=1\). Thus \(N_\beta(P_\eta)=0\) unless \(\eta\ge\beta\), and these vectors are a triangular basis, in any total order that extends the degree order. Consider the evaluation algebra \(M\subset k[t]^{\mathscr D}\) given by \(x_i\mapsto (a_{i,\eta_i}t)_\eta\) and \(t\mapsto(t)_\eta\). It is free over \(k[t]\) with homogeneous basis \(E_\beta=t^{s_\beta}N_\beta\). Indeed the degree-\(q\) evaluations are \(t^q\) times the span of exactly the \(N_\beta\) with \(s_\beta\le q\), by the triangular Newton polynomial basis of degree at most \(q\). Any index outside the downset evaluates identically to zero, since there is no point coordinatewise above it. For the assertion about out-of-downset indices one can extend the node lists arbitrarily beyond the last point index (even by repetitions); the Newton polynomial family remains monic and triangular.

Choose coefficients \(c_\eta\) below and define a trace by \(\Lambda(f)=\sum_\eta c_\eta[t^{d_\eta}]f_\eta\) on \(M\). Thus our algebra is \(M\) modulo the radical of the scalar product pairing \((f,g)\mapsto\Lambda(fg)\). Equivalently it is the quotient of the polynomial ring by the apolar annihilator of the divided-power sum \(\sum_\eta c_\eta L_\eta^{[d_\eta]}\), with \(L_\eta=X_0+\sum_i a_{i,\eta_i}X_i\). The radical is an ideal because the pairing comes from a trace. It contains every degree \(>j\), so the quotient is finite and local; once its nonzero length is established, it is Gorenstein by the nondegenerate scalar pairing with multiplication. In detail the socle is the perpendicular of the maximal ideal and has dimension one. This construction may be computed over the \(t\)-adic completion of \(M\), since all terms in \(t^{j+1}M\) already lie in the radical.

In the Newton basis the scalar product is the constant coefficient in the following Laurent-series-valued bilinear form:
\[
      K_{\beta\gamma}(t)
      =\sum_{\eta\in\mathscr D} c_\eta\,N_\beta(P_\eta)N_\gamma(P_\eta)
                          t^{s_\beta+s_\gamma-d_\eta}.                                      \tag{2}
\]
For \(t\)-adic valuation \(v\), interpreting \(v(0)=+\infty\),
\[
             v(K_{\beta\gamma})\ \ge\ s_\beta+s_\gamma-\min(d_\beta,d_\gamma).                 \tag{3}
\]
This follows because any contributing point is coordinatewise above both indices, and its \(d_\eta\) is no larger than either center parameter.

## 3. Filtered diagonalization and the intervals

Perform symmetric Gaussian elimination in nondecreasing order of \(s_\beta\). At pivot \(\beta\) the diagonal has valuation \(2s_\beta-d_\beta\), as proved just below. Subtracting \(K_{\beta\gamma}/K_{\beta\beta}\) times the current \(E_\beta\) from a later \(E_\gamma\) uses a coefficient of valuation at least \(s_\gamma-s_\beta\ge0\), by (3). The triangular basis change and its inverse preserve every ordinary-degree lattice
\[
      \sum_{\beta\in\mathscr D} t^{\max(i-s_\beta,0)} k[[t]] E_\beta.
\]
Indeed each individual shift into an earlier basis vector moves its ordinary degree no lower than that of the modified vector; the inverse follows by triangular substitution. These lattices are the completed images of total polynomial degrees at least \(i\). Their images in the quotient are precisely the powers of its maximal ideal.

The Schur correction to \(K_{\gamma\zeta}\) at \(\beta\) has valuation at least
\[
       s_\gamma+s_\zeta+d_\beta-\min(d_\beta,d_\gamma)-\min(d_\beta,d_\zeta).
\]
This is at least the bound in (3), since \(b+\min(c,d)\ge\min(b,c)+\min(b,d)\) for real \(b,c,d\). In particular for \(d_\gamma=d_\zeta=D\) the correction is of *strictly* higher valuation than \(s_\gamma+s_\zeta-D\) when the pivot center parameter \(d_\beta\ne D\). Within a same-\(D\) block the leading coefficients at \(t^{s_\gamma+s_\zeta-D}\) therefore undergo only ordinary scalar Schur elimination by earlier pivots of that same block.

Initially this leading matrix is \(T_D\operatorname{diag}(c_\eta:d_\eta=D)T_D^{\mathsf T}\), where \(T_D\) is the submatrix of Newton evaluations with rows and columns both indexed by the \(d=D\) indices. It is unit triangular in the indicated degree order. For any prefix of this block's pivot order, its leading Gram determinant is a nonzero polynomial in the \(c_\eta\): by Cauchy–Binet the coefficient of the product of those same prefix variables is the square of the corresponding unit triangular minor, so is one. Different column sets give different coefficient monomials, in every characteristic. Choose the coefficients so all those finitely many principal determinants are nonzero. This is possible over any infinite field; their product has total degree at most \(\sum_D |\mathscr D_D\setminus\mathscr D_{D+1}|(|\mathscr D_D\setminus\mathscr D_{D+1}|+1)/2\le N(N+1)/2\) (use \(\mathscr D_{j+1}=\varnothing\)). The same bound on field size guarantees distinct nodes, and the polynomial nonvanishing bound gives the stated finite-field scope. This proves inductively the pivot valuations and validity of every elimination step.

The final diagonal term on \(E_\beta\) is \(t^{2s_\beta-d_\beta}\) times a unit in \(k[[t]]\). Its scalar constant-coefficient pairing on a \(k[[t]]\)-summand has radical exactly \(t^{d_\beta-2s_\beta+1}k[[t]]\): an element of smaller valuation pairs nontrivially with a suitable monomial to meet the constant coefficient. The quotient thus has a \(t\)-string of length \(d_\beta-2s_\beta+1\) in the uninterrupted degrees \(s_\beta,\ldots,e_\beta\), by preservation of all degree lattices. The resulting Hilbert function is \(H\), and the Jordan partition of \(t\) is \(H^\vee\). This completes the criterion.