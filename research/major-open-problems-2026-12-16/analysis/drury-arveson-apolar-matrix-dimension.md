# Apolar algebras give the exact matrix size of Drury–Arveson norm witnesses

Independently checked research draft, 17 December 2026.

Here a commuting row contraction is a tuple \(T=(T_1,\ldots,T_d)\) of commuting bounded operators on a complex Hilbert space with \(\sum_iT_iT_i^*\le I\). This differs from the polydisk condition \(\max_i\|T_i\|\le1\). For a nonzero polynomial \(p=\sum_\alpha p_\alpha z^\alpha\) put \(p^\natural=\sum_\alpha p_\alpha z^\alpha/|\alpha|!\), and let
\[
 L(p^\natural)=\dim_\mathbb C\mathbb C[\partial_1,\ldots,\partial_d]/
       \{D:Dp^\natural=0\}.
\]
This is the length of its apolar algebra, equivalently the dimension of the span of all constant-coefficient derivatives of \(p^\natural\).

**Theorem.** Suppose \(p\) is quasi-homogeneous: there are positive integer weights \(w_i\) so that all nonzero monomials have the same weighted degree \(\ell=\sum_i w_i\alpha_i\). If \(p\) is not a scalar times a power of a linear form, then the least dimension of a commuting row-contraction matrix tuple attaining the full norm of \(p\) is **exactly \(L(p^\natural)\)**. Every norm-attaining tuple in finite dimension has a co-invariant subspace unitarily equivalent to the canonical compression of the Drury–Arveson shift to the span of its backward derivatives of \(p\); on the minimum dimension this determines the tuple up to unitary equivalence. A nonzero pure power of a linear form, a constant, or the zero polynomial needs only dimension one.

In particular, for homogeneous \(p\) of ordinary degree \(m\), this size for a non-pure power is the sum of its catalecticant ranks. For \(d,m\ge2\) the exact universal dimension for homogeneous degree \(m\) in \(d\) variables is
\[
 \sum_{k=0}^m \min\!\left\{\binom{d+k-1}{k},\binom{d+m-k-1}{m-k}\right\},
 \tag{1}
\]
and the dimension equals this value for generic \(p\). If \(d=1\) or \(m=0,1\), the universal size is one. “Attains” refers to the closed row-contraction ball; scaling toward zero gives the equivalent norm supremum for strict row contractions.

## 1. Norm test with a weighted stopping tree

The Drury–Arveson space \(H_d^2\) has orthogonal monomials of squared norms \(\|z^\alpha\|^2=1/c_\alpha\), where \(c_\alpha=|\alpha|!/\alpha!\). Write \(B=\|p\|_{H_d^2}=(\sum |p_\alpha|^2/c_\alpha)^{1/2}\). The norm identity \(\|M_p\|=B\) for quasi-homogeneous \(p\) is known; we rederive it from the equality-sensitive argument below.

Take the finite rooted prefix tree of words on \(\{1,\ldots,d\}\). A node is a leaf on the first visit to weighted degree at least \(\ell\), where weight is additive over its letters. Otherwise it has all \(d\) children, including children that overshoot. For unit \(\eta\) and a multiindex \(\alpha\), write \(y_\alpha=(T^\alpha)^*\eta\); any word with multiplicities \(\alpha\) reaches the same vector since the adjoints commute. Let \(D=I-\sum T_iT_i^*\succeq0\). At each nonterminal node,
\[
 \|y_\alpha\|^2-\sum_i\|y_{\alpha+e_i}\|^2
   =\langle Dy_\alpha,y_\alpha\rangle\ge0.
\]
Thus the sum of squared norms at the leaves, counted with their word multiplicities, is at most \(1\), and equality implies \(Dy_\alpha=0\) at every prefix with weighted degree less than \(\ell\). Every multiindex of exact degree \(\ell\) occurs with multiplicity \(c_\alpha\) among leaves because each strict prefix has smaller weight. For unit \(\xi,\eta\), using inner products linear in the first variable,
\[
 \langle p(T)\xi,\eta\rangle
   =\sum_{u\ {\rm leaf}}\left\langle \frac{p_{\alpha(u)}}{c_{\alpha(u)}}\,\xi,\,
                                y_{\alpha(u)}\right\rangle .
 \tag{2}
\]
Here the coefficient on an overshoot leaf is zero. The first vector family on the right has squared norm \(B^2\) and the second has squared norm at most one. Hence \(\|p(T)\|\le B\). The coordinate multipliers \(M_i\) on \(H_d^2\) form a commuting row contraction: \(\sum_iM_iM_i^*=I-P_{\mathbb C1}\), checked by \((M_i)^*z^\alpha=(\alpha_i/|\alpha|)z^{\alpha-e_i}\) for \(\alpha_i>0\). They attain the bound since \(p(M)1=p\).

In a finite tuple attaining \(B\), choose unit \(\xi,\eta\) with the coefficient in (2) exactly \(B\). Equality in both estimates gives
\[
 Dy_\alpha=0 \quad (w\cdot\alpha<\ell),\qquad
 y_\alpha=\frac{p_\alpha}{c_\alpha B}\xi\quad (w\cdot\alpha=\ell),
 \qquad y_{\alpha(u)}=0\quad(u\text{ an overshoot leaf}).
 \tag{3}
\]
Multiplicities play no role in the last condition because the full word-indexed equality is termwise.

## 2. Necessity of termination above the degree

First suppose that the variables appearing in \(p\) do not all have the same weight. For any \(i\) choose a nonzero \(p_\alpha\) and \(j\) in the support of \(\alpha\) with \(w_j\ne w_i\). To order the multiset \(\alpha+e_i\), specify the first positions **in reverse order** as follows: begin with \(j\); if \(w_j<w_i\), put the extra letter \(i\) next. No reverse initial sum equals \(w_i\), since if \(w_j<w_i\) the next step jumps strictly over it, and if \(w_j>w_i\) the first step already jumps over it. A forward prefix of weight \(\ell\) would correspond to a reverse suffix complement of weight \(w_i\), which is an initial segment in this reversed order. Therefore no forward prefix hits \(\ell\); the stopping leaf is an overshoot. Its vector is zero by (3), and additional letters keep it zero. Thus
\[
 0=y_{\alpha+e_i}=T_i^*y_\alpha=\frac{p_\alpha}{c_\alpha B}\,T_i^*\xi .
\]
This proves \(T_i^*\xi=0\) for every \(i\).

Next suppose the variables used in \(p\) all have one weight \(w\). The same overshoot argument gives \(T_i^*\xi=0\) for any coordinate with weight unequal to \(w\). Restrict attention to the whole weight-\(w\) group (including unused variables of that weight), and put \(m=\ell/w\). Define the symmetric \(m\)-linear form \(Q\) on this coordinate group by
\[
 Q(e_{i_1},\ldots,e_{i_m})=p_\alpha/c_\alpha ,
\]
where \(\alpha\) is the multiplicity vector of the ordered list. In particular \(Q(z,\ldots,z)=p(z)\). For any complex linear functional \(\varphi\) on the operator carrier, put \(b(e_i)=\varphi(T_i^*\xi)\). Commutativity and the exact-weight identities in (3) show that \(Q\otimes b\) is a symmetric \((m+1)\)-linear form: its coefficient on \((i_1,\ldots,i_m,i_{m+1})\) is \(B\,\varphi(y_{\alpha+e_{i_{m+1}}})\), independent of the order of the list. If some \(b\ne0\), choose \(x\) with \(b(x)=1\). Inserting \(x\) in the last slot and swapping it with any input in \(\ker b\) shows that \(Q\) vanishes whenever any input lies in \(\ker b\). By multilinearity this gives \(Q(v_1,\ldots,v_m)=Q(x,\ldots,x)\prod_i b(v_i)\); hence \(p\) is a pure power up to scalar. For the non-pure case every such \(b\) is zero, so \(T_i^*\xi=0\) also on the weight-\(w\) group.

For all non-pure polynomials, therefore, **every** \(y_\alpha\) with \(w\cdot\alpha>\ell\) is zero. Order its letters arbitrarily and stop at the first weight at least \(\ell\): an overshoot gives zero by (3), and a precise hit gives a multiple of \(\xi\) killed by the next letter.

## 3. The lower bound, and the canonical model

For two orbit vectors with \(w\cdot\beta\le w\cdot\gamma\), compare their inner product by expanding from \(y_\beta\) down the continuation tree until \(w\cdot(\beta+\delta)\ge\ell\). Each step before termination preserves the inner product in the sum of the \(d\) child terms:
\[
 \langle y_{\beta+\delta},y_{\gamma+\delta}\rangle
    =\sum_i \langle y_{\beta+\delta+e_i},y_{\gamma+\delta+e_i}\rangle.
 \tag{4}
\]
Indeed \(D y_{\beta+\delta}=0\) by (3); no defect condition on the second vector is needed. If \(w\cdot\beta<w\cdot\gamma\), the second vector of every leaf term has weight \(>\ell\) and is zero. If both weights are equal, the terminal inner products in (4) are determined by (3): both vectors vanish on overshoot, and at precise hits they are the prescribed multiples of the same unit vector \(\xi\). Thus the entire Gram matrix of \((y_\beta)_\beta\) is the same for every attaining tuple.

The known attaining model \(T=M\) with \(\xi=1,\eta=p/B\) has these identities as well, since these two unit vectors actually attain (2), and the proof uses only their equality. Comparing its orbit Gram matrix shows that every finite attaining tuple's adjoint-generated space \(\operatorname{span}\{y_\beta\}\) is unitarily identified with
\[
 \mathcal K_p=\operatorname{span}\{(M^\beta)^*p:\beta\in\mathbb N^d\}\subset H_d^2 .
\]
Precisely, send \((M^\beta)^*p/B\) to \(y_\beta\); Gram agreement makes this a well-defined isometry onto that span, and the adjoints intertwine by adding \(e_i\). It follows that every attaining tuple has at least \(\dim\mathcal K_p\) dimensions and contains the stated co-invariant copy of the canonical compression. Conversely, compress \(M\) to the co-invariant space \(\mathcal K_p\): its adjoints are restrictions, so the compression is a commuting row contraction. The space contains \(p\) and \(1\) (differentiate at any top monomial of nonzero coefficient), and hence \(p(P_{\mathcal K_p}M|_{\mathcal K_p})1=p\). This finite tuple attains \(B\).

For \(\beta\le\alpha\), \((M^\beta)^*z^\alpha=(c_{\alpha-\beta}/c_\alpha)z^{\alpha-\beta}\), and it is zero otherwise. Therefore \((M^\beta)^*p\) is exactly \(\partial^\beta p^\natural\) with each output monomial of ordinary degree \(k\) multiplied by \(k!\). This uniform invertible diagonal change of coefficient coordinates proves \(\dim\mathcal K_p=L(p^\natural)\).

If \(p=c(a_1z_1+\cdots+a_dz_d)^m\), then \(B=|c|\|a\|_2^m\) by the multinomial identity. It is attained at the scalar row contraction \(z=\bar a/\|a\|_2\). The cases of constants and the zero polynomial are immediate. For every fixed smaller matrix dimension in the non-pure case there is a strict rather than just unattained norm gap, since the finite-dimensional closed commuting row-contraction set is compact and polynomial norm is continuous on it.

## 4. Homogeneous universal dimension

For ordinary degree \(m\), \(p^\natural=p/m!\), and the apolar length is the sum of the ranks of the maps taking order-\(k\) constant-coefficient derivatives of \(p\), \(0\le k\le m\). Let \(s_k=\binom{d+k-1}{k}\). The ranks are at most \(\min(s_k,s_{m-k})\). For each fixed \(k\) this rank is attained: set \(N=\min(s_k,s_{m-k})\) and choose \(N\) vectors \(v_j\in\mathbb C^d\) for which both lists of powers \((v_j\cdot z)^k\) and \((v_j\cdot z)^{m-k}\) are linearly independent. Such lists exist simultaneously, because powers span each homogeneous polynomial space (by polarization), each independence condition is a nonempty Zariski-open condition on the vector list, and their intersection is nonempty. For \(p(z)=\sum_{j=1}^N(v_j\cdot z)^m\), the order-\(k\) derivative map factors through these two lists. The evaluation functionals \(D\mapsto D(v_j)\), for a homogeneous order-\(k\) operator \(D\) viewed as a polynomial, are linearly independent because their coefficients differ from those of \((v_j\cdot z)^k\) by fixed nonzero multinomial factors. Hence the map to \(\mathbb C^N\) is onto, and the subsequent linear combination of the \((v_j\cdot z)^{m-k}\) is injective. This attains rank \(N\). Each full-rank condition is a nonempty Zariski-open set in the coefficients of \(p\); their finite intersection gives all maximal ranks at once. For \(d,m\ge2\) such a \(p\) is not a pure power, since its order-one rank is \(d\). This proves (1).

## 5. Relation to prior results

* S. Drury, *A generalization of von Neumann's inequality to the complex ball* (1978), gives the row-contraction inequality by the Drury–Arveson multiplier norm. As a separate input, M. Bhattacharjee, J. Eschmeier, D. K. Keshari and J. Sarkar, [*Dilations, wandering subspaces, and inner functions*](https://www.isibang.ac.in/~jay/papers/wandering_subspace.pdf), 2017, Corollary 6.3, already prove \(\|M_p\|=\|p\|_{H_d^2}\) for quasi-homogeneous \(p\), in fact in a wider setting. Neither the norm value nor the general compression machinery is claimed new. The issue here is **least matrix size** and the **necessary co-invariant model** of an exact extremizer.
* M. Hartz, S. Richter and O. Shalit, [*von Neumann’s inequality for row contractive matrix tuples*](https://doi.org/10.1007/s00209-022-03044-1), 2022, study fixed matrix size upper bounds relative to the scalar supremum norm, local interpolation tests, and failure of topological subhomogeneity. Thus the qualitative insufficiency of any fixed dimension for unrestricted multiplier norms on the ball is already prior, even up to equivalence of norms; no novelty is claimed for that qualitative statement. Our result is the exact witness dimension and rigidity for each quasi-homogeneous polynomial, and the exact universal size at each ordinary homogeneous degree.
* In linear realization theory, the dimension of a minimal state-space representation of a **prescribed complete moment series** is its Hankel rank (Carlyle–Paz and Fliess; see Berstel–Reutenauer, *Noncommutative Rational Series with Applications*, Theorem 1.6). This explains why apolar ranks naturally encode the dimension once all moments are known. It does not force any freely chosen norm maximizer to have the prescribed moments or identify its Hilbert-space Gram matrix. Here (2)–(4) force both by exact row-contraction saturation and the non-pure-power dichotomy.
* Targeted searches for minimum matrix size of Drury–Arveson polynomial tests, norm-attaining row-contraction witnesses by catalecticants or apolar algebras, and quasi-homogeneous witness sizes did not locate the stated formula. This is a screened novelty assessment, not an exhaustive priority claim.