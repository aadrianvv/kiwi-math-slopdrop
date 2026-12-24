# Counting representable clique extensions in positive characteristic

Proof draft, 18 December 2026. Everything counted below has **rank \(n\)**: the old restriction is \(M(K_{n+1})\) with its edges labeled by the unordered pairs from \(\{0,1,\ldots,n\}\), and the extra element has a fixed distinct label \(e\). Thus an \(e\)-loop is allowed and an \(e\)-coloop is not. In particular, no equivalence by permuting the old vertices is imposed in the stated counts.

**Theorem.** For a fixed prime \(p\), let \(F_{n,r}^{(p)}\) count such extensions representable over at least one field of characteristic \(p\), where \(r\) is the dimension of the span in \(\mathbb F_p^n\) of the Boolean zero vectors specified below. For every sequence \(r/n\to\alpha\in[0,1]\),
\[
 \lim_{n\to\infty}n^{-2}\log_2 F_{n,r}^{(p)}
 =\min\{\alpha,\ \alpha(1-\alpha)\log_2p\}.                 \tag{1}
\]
On compact subintervals of \(0<r/n<1\) the logarithm equals \(\min\{nr,r(n-r)\log_2p\}+O_p(n\log n)\), with the starting \(n\) allowed to depend on the subinterval. Consequently, with \(F_n^{(p)}=\sum_r F_{n,r}^{(p)}\) and \(L=\log_2p\),
\[
 \log_2 F_n^{(p)}=c(p)n^2+O_p(n\log n),\qquad
 c(p)=
 \begin{cases}
 L/4,&p=2,3,\\
 1-1/L,&p\ge5.
 \end{cases}                                             \tag{2}
\]
For the **single fixed field** \(\mathbb F_{p^a}\), with \(p,a\) fixed and \(a\ge1\), the number is instead
\[
 (1+o(1)){n\brack a}_p
 \sim \frac{p^{an}}{|\mathrm{GL}(a,p)|},                  \tag{3}
\]
where \({n\brack a}_p\) is the number of codimension-\(a\) subspaces of \(\mathbb F_p^n\). Unlike (1)–(2), the equivalent (3) is specifically for the stated labeled convention. The characteristic-zero and all-field logarithmic scales are recalled in §3 as context, not claimed new.

## 1. The parameter is the full Boolean zero class

Over any field, normalize an old representation by making the apex-star columns \(0i\) the coordinate vectors \(e_i\). The circuit \(0i,0j,ij\) shows that the \(ij\) column has exactly those two nonzero coordinates, so write it projectively as \(e_i-t_{ij}e_j\), where \(t_{ji}=t_{ij}^{-1}\). The internal triangles imply \(t_{ij}t_{jk}=t_{ik}\). Thus \(t_{ij}=\rho_j/\rho_i\), with \(\rho_1=1,\rho_i=t_{1i}\) for \(i\ne1\); apply the diagonal map \(e_i\mapsto e_i/\rho_i\) and rescale columns. The old columns are then exactly reduced signed incidence columns, including in characteristic two. The same reduction is immediate for \(n=1,2\) (for \(n=2\) just use the sole ratio). Since the ambient rank is \(n\), the new column is some \(w=(w_1,\ldots,w_n)\) in that same space. In full vertex coordinates its apex charge is \(w_0=-\sum_{i=1}^n w_i\).

The rank-\((n-1)\) old hyperplanes are precisely the edge sets inside the two blocks of a nontrivial bipartition, since an old flat includes all edges within each connected component. Equivalently their complements are the bonds of \(K_{n+1}\). Index each bipartition by its unique nonempty side \(A\subseteq[n]\) avoiding the apex; \(A=[n]\) is permitted. The reduced incidence span of its old hyperplane is the kernel of the nonzero linear functional \(\mathbf1_A\), since all its graph columns annihilate that functional and the union of spanning trees in the two blocks has rank \(n-1\). The new element lies in the closure of this hyperplane exactly when \(\sum_{i\in A}w_i=0\). Using the other side gives the same equation because of \(w_0\).

These hyperplane incidences determine the extension. Indeed if \(e\notin\operatorname{cl}(S)\) for an old subset \(S\), extend an old basis of \(S\) together with \(e\) to a full basis, then remove \(e\). The old hyperplane spanned by the remainder contains \(S\) but does not span \(e\). Conversely if an old hyperplane contains \(S\) and does not span \(e\), then neither does \(S\). Thus labeled extensions correspond exactly to attainable sets
\[
 Z(w)=\{x\in B:\ w\cdot x=0\},\qquad B=\{0,1\}^n
\]
with \(0\) always adjoined.

Over characteristic \(p\), view \(x\mapsto w\cdot x\) as an \(\mathbb F_p\)-linear map on \(\mathbb F_p^n\). If \(W=\operatorname{span}_{\mathbb F_p} Z(w)\), then \(Z(w)=W\cap B\). Conversely every \(r\)-space \(W\) spanned by its points in \(B\) occurs: embed its \((n-r)\)-dimensional quotient linearly over \(\mathbb F_p\) into the additive space of \(\mathbb F_{p^{n-r}}\) when \(r<n\), or take the zero map to \(\mathbb F_p\) if \(r=n\). If the field is fixed as \(\mathbb F_{p^a}\), the trace instead comes from some kernel of codimension at most \(a\). These are different conditions: the span of a particular kernel's Boolean trace need not equal the kernel.

In characteristic zero, for any representation take the \(\mathbb Q\)-span \(W\) of its zero class; again \(Z(w)=W\cap B\). Conversely choose a rational functional vanishing on \(W\) and avoiding zero on the finitely many Boolean vectors outside \(W\). Each forbidden condition is a proper hyperplane of the rational annihilator space, so such a choice exists (for \(W=\mathbb Q^n\), use zero). Hence the rational count is the number of Boolean-spanned rational subspaces, with \(r=\dim_{\mathbb Q}W\).

## 2. Counting Boolean-spanned subspaces in positive characteristic

For \(p=2\), \(B\) is the whole space and the answer is exactly \({n\brack r}_2\). For every \(p\) an \(r\)-space counted here has an ordered basis from \(B\), giving the first upper bound in
\[
 F_{n,r}^{(p)}\le \min\{2^{nr},\,C_p p^{r(n-r)}\},
 \qquad C_p=\prod_{j\ge1}(1-p^{-j})^{-1}.
\]
The second bound counts all subspaces by the Gaussian binomial product.

For the lower bound at odd \(p\), take independent uniform Boolean rows \(X_1,\ldots,X_r\in B\), write \(X\) for the row matrix, and take an independent uniform Boolean row \(Y\). For \(b\in\mathbb F_p^r\), the coordinates of \(bX\) are iid. For support zero or one, in each coordinate the probability of agreement with \(Y\) is at most \(1/2\), just by conditioning on the value of \(bX\). For support at least two, condition on all but two participating bits. If their two nonzero coefficients are \(u,v\), the four equally likely sums \(0,u,v,u+v\) have at least three distinct values in odd characteristic. At most three outcomes land in any prescribed two distinct values (including the offset from the conditioning). Consequently the independent-bit agreement probability is at most \(3/8\). For large support \(s\) we get the much stronger estimate
\[
 \Pr((bX)_j=z)\le p^{-1}+\theta_p^s,\qquad
 \theta_p=\cos(\pi/p)<1,\quad z\in\mathbb F_p,             \tag{5}
\]
by Fourier inversion: each active independent bit multiplies any nontrivial Fourier amplitude by at most \(\theta_p\).

Choose a sufficiently large constant \(D_p\) so that \(s\ge D_p\log n\) implies \(\theta_p^s\le n^{-3}\). The number of coefficients of support smaller than this is \(\exp(O_p((\log n)^2))\), and those of support at most one number \(1+r(p-1)\). Thus, by the union bound,
\[
 \Pr(Y\in\operatorname{rowspan} X)
 \le (1+r(p-1))2^{-n}
     +\exp(O_p((\log n)^2))(3/8)^n
     +p^r(p^{-1}+n^{-3})^n.
\]
In particular
\[
 \mathbb E\, |\operatorname{rowspan}X\cap B|
 \le C'_p\bigl(n+2^n p^{r-n}\bigr).                       \tag{6}
\]
Also \(\Pr(\operatorname{rank}X<r)=o(1)\) uniformly for \(r\le(1-\varepsilon)n\) with \(\varepsilon>0\) fixed: apply a union bound to \(bX=0\) for \(b\ne0\), using at most \(1/2\) per coordinate for every sparse nonzero \(b\) (condition on one active bit), and (5) for the dense case. The resulting upper bound is \(\exp(O_p((\log n)^2))2^{-n}+p^r(p^{-1}+n^{-3})^n=o(1)\).

By Markov's inequality and this rank estimate, at least half of all \(2^{nr}\) ordered matrices have full row rank and Boolean trace size at most \(4C'_p(n+2^n p^{r-n})\), for large \(n\). Each such row span accounts for at most the \(r\)-th power of this bound many ordered matrices. Since
\[
 \log_2(n+2^n p^{r-n})
 =\max\{0,n-(n-r)\log_2p\}+O(\log n),
\]
division yields the matching lower logarithm of (1). The endpoint sequences \(\alpha=0,1\) follow from the upper bounds and the existence of a coordinate \(r\)-space at every rank. Finally maximize \(\min\{x,Lx(1-x)\}\) on \([0,1]\): for \(L\le2\) its optimum is \(L/4\) at \(x=1/2\), and for \(L>2\) its optimum is \(1-1/L\) at the crossing \(x=1-1/L\). Rounding \(r\) loses only \(O_p(n)\) in the leading logarithm, and summing over \(n+1\) ranks costs \(O(\log n)\). This proves (2).

## 3. Characteristic-zero and all-field context

In characteristic zero, write \(F_{n,r}^{(0)}\) for the rank-\(r\) rational count from §1. A stronger equivalent for it follows from [Odlyzko (1988), *On subspaces spanned by random selections of \(\pm1\) vectors*, Theorem (1.1)–(1.3)](https://www-users.cse.umn.edu/~odlyzko/doc/arch/random.vectors.pdf#page=2). When \(r/n\to\alpha\in(0,1)\), he shows that the span of \(r+1\) independent uniform sign vectors meets the sign cube only in those vectors and their negatives with probability \(1-o(1)\). Multiplying coordinates by the first sign vector changes it to \(\mathbf1\) and leaves the other vectors \(S_1,\ldots,S_r\) independent uniform signs. Put \(X_i=(\mathbf1+S_i)/2\). The vectors \(\mathbf1,X_1,\ldots,X_r\) are independent modulo \(2\) with probability \(1-o(1)\), by exposing one independent uniform Boolean row at a time, and then they are rationally independent. For any Boolean \(Y\) in the span of the \(X_i\), the sign vector \(2Y-\mathbf1\) lies in the sign span. Odlyzko's conclusion therefore permits only \(Y\in\{0,\mathbf1,X_i,\mathbf1-X_i:1\le i\le r\}\). But \(\mathbf1\) and its complements \(\mathbf1-X_i\) are outside the \(X_i\)-span by independence. Thus a \(1-o(1)\) fraction of ordered Boolean \(r\)-row matrices give a trace with exactly \(r\) nonzero rows, accounting for \(r!\) orders per such span. The matching upper bound counts all ordered bases divided by \(r!\), since even a larger trace has at least those orders. This gives \(F_{n,r}^{(0)}\sim 2^{nr}/r!\), a prior implication much sharper than the exponent \(nr+O(n\log n)\).

In particular, taking \(\alpha\) arbitrarily close to one proves the lower bound in
\[
 \log_2 F_n^{(0)}\sim \log_2 F_n^{(\mathrm{any\ field})}\sim n^2,       \tag{4}
\]
with upper bound as follows. Primes \(p>n^{n/2}\) yield no new zero classes: all nonzero integer minors of every Boolean matrix with \(n\) columns have absolute value at most \(n^{n/2}\) by Hadamard. Thus a Boolean basis, and membership of any other Boolean vector in its span, are identical when ranks are taken over \(\mathbb Q\) or modulo \(p\). For each remaining prime and for \(\mathbb Q\), specifying an ordered Boolean basis uses at most \((n+1)2^{n^2}\) possibilities. There are at most \(n^{n/2}\) small primes, adding only \(O(n\log n)\) to the logarithm.

For comparison of labels, for \(n\ge3\) an automorphism of the old clique matroid permutes its \(n+1\) vertex stars, recognized as its minimum-size bonds; an edge is the intersection of two such stars. Thus forgetting even the distinguished new element costs a factor at most \((1+\binom{n+1}2)(n+1)!\): in an unlabeled matroid choose an admissible new element, then label its deletion as the clique. This does not affect the \(n^2\)-scale logarithmic statements, but is not an assertion of the fixed-field equivalent in an unlabeled convention.

## 4. A fixed finite field

Any \(\mathbb F_{p^a}\)-representation yields a kernel of codimension \(b\le a\) in \(\mathbb F_p^n\), so an upper bound is \(\sum_{b=0}^a{n\brack b}_p\). Pick a random linear map \(T:\mathbb F_p^n\to V=\mathbb F_p^a\) by assigning iid uniform labels \(t_i=T(e_i)\in V\) to each coordinate. The event that every label appears at least three times has probability \(1-o(1)\): \(V\) is fixed and each count is binomial with mean \(n/p^a\). This event implies surjectivity. We show it also implies that the Boolean trace spans the entire kernel.

Write \(L_0=\operatorname{span}_{\mathbb F_p}(\ker T\cap B)\). If \(t_i=t_j=s\), take a third distinct index \(k\) with \(t_k=-s\); the difference of the two Boolean zero vectors \(e_i+e_k,e_j+e_k\) gives \(e_i-e_j\in L_0\). Thus in \(\mathbb F_p^n/L_0\) there is a well-defined common generator \([s]\) for each type, and \([0]=0\) by using a zero singleton. Use a Boolean zero triple of distinct indices with labels \(s,t,-s-t\), and a zero pair with labels \(s+t,-s-t\); both are possible even when their types repeat. Subtracting the resulting quotient identities gives \([s]+[t]=[s+t]\). Hence \(s\mapsto[s]\) is a surjective \(\mathbb F_p\)-linear map since all prime-field scalars act by repeated addition. The induced \(T\) maps \([s]\) to \(s\), so this is an isomorphism and \(L_0=\ker T\).

Conditioned on surjectivity, the kernel is uniform among the \({n\brack a}_p\) codimension-\(a\) spaces, since each has the same number of quotient isomorphisms to \(V\). Therefore a \(1-o(1)\) fraction of these kernels are spanned by their Boolean trace, and their traces are all distinct. Each is attainable over the given field by identifying \(V\) with the prime-subfield vector space of \(\mathbb F_{p^a}\). The Gaussian binomial product gives \(\sum_{b<a}{n\brack b}_p=o({n\brack a}_p)\) and \({n\brack a}_p=\prod_{j=0}^{a-1}(p^n-p^j)/|\mathrm{GL}(a,p)|\), giving (3).

## 5. Scope, closest results, and an illustrative nonrepresentable case

[Nelson–Redlin–van der Pol, *On the number of single-element extensions of a graphic matroid*, Theorem 1.1](https://doi.org/10.1016/j.aam.2022.102343) ([author preprint, Lemma 2.1 and §3.1](https://arxiv.org/pdf/2111.06585#page=3)) count **all** labeled extensions of this clique: their base-two logarithm is asymptotic to \(\binom n{\lfloor n/2\rfloor}\). Their cut encoding is the starting point here, not a new observation about general extensions. The [Redlin thesis, §§1.2 and 9.2 (Theorem 9.2.1)](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/1f9d04c8-605a-4bab-8fa4-a1b65cced5fd/content) also states that all-extension result. Over characteristic zero our count is the number of flats of the Boolean-normal resonance arrangement, not the number of chambers or its Möbius-weighted characteristic-polynomial coefficients. The chamber logarithm \(\sim n^2\) and first-kind Whitney asymptotics for fixed ranks are related precedents described in [Kühne, *Universality of the Resonance Arrangement and Its Betti Numbers*, §1 and Theorem 1.4](https://doi.org/10.1007/s00493-023-00006-x). The contributions here are the proportional-rank census (1) and phase transition (2) at fixed positive characteristic, and the distinct fixed-extension-field equivalent (3). The characteristic-zero equivalent and (4) are old-theorem consequences as explained in §3.

For a small concrete illustration, take six distinct vertices \(0,u,x_1,x_2,y_1,y_2\) in a clique, and let \(A_{ij}=\{u,x_i,y_j\}\). Declare just the three old hyperplanes indexed by \(A_{11},A_{12},A_{21}\) to span \(e\). This is an abstract extension by the modular-cut criterion: include the whole old matroid as well, and observe that any pair of the three chosen cuts has all four Venn cells nonempty (the apex is in the common exterior), so the hyperplanes meet in rank \(n-3\) and are not a modular pair. But \(\mathbf1_{A_{11}}+\mathbf1_{A_{22}}=\mathbf1_{A_{12}}+\mathbf1_{A_{21}}\) forces the fourth hyperplane to span \(e\) in any field representation. The example is supplementary, not a first solution to the older graphic-deletion nonrepresentability question of [Recski, *Some Open Problems in Matroid Theory*, Problem 7](https://doi.org/10.1111/j.1749-6632.1989.tb22468.x). In particular, [Slilaty–Zaslavsky 2024, §§4.3 and 4.5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i1p54/pdf/) give a nongainable cobiased graphic example and describe the field-coordinate construction and earlier Recski correspondence. The huge all-extension count versus (4) also shows that almost every labeled clique extension is nonrepresentable over every field.
