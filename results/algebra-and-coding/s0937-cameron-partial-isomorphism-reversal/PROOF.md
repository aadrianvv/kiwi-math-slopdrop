# Endomorphisms can outnumber partial isomorphisms exponentially

**Original scope.** [Cameron’s Problem 89](https://cameroncounts.github.io/web/QM/oldprob.html) asks which finite groups have as many subgroup-pair isomorphisms as endomorphisms. In [*Endomorphisms and partial isomorphisms*, Semigroup Forum 111 (2025), 538–539](https://doi.org/10.1007/s00233-025-10514-5), Cameron proves equality for all finite abelian groups and notes that every nonabelian group of order at most 63 has strictly more partial isomorphisms than endomorphisms, then asks whether this strict direction holds for all nonabelian groups. We answer that published question negatively, by a single family of class-two exponent-\(p\) groups with an exponential gap in the opposite direction. This does **not** classify equality or produce a nonabelian equality case for the older formulation. A targeted search for the question, its follow-ups, and this group family found no direct prior reverse-gap result.

**Theorem.** For every odd prime \(p\) and integer \(b\ge10\) there is a finite nonabelian group \(G_{p,b}\) of order \(p^{3b+2}\) with
\[
\frac{|\operatorname{PIso}(G_{p,b})|}{|\operatorname{End}(G_{p,b})|}
 \le 4(2b+1)(4b+1)\,p^{-3b^2/2+12b+6}<1 .
\]
Here \(\operatorname{PIso}\) counts every isomorphism between two subgroups, with its domain and codomain specified.

## 1. The evaluation group and its endomorphisms

Over \(\mathbb F_p\), take vector spaces \(B,W\) of dimensions \(b,2\), and write \(U=\operatorname{Hom}(B,W)\). On \(G=U\oplus B\oplus W\), use the law
\[
(A,x,w)\cdot(A',x',w')=
 (A+A',x+x',w+w'+\tfrac12(Ax'-A'x)).
\tag{1}
\]
Bilinearity makes this associative, and the commutator is the central vector \(Ax'-A'x\). Every element has order dividing \(p\). The center and the commutator subgroup both equal \(W\): the evaluation form has zero radical on \(U\oplus B\), and every \(w\in W\) is an evaluation \(Ax'\) for any fixed \(x'\ne0\). All subgroups are linear subspaces under the displayed coordinates, since powers give scalar multiplication and vector addition is the group product corrected by minus one-half the commutator. The same reasoning shows that subgroup isomorphisms are linear in these coordinates. It applies to \(G\times G\) as well.

The quotient \(G/W\) and the subgroup \(U\oplus W\subseteq G\) are elementary abelian of dimensions \(3b\) and \(2b+2\). Composing the quotient map, an arbitrary linear map between these spaces, and the inclusion gives distinct endomorphisms. In particular
\[
|\operatorname{End}(G)|\ge p^{6b^2+6b}.                                    \tag{2}
\]

## 2. Turning partial isomorphisms into isotropic subspaces

Let \(H\) be the graph in \(G\times G\) of any partial isomorphism. Its two coordinate projections are injective. Thus \(D=H\cap (W\oplus W)\) is the graph of a linear isomorphism between subspaces of the two copies of \(W\); extend it to the full graph \(C=\{(w,Lw):w\in W\}\) of some \(L\in\operatorname{GL}(W)\). For this upper bound we may count a given \(H\) for more than one choice of \(L\).

Modulo \(C\), the central bracket of \(G\times G\) becomes the second bracket minus \(L\) times the first. In the complementary coordinates \((A_1,A_2,x_1,x_2)\), identify \(X=(x_1,x_2)\in B\oplus B\) and the linear map \(A=(-L A_1,A_2)\) from \(B\oplus B\) to \(W\). The bracket is then exactly \(AX'-A'X\) in a copy of \(W\). Because \([H,H]\subseteq D\subseteq C\), the image \(S\) of \(H\) in \((G\times G)/(W\oplus W)\), in these coordinates, is isotropic for this evaluation form.

For fixed \(L\) and \(S\), choose \(D\le C\) in at most \(p+3\) ways. A linear subspace \(H\) with central kernel \(D\) and projection \(S\) is the inverse image, modulo \(D\), of a graph of a linear lifting map \(S\to (W\oplus W)/D\), relative to the fixed vector-space splitting. Hence there are at most \(p^{4\dim S}\) choices for each \(D\), even ignoring subgroup and injectivity conditions. The crude bound \(\dim S\le4b\) is established below. Including all \(L\), the lifting multiplicity is at most \(p^{16b+6}\), since \(|\operatorname{GL}_2(p)|\le p^4\) and \(p+3\le p^2\).

## 3. The exact isotropic-space count and comparison

Write \(B'=B\oplus B\), \(U'=\operatorname{Hom}(B',W)\), with dimensions \(2b,4b\). Suppose an isotropic space \(S\le U'\oplus B'\) projects onto \(T\le B'\) of dimension \(t\), and \(S\cap U'=J\) has dimension \(u\). Every \(A\in J\) annihilates \(T\), by pairing \((A,0)\) with lifts of each vector of \(T\). Thus \(0\le u\le 4b-2t\), and \(\dim S=u+t\le4b\). The number of choices at these dimensions is exactly
\[
\begin{bmatrix}2b\\t\end{bmatrix}_p
\begin{bmatrix}4b-2t\\u\end{bmatrix}_p
p^{\,t(4b-u)-2\binom t2}.                                           \tag{3}
\]
Indeed the first two factors select \(T\) and \(J\), where \(J\) lies in the space of maps annihilating \(T\). The lift is a linear map \(T\to U'/J\). Restriction gives a surjection \(U'/J\to\operatorname{Hom}(T,W)\). The only remaining condition is that evaluating the lift at another vector of \(T\) gives a symmetric \(W\)-valued bilinear form, which imposes the \(2\binom t2\) independent equations in (3).

For \(p\ge3\), the product formula gives \(\begin{bmatrix}m\\i\end{bmatrix}_p\le2p^{i(m-i)}\), since \(\prod_{j\ge1}(1-p^{-j})\ge1-\sum_{j\ge1}p^{-j}\ge1/2\). The exponent in (3) is therefore at most
\[
6bt-2t^2+(4b-3t)u-u^2+t.
\]
For every \(u\ge0\) the terms involving it are at most \((4b-3t)_+^2/4\). If \(t\le4b/3\), the resulting quadratic before the final \(+t\) is \(4b^2+t^2/4\le40b^2/9<9b^2/2\). If \(t\ge4b/3\), it is \(6bt-2t^2\le9b^2/2\). Using \(t\le2b\), summing over dimensions, and applying the lifting bound gives
\[
|\operatorname{PIso}(G)|\le4(2b+1)(4b+1)\,p^{9b^2/2+18b+6}.
\]
Division by (2) proves the claimed ratio. For \(b\ge10\), \(4(2b+1)(4b+1)\le3^b\) by the base check and the consecutive quotient \(<3\). Also \(3b^2/2-13b-6>0\) there. Thus the example with \(p=3,b=10\), for instance, is a strict reversal. No minimal-size assertion is made.
