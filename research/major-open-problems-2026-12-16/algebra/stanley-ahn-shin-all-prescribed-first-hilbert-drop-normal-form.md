# Intrinsic normal forms at every prescribed first Gorenstein Hilbert drop

**Research draft, 19 December 2026.** [R401 on main, equation (12)](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/571eec0e8145a80d891a1ed5501ad810d8a87c27/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md) already gives the exact least embedding dimension for a prescribed drop \(h_1-h_2\), by a pencil inequality and a colex construction. The result below describes **every algebra at that threshold**, not just the numerical minimum and its monomial witnesses. It extends the [first strict drop](stanley-ahn-shin-first-hilbert-drop-equality-rigidity.md) and [binary-shadow interval](stanley-ahn-shin-binary-shadow-hilbert-drop-rigidity.md) within the same project. At endpoints where the coefficient space is full, it agrees with the full-Perazzo rigidity result.

**Theorem.** Let \(d\ge4\), \(D=d-1\), and let \(k\) have characteristic zero or prime characteristic \(>d\). For a prescribed integer \(\delta\ge1\), let \(b_l(s)\) be the number of degree-\(l\) divisors of the first \(s\) degree-\(D\) colex monomials. Set
\[
 q=\min\{s:s-b_2(s)\ge\delta\},\qquad b_l=b_l(q),\qquad
 C_l=\sum_{i=0}^l b_i,\qquad m=b_1,\qquad M=C_D.
\]
At the least embedding dimension \(r=M+m+1\), the standard graded Artinian Gorenstein algebras of socle degree \(d\) with \(h_1-h_2\ge\delta\) are exactly the apolar algebras of
\[
 F=\sum_{\alpha=1}^M X_\alpha G_\alpha(u_1,\ldots,u_{m+1})+R(u_1,\ldots,u_{m+1}). \tag{1}
\]
Here \(U=\langle u_1,\ldots,u_{m+1}\rangle\) is intrinsic, the \(G_\alpha\) are any basis of an \(M\)-plane \(\Omega\subset\operatorname{Sym}^D U\), and in \(S=\operatorname{Sym}(U^*)\) one imposes
\[
 I=\operatorname{Ann}_S(\Omega),\qquad
 \dim(S/I)_l=C_l\quad(0\le l\le D),\qquad
 (I_2I_{D-1})\circ R=0.                                             \tag{2}
\]
Thus (2) is an exact smaller coefficient parameter space, not an assertion that its constrained Grassmannian has a single orbit or an already known component classification. It is equivalent to require just its degree-two and degree-\((D-1)\) dimensions in addition to the stated dimension \(M\) of \(\Omega\). Every such algebra has the exact drop \(\delta\).

The remaining entries and isomorphism ambiguity are also explicit: for \(1\le j\le d-1\),
\[
 h_j=C_j+C_{d-j}+\operatorname{rank}\big[(b,c)\mapsto (bc)\circ R
                               \text{ on } I_j\times I_{d-j}\big].    \tag{3}
\]
Isomorphism is precisely linear change of \(U\) on \(\Omega\) and \(R\), together with overall nonzero scalar on \(R\) and shears \(R\mapsto R+U\Omega\). The theorem concerns the least embedding dimension for the **degree-one to degree-two** drop; it neither assumes nor concludes a later drop.

## 1. Saturation and a colex observation

Use ordinary homogeneous apolarity, valid in the stated characteristics. Write \(V=A_1\) and work temporarily over an algebraic closure. The first-step specialization of the [R401 pencil, §§2–4 and (12)](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/571eec0e8145a80d891a1ed5501ad810d8a87c27/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md#3-from-a-drop-to-a-numerical-certificate) uses a general \(P\in V\), \(W_P=\ker(P:V\to A_2)\), \(s=\dim W_P\), and the degree-\(D\) derivative system \(E_P=W_P\circ F\). Write \(c_l\) for its combined derivative dimensions and \(x_l\) for its single-direction dimensions. It gives
\[
 h_1-h_2\le s-c_2,\qquad
 r\ge\sum_{l=2}^D c_l+2(x_0+x_1),\qquad
 x_D=s,\quad x_0=1,\quad c_l\ge x_l\ge b_l(s).
\]
The last comparison uses the contraction lemma and inverse Macaulay growth. The first inequality implies \(s\ge q\); the cost on the right is bounded below by \(\sum_{l=0}^D b_l(s)+1+b_1(s)\), strictly increasing in \(s\) because its last shadow term is \(s\). Hence \(s=q\), each \(x_l=b_l\), and \(c_l=b_l\) for \(l\ge2\).

Let \(y\) be the least variable in colex and let \(T\) be the \(q\)-th term. A degree-\(l\) monomial \(v\) belongs to the shadow of a prefix exactly when \(v y^{D-l}\) is in that prefix: replacing the complementary factors by \(y\) moves a term no later. In particular each term adds one degree-two divisor if it has at most two non-\(y\) factors and none otherwise. Therefore \(s-b_2(s)\) has increments \(0,1\), its value at \(q\) is \(\delta\), and \(T\) has at least three non-\(y\) factors. These facts cover \(q\) immediately after plateaux as well.

The degree-two shadow with \(y\) omitted is exactly the lower shadow of the degree-three shadow with \(y\) omitted. Indeed the two greatest factors of \(T\) form the last degree-two non-\(y\) divisor in colex. To see the order claim, compare factor lists in decreasing order, for which colex is lexicographic; the two-factor initial segment of the list of any earlier term is no later. The third greatest factor of \(T\) is also not \(y\), so this last pair divides a non-\(y\) cubic already present. The lower shadow of a colex prefix is itself a colex prefix, including after deleting \(y\), proving equality. The counts in these two non-\(y\) shadows are \(b_2-b_1\) and \(b_3-b_2\), since multiplying by \(y\) bijects the preceding shadow onto the terms containing \(y\).

## 2. Green restriction identifies the moving base

The ordinary Green restriction bound for a generic linear form in a standard graded algebra over an infinite field is [Caviglia, Theorem 1.4 and its following characteristic remark](https://www.math.purdue.edu/~gcavigli/Articles/%5B9%5DA_Theorem_of_EakinSathayeGeen.pdf#page=3). Its bound for a Hilbert entry of size \(b_l\) is the number of terms in that colex prefix not containing the least variable: in the greedy binomial expansion each term \(\binom{a}{i}\) becomes \(\binom{a-1}{i}\). This counting interpretation follows by peeling the full initial block on the first variables, then factoring the last variable in the remainder and recursing on its degree. Thus here the bound is \(b_l-b_{l-1}\). We use Green only after extension to the infinite algebraic closure and retain the characteristic range of the apolar pencil above.

The quotient by the simultaneous annihilator of \(E_P\) is a level algebra \(B_P\) of socle degree \(D\): a nonzero class of degree \(<D\) has a complementary product detectable by a generator in \(E_P\), so is not socle. Its entries in degrees \(l\ge2\) are \(b_l\). For generic \(\ell\), Green at degree three says \(\dim(B_P/\ell)_3\le b_3-b_2\); the reverse bound is immediate from the domain dimension \(b_2\). Thus multiplication by \(\ell\) is injective from degree two to degree three. It is also injective from degree one to degree two: an element in the latter kernel multiplies degree one into the former kernel, so would be a socle element. Put \(v=\dim (B_P)_1\). We now have
\[
 \dim(B_P/\ell)_2=b_2-v,\qquad \dim(B_P/\ell)_3=b_3-b_2.
\]
By the exact shadow in §1 and inverse Macaulay growth, the latter entry requires \(b_2-v\ge b_2-b_1\). Conversely \(v\ge b_1=m\), since \(q\) is more than the total number of degree-\(D\) terms in \(m-1\) variables. Therefore \(v=m\). Equivalently, the system \(E_P\) has an essential variable \(m\)-plane \(U_P\subset V^*\), with \(U_P\subset P^\perp\) because \(P\circ E_P=0\).

Fix a general \(P\). For \(w\in W_P,\ v'\in W_Q\), the mixed derivative \(v'w\circ F\) lies in \(\operatorname{Sym}^{D-1}U_Q\) because \(v'\circ F\) uses only \(U_Q\). It is therefore annihilated by \(Q\). Consequently \((Q|_{U_P})(v'|_{U_P})\) is a quadratic annihilator of **all** of \(E_P\). For general \(Q\), its restriction to \(U_P\) is a generic \(\ell\) for the injection just proved, since \(V\to U_P^*\) is onto. Hence \(v'|_{U_P}=0\). The kernel \(W_Q\) varies regularly on its constant-rank open set, so this annihilation extends to all \(Q\) there; use a fixed maximal-rank minor locally. We conclude that
\[
 W'=\operatorname{span}_P W_P\quad\text{annihilates}\quad
 U=\operatorname{span}_P U_P.
\]

For \(\Omega=W'\circ F\), contraction by a generic \(Y\) has kernel \(W_Y\circ F\), of dimension \(q\), since \(W_Y\subset W'\) and \(F\) is concise. Put \(T_l=\Omega Y^{D-l}\), \(T_{-1}=0\), and \(K_l=\ker(Y:T_l\to T_{l-1})\). These kernels are an inverse system by the same R401 contraction lemma: a local rational lift \(g(Y)\in\Omega\) of \(f=Y^{D-l}g(Y)\in K_l\) satisfies \(Y^{D-l+1}g(Y)=0\); differentiating in any direction \(Z\) puts \(Z\circ f\) in \(T_{l-1}\), and it is killed by \(Y\). The coefficient \(D-l+1\) is invertible. Thus inverse Macaulay bounds \(\dim K_l\ge b_l\), and their sum telescopes to \(\dim\Omega=\dim W'\ge M\). Also \(\dim U\ge m+1\): a fixed \(m\)-plane cannot be contained in \(P^\perp\) for all general \(P\). Orthogonality and \(r=M+m+1\) force
\[
 \dim U=m+1,\quad W'=U^\perp,\quad \dim\Omega=M,\quad
 \dim K_l=b_l,\quad \dim\Omega Y^{D-l}=C_l.                            \tag{4}
\]
The spaces descend to \(k\), not merely to a finite or algebraically closed extension: take a rational basis of the kernel of multiplication by the universal linear form over \(k(P)\). Its constant linear annihilators are the solutions of the \(k\)-linear coefficient equations obtained by clearing denominators. Over the closure these are exactly \(W'^\perp=U\). Choosing a complementary coordinate system over \(k\), the \(X_\alpha\)-derivatives of \(F\) are a basis of \(\Omega\); subtracting the displayed sum in (1) leaves a polynomial killed by all these differentiators, hence a polynomial on \(U\).

## 3. Exact coefficient profile, converse and residual

Write \(H_l=\dim(S/I)_l\) provisionally. In the order-\(j\) derivative space of (1), the operators using exactly one transverse differentiator give the pure-base subspace \((I_{d-j})^\perp\) of dimension \(H_{d-j}\). All operators using at least two give zero. On base-only operators the projection to the one-transverse-variable part has kernel \(I_j\), giving dimension \(H_j\). The remaining pure-base rank is the image of \(I_j\circ R\) modulo \((I_{d-j})^\perp\), equivalently the bilinear rank in (3). This uses the degree-\((d-j)\) apolar pairing on the base.

In degree two, (4) gives \(H_2\ge C_2=1+m+b_2\) and \(H_{D-1}\ge C_{D-1}=M-q\). Their sum is \(r-\delta=h_2\), by saturation in §1. Both bounds are equalities, and the residual rank in this degree is zero. In particular \(\Omega S_1=\Omega Y\) since the two degree-\((D-1)\) spaces have equal dimension. Commuting contractions then gives \(\Omega S_a=\Omega Y^a\) for all \(a\), inducting on \(a\) by replacing one \(S_1\) by \(Y\). Equation (4) proves \(H_l=C_l\) for the entire coefficient profile. The rank formula now gives (2) and (3); in particular the coefficient ring has injective generic linear multiplication in every degree below \(D\), by duality.

Conversely, an \(M\)-plane on \(m+1\) variables with just the stated \(H_2,H_{D-1}\) already has this whole profile. It is concise, since \(M\) exceeds the dimension of all degree-\(D\) forms in \(m\) variables (sum the shadow dimensions of the complete prefix on \(m-1\) variables). Green on \(H_D=M\) gives \(\dim(B/Y)_D\le q\): the monomial set obtained by homogenizing all old shadow terms to degree \(D\) with one new least variable is colex initial, with \(M\) terms and exactly \(q\) avoiding that variable. Hence \(\Omega Y=\Omega S_1\) from \(H_{D-1}=M-q\), again making all combined derivatives equal to the single-direction ones. Their successive differences are the Hilbert entries of the inverse kernel system from §2, with top \(q\). So each difference is at least \(b_l\), and since they sum to \(M\), all are equalities. This proves the equivalence of the two rank tests with the full profile. Formula (3) then gives the embedding dimension and drop for every \(R\) satisfying (2), since \(I_1=0\). The coefficient locus is nonempty over \(k\): the above homogenized degree-\(D\) monomial set spans an example, whose degree-\(l\) divisors are obtained by exactly the same homogenization of the old shadows through \(l\).

For any converse presentation, the displayed \(U\) is the intrinsic base as well. Since \(\Omega Y=\Omega S_1\) for generic \(Y\), its adjoint is injective multiplication from degree \(D-1\) to \(D\) in \(S/I\), and levelness gives injectivity in all lower degrees. If \(v\in\ker(P:V\to A_2)\) for generic \(P\), the one-transverse-variable part of \(Pv\circ F=0\) says that \((P|_U)(v|_U)\in I_2\). The restriction \(P|_U\) is generic, so injectivity and \(I_1=0\) give \(v|_U=0\). The recovered span \(W'\) is contained in \(U^\perp\), and equality follows from their dimensions.

Finally \(U\Omega\) lies in the residual space cut out by (2): adjoint to multiplication by \(u\in U\) is differentiation by \(u\) on \(S\), and every such derivative of \(bc\), \(b\in I_2,c\in I_{D-1}\), belongs to \(I_D\) by the product rule and ideal property. The intrinsic \(U\) forces any graded isomorphism, equivalently a linear equivalence of inverse generators up to scalar, to preserve the base. Its complementary block can change the basis of \(\Omega\) arbitrarily, and its off-diagonal block adds precisely \(U\Omega\) to \(R\). Conversely these changes are induced by such block maps. This is the claimed isomorphism ambiguity; the rank parameter space in (2) is not otherwise classified here.

**Scope and sources.** Stanley's quartic example and the sharp low-socle thresholds of [Migliore–Zanello](https://arxiv.org/abs/1512.01433) are prior, as is the corresponding threshold of [Ahn–Shin (2017)](https://doi.org/10.1016/j.jalgebra.2017.01.008) when degree one dominates the Hilbert vector. [Bezerra–Gondim–Ilardi–Zappalà](https://arxiv.org/abs/2206.05572) study full Perazzo minima and the trivial-extension constructions are classical. The older numerical threshold, including all \(\delta\), is R401, not a new claim here. The addition is the necessary intrinsic base, its complete coefficient Hilbert function, and the converse residual description for every prescribed first drop. A targeted search for extremal algebras at arbitrary prescribed drops did not find that normal form. No claim concerns arbitrary higher embeddings at the same drop or all later-drop loci.
