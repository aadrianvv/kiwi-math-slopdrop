# Codimension-four Gorenstein unimodality and the two-cut bound in characteristic greater than half the socle

**Theorem.** Let \(A=S/I\) be a standard graded Artinian Gorenstein algebra, \(S=\mathbf k[x_1,x_2,x_3,x_4]\), of socle degree \(e\). Suppose \(\operatorname{char}\mathbf k=0\) or \(\operatorname{char}\mathbf k=p>\lfloor e/2\rfloor+1\). Then its Hilbert function is unimodal and
\[
 r_2(A):=\max\{q:(A/(L,M))_q\ne0\}\le\lfloor e/2\rfloor
\]
for general linear forms \(L,M\). The bound is attained in embedding dimension four over every infinite field in scope for every \(e\ge2\). For finite fields, the generic rank and reduction number refer to the scalar extension to an infinite field, not to the existence of an attaining pair of linear forms defined over the finite field.

[Migliore–Nagel–Zanello, Remark 3.4](https://arxiv.org/pdf/math/0703901#page=13) explicitly pose the codimension-four question, cite Stanley (1996, p. 66) and Valla (1998, Problem 2.19), and prove in characteristic zero the partial Theorems 3.1 and 3.3; see also [Seo–Srinivasan](https://arxiv.org/abs/1011.2732) for the initial degree at most four. The Kiwi [characteristic-zero theorem R402](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/algebra-and-coding/r402-codimension-four-unimodality/PROOF.md) and its [two-cut companion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/algebra/codimension-four-gorenstein-sharp-second-reduction-number.md) are prior in that characteristic. The new argument replaces their dominant-root mixed jets and generic smoothness by a two-stage linear restriction bound with incidence. This removes the separability obstruction and gives the stated uniform positive-characteristic range. No directly equivalent earlier unrestricted large-characteristic theorem was located. No claim is made for smaller characteristic, WLP, or the SI property.

## 1. Square-zero reduction and elementary binary rank

Extend scalars to an algebraic closure, preserving all Hilbert dimensions and generic ranks. We prove both assertions simultaneously by induction on \(e\), starting with \(e=0\). For the two-cut assertion it is enough to rule out a nonzero binary quotient in degree \(k=\lfloor e/2\rfloor+1\), since a quotient generated as an algebra in degree one cannot restart after a zero. Set \(j=e-k<k\). If such a quotient is nonzero generically, select rationally a nonzero \(G_\lambda\in A_k^*\cap(\operatorname{Sym}^k\lambda^*)^*\) for general two-dimensional \(\lambda\subset \mathbf k^4\), using kernel elimination. Here a binary functional on \(\lambda\) acts on \(S_k\) by restriction. Let \(E\) be the span of the \(G_\lambda\), identified with a subspace of \(A_j\) by the perfect socle pairing. Each vector is killed by the two forms vanishing on \(\lambda\). For two general planes these forms together span \(S_1\); the product of the selected vectors is therefore in the socle, but lies in degree \(2j<e\), and is zero. Rationality and density imply \(E^2=0\).

Let \(J\subset S\) be the preimage of \(\operatorname{ann}_A E\) and put \(h_l'=\dim (S/J)_l\). Thus \(h_k'=\dim E\) by duality, \(E\subset J_j/I_j\), and
\[
             \dim E+h_j'\le\binom{j+3}3,\qquad
             \dim E<\tfrac12\binom{k+3}3.                         \tag{1}
\]
For the strict bound use that \(h_l'/\binom{l+3}3\) is nonincreasing: pass to any monomial initial ideal, sample a uniform monomial of degree \(l+1\), delete a uniformly sampled letter, and obtain a uniform monomial of degree \(l\). Being standard is inherited by divisors. No special term order or Lefschetz assumption is used.

The binary apolar algebra of \(G_\lambda\) has Hilbert values \(\min(n+1,b,k-n+1)\), where \(b\le(k+2)/2\) is its first relation degree. This follows from its perfect pairing and the elementary binary fact that a nonzero subspace of homogeneous forms grows by at least one on multiplication by both variables. At a general base plane \(U\), write nearby planes as graphs of \(B:U\to W\) for a fixed complement \(W\). For \(F=H(u)Q(w)\) with \(\deg Q=n\), \(\deg H=k-n\), the evaluation germ \(G_{\operatorname{graph}B}(F)\) has order at least \(n\), and its degree-\(n\) term is \(G_U(H(u)Q(Bu))\). On matrices \(B=w_0\otimes\xi\) this is \(Q(w_0)G_U(H\xi^n)\). The forms \(\xi^n\) span the binary degree-\(n\) space because the characteristic is zero or greater than \(k\). The degree-\(n\) terms thus have rank at least \((n+1)\min(n+1,b,k-n+1)\). Summing distinct orders in the evaluation map, whose rank is \(\dim E\), gives
\[
 \dim E\ge S_0:=\frac{b(k+2)(k-b+2)}2 .                            \tag{2}
\]
If \(b\ge(k+2)/4\), the right side is at least \(3(k+2)^3/32>\frac12\binom{k+3}3\), a contradiction. Hence \(b<(k+2)/4\).

In this range the first binary apolar equation \(R_\lambda\) of degree \(b\) is unique up to scale and varies rationally on the Grassmannian. In an affine coordinate \(t\) putting all its roots off infinity, put \(C_\lambda=\mathbf k[t]/(R_\lambda(1,t))\). The functional \(G_\lambda\) factors through \(C_\lambda\) in degree \(k\), and the resulting functional is nonzero on the last nonzero maximal-ideal power of every local factor of \(C_\lambda\). Indeed, otherwise it would factor through the quotient that lowers that root's multiplicity by one, yielding an apolar equation of smaller degree. This uses the surjectivity of binary degree \(k\) onto \(C_\lambda\) and the definition of apolarity. Consequently its kernel contains no nonzero ideal. Dehomogenized images of \(J_l\) for any \(l\le k\) lie in this kernel, by multiplying by the dehomogenizing coordinate to reach degree \(k\).

## 2. Two generic cuts exclude a dominant root component

We use the following lifting identity. In a homogeneous ring \(R\), for \(T\subset R_l\) and a general nonzerodivisor linear form \(H\), set \(T_a=\{u\in R_{l-a}:H^a u\in T\}\), \(U_a=T_a\bmod H\). Then
\[
 \dim T=\sum_a\dim U_a,\qquad R_1 U_a\subset U_{a-1}\quad(a\ge1).   \tag{3}
\]
The kernels are \(HT_{a+1}\). For the inclusion extend \(u\) rationally as a solution at general \(H\), vary \(H\) in a direction \(D\), and differentiate to get \(H^{a-1}(a D u+H\dot u)\in T\), then reduce modulo \(H\). Here every index divided by is at most \(k<p\) in positive characteristic. The same proof works for arbitrary degree subspaces in a plane ring and for the hypersurface quotients used below.

Suppose that some component of the reduced root incidence \(Z=\{(x,\lambda):R_\lambda(x)=0\}\) dominates \(\mathbb P^3\). On the general-line open set each component in use dominates the Grassmannian and has dimension four, being generically finite over it. For a general point \(x\in\mathbb P^3\), this dominant component has a one-dimensional fibre of lines through \(x\). In the projective plane of line directions, its closure contains a projective curve and the open fibre includes a dense open part of at least one curve. The complement on that curve is finite. Thus a general plane \(H\) through \(x\) has a direction-line meeting the open part (a line meets a projective plane curve and a general line avoids any specified finite set). Equivalently, the lifted incidence \((x,\lambda,H)\) with \(\lambda\subset H\) dominates the point-plane flag space \((x,H)\). It is irreducible on this component, with plane fibres \(\mathbb P^1\) over \((x,\lambda)\), and also dominates the line-plane flag space \((\lambda,H)\). Restricting to any nonempty generic open of these flags therefore preserves dominance onto the point-plane space. By constructibility, for general \(H\) the admissible roots from this component sweep a dense subset of \(H\). This is an incidence argument and does not use separability of the map to \(x\).

Apply (3) to \(T=J_j\subset S_j\), using a general plane \(H\) and then a general projective line \(\lambda\subset H\). Let \(W_a\) be the image of \(U_a\) under restriction, dehomogenization, and reduction in \(C_\lambda\). Then \((1,t)W_a\subset W_{a-1}\), using the span of both products, and \(W_0\) lies in the preceding ideal-free kernel. Any nonzero subspace of \(W_0\) grows strictly on adding its \(t\)-multiple, since equality would make it an ideal of \(C_\lambda\). Consequently \(\dim W_a\le\max(0,b-1-a)\). In particular \(W_a=0\) for \(a\ge b-1\). At these indices each member of the fixed plane space \(U_a\) vanishes on all roots for generic lines in that plane, so the density just proved gives \(U_a=0\).

For \(0\le a\le b-2\), the dimension of the **actual binary restriction** of \(U_a\) before reducing modulo \(R_\lambda\) is at most
\[
 t_a\le \max(0,j-a+1-b)+b-1-a
     \le k-1-2a.
\]
The first term counts the possible binary multiples of \(R_\lambda\); the final inequality uses \(j\le k-1\), so \(\max(0,j-a+1-b)\le k-a-b\), which is nonnegative in this range. Also \(k-1-2a\ge0\), since \(b<(k+2)/4\). Apply (3) again, now to \(U_a\) in the plane ring and with its generic line as cut. Dehomogenized restrictions of successive lifted pieces into \(\mathbf k[t]\) obey \((1,t)Z_{r}\subset Z_{r-1}\), with \(\dim Z_0=t_a\). There is no nonzero finite-dimensional \(t\)-invariant subspace in \(\mathbf k[t]\), so \(\dim Z_r\le\max(0,t_a-r)\). Therefore
\[
             \dim J_j\le \sum_{a=0}^{b-2}\binom{k-2a}2
                   \le \frac{(b-1)k(k-b+2)}2 < S_0.              \tag{4}
\]
The empty sum for \(b=1\) is zero. For \(b\ge2\), use \(k(k-1)-(k-2a)(k-2a-1)=2a(2k-2a-1)\ge2a(2k-2b+3)\). The sum is bounded by \((b-1)[k(k-1)-(b-2)(2k-2b+3)]/2\), at most the displayed expression since \((b-1)k\ge(b-2)(2b-3)\). But \(\dim E\le\dim J_j\) since \(E\subset J_j/I_j\), contradicting (2). This excludes a dominant component, even one whose point map is inseparable.

## 3. Fixed surfaces and induction

The closure of a point image of any root component has dimension at least two because the line fibres through a point have dimension two. If the dimension is two, the component is dense in the full incidence of its irreducible surface with lines through its points; both have dimension four. General lines meet each such surface transversely and avoid intersections of distinct surfaces. Indeed the singular locus has codimension at least one in that irreducible surface over the algebraically closed field, and lines tangent at smooth points form an incidence of dimension at most three. With multiplicities, this identifies \(R_\lambda\) up to scalar with the restriction of one fixed degree-\(b\) polynomial \(P\), the product of those surface equations to their respective constant multiplicities. In particular \(PE=0\) and \(P\in J\). Notice that the construction of the reduced incidence and multiplicities requires no separability of the point map. If needed, separability for the distinct roots over the Grassmann function field follows because their irreducible degrees are at most \(b<p\).

Write \(R=S/(P)\), \(N(l)=\dim R_l\) with zero in negative degree, and \(B_0=\binom{b+1}3\). For each \(l\le k\) apply (3) twice to the image of \(J_l\) in \(R_l\). The cuts are nonzerodivisors at each stage, chosen not to contain a hypersurface component. On the final line the dehomogenized images lie in \(C_\lambda\); at the first-cut index \(a\), their dimensions are at most \(\max(0,b-1-a)\) exactly as above. The successive second-cut lifted images have dimension at most \(\max(0,b-1-a-r)\), by the same strict expansion in \(C_\lambda\), now at fixed \(a\). Hence the first-cut layers have dimension at most \(\binom{b-a}{2}\) for \(a<b-1\), and zero afterwards. Summing shows \(\dim\operatorname{im}(J_l\to R_l)\le B_0\). In particular
\[
 \dim E=h_k'\ge N(k)-B_0,\qquad
 \dim\operatorname{im}\big(E\to(A/PA)_j\big)\le B_0.             \tag{5}
\]
The latter inequality uses \(E\subset J_j/I_j\).

The projection kernel lies in \((0:_A P)\cap PA\) in degree \(j\). It is zero for \(l=j-b<0\) or \(P\in I\). Otherwise put \(A'=S/(I:P)\), \(A''=S/(I:P^2)\), with the zero ring allowed for \(A''\). Multiplication by \(P\) identifies \(A'_l\) with \((PA)_j\), and the part killed by another \(P\) has dimension \(\dim A'_l-\dim A''_l\). When nonzero the second polar is Gorenstein of socle degree \(e-2b\). Here \(2l\le e-2b\), so induction (and zero values at negative indices) bounds the kernel by
\[
  \dim A'_l-\dim A''_l
  \le \dim A'_l-\dim A''_{l-b}
  =\dim(A'/PA')_l\le N(l).
\]
The identity subtracts precisely the rank of the multiplication by \(P\) into degree \(l\). Combining with (5), using \(l\le k-b-1\), gives \(N(k)-N(k-b-1)\le2B_0\) even if the kernel was zero. In fact the left side equals \(b(b+1)(k-b+3/2)\): sum the \(b+1\) successive differences \(b(s-(b-3)/2)\) for \(k-b\le s\le k\). It exceeds \(2B_0\) under \(b<(k+2)/4\). This proves the binary cutoff.

Finally, if \(a_{i-1}>a_i\) for \(i\le\lfloor e/2\rfloor\), write \(c_q=\dim(S/(I:L))_q\), \(d_q=\dim(A/LA)_q\), and \(q_0=e-i+1\). The polar is Gorenstein of socle degree \(e-1\) for general \(L\) (the degenerate case \(A_1=0\) has \(e=0\)). Induction or the central symmetry of the odd polar gives \(c_{i-1}\le c_i\). Using \(a_q=c_{q-1}+d_q\) and both symmetries gives \(0<a_{i-1}-a_i=c_{i-1}-c_i+d_{q_0}-d_{q_0-1}\). Then \(d_{q_0}>d_{q_0-1}\) forces \((A/(L,M))_{q_0}\ne0\), contrary to the cutoff. The inductive characteristic condition only weakens for all these lower-socle polars.

For sharpness let \(m=\lfloor e/2\rfloor\) and take \(\binom{m+3}{3}\) points in the four-dimensional variable-dual space with linearly independent degree-\(m\) evaluations. Such points exist over an infinite field because the evaluations span the dual of the polynomial space. Their degree-\((e-m)\) evaluations are also independent, by multiplying test polynomials by a power of a linear form nonzero on all points. The apolar algebra of the sum of their degree-\(e\) evaluations then has no annihilator in degree \(m\), by the product pairing of these two evaluation maps. It has embedding dimension four for \(e\ge2\), and its binary quotient has full degree \(m\). This construction uses evaluations on \(S_e\), not ordinary differentiation of degree-\(e\) powers, so it remains valid when \(p\le e\).
