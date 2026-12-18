# Nonabelian group shifts can have no equal-entropy algebraic Bernoulli factor

## 1. Statements and source

An algebraic factor is a surjective, continuous shift-equivariant **group homomorphism**. A Bernoulli group shift is the full shift \(F^{\mathbb Z^d}\) over a finite group \(F\), with its coordinatewise group law. These definitions distinguish an algebraic factor from a topological factor of the underlying shift space.

**Theorem.** For every prime \(p\):
1. In every dimension \(d\ge2\) there is a nearest-neighbor nonabelian \(\mathbb Z^d\) group SFT of entropy \(\log p\) with no nontrivial algebraic Bernoulli group factor.
2. In every dimension \(d\ge1\) there is a nearest-neighbor nonabelian \(\mathbb Z^d\) group SFT of entropy \(2\log p\), topologically conjugate to the full \(p^2\)-shift and Bernoulli for its own Haar measure, for which the maximum entropy of an algebraic Bernoulli group factor is only \(\log p\). In particular it has completely positive Haar entropy.

This answers [Mike Boyle, *Open Problems in Symbolic Dynamics*, Contemporary Mathematics 469 (2008), §17, Questions 17.1 and 17.2](https://terpconnect.umd.edu/~mboyle/papers/openfinalsub3nov2007.pdf#page=18) in the negative, including Question 17.2 even under complete positivity of entropy. Mutual algebraic factor maps force equal entropy. The short wording of Question 17.1 omits “equal entropy,” but [Boyle's own *Group Shifts* lecture slides, Problem 3 on p. 19](https://www.pims.math.ca/files/boyle_v8.pdf#page=19) explicitly include that requirement; otherwise a one-point factor is always available. Part 1 rules out every nontrivial such factor, even if no equality of entropy is requested.

[Boyle–Schraudner, *Z^d Group Shifts and Bernoulli Factors*, ETDS 28 (2008), Theorems 3.2 and 6.5](https://math.umd.edu/~mboyle/papers/g7may07.pdf) prove the equal-entropy **topological** factor theorem for all group shifts and the **algebraic** theorem for abelian group shifts. Their Remark 3.4 shows an obstruction to a particular one-block homomorphism, not to all algebraic factors. Their §5 records earlier obstructions to algebraic **conjugacy**, including the abelian examples of [Kitchens, ETDS 7 (1987), §5](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C0C92A91AFA7C82D4B6AC409DFFF33D5/S0143385700003989a.pdf/div-class-title-expansive-dynamics-on-zero-dimensional-groups-div.pdf), Fagnani and Schmidt; these abelian shifts retain an equal-entropy algebraic factor by Theorem 6.5. [Wibmer, *Expansive dynamics on profinite groups*, arXiv:2008.00755, Theorem 6.13](https://arxiv.org/pdf/2008.00755#page=25) obtains a subnormal series of simple full shifts in one dimension, not a single equal-entropy algebraic Bernoulli quotient. Targeted literature and Cinna/Kiwi searches did not locate either of the following obstruction constructions.

## 2. Common elementary facts

Use the finite Heisenberg group \(H_p\) of triples over \(\mathbb F_p\), with
\[
(a,b,c)(a',b',c')=(a+a',b+b',c+c'+a b').
\]
Its order is \(p^3\), and its commutator with convention \(xyx^{-1}y^{-1}\) is
\[
[(a,b,c),(a',b',c')]=(0,0,a b'-a'b).
\]
This description also holds for \(p=2\). In both constructions below the third coordinate is unrestricted, and \(C=\{(0,0,c):c\in\mathbb F_p^{\mathbb Z^d}\}\) is a central closed subgroup. The defining restrictions on \(a,b\) are linear nearest-neighbor conditions, so the specified shifts are closed subgroups of \(H_p^{\mathbb Z^d}\), and are SFTs.

In each example we show that every single-site central spike is a commutator. Such spikes generate the finitely supported central configurations, which are dense in \(C\). Since all commutators lie in \(C\), the closure of the commutator subgroup is exactly \(C\). Then any continuous homomorphism to an abelian group kills \(C\), so any shift-equivariant abelian factor factors through the \(a,b\) quotient \(X/C\).

A nontrivial algebraic factor \(X\to F^{\mathbb Z^d}\) in either family has \(|F|\) a positive power of \(p\). Indeed compose the map with the origin projection onto \(F\), a surjective continuous homomorphism. Its kernel is open and hence contains the kernel of the restriction homomorphism to some finite set of sites. Thus \(F\) is a quotient of a subgroup of a finite product of the \(p\)-group \(H_p\), and is itself a \(p\)-group. Monotonicity of topological entropy bounds its order by \(\exp(h(X))\).

## 3. Crossed lines: no nontrivial factor

For \(d\ge2\), require \(a(v+e_1)=a(v)\) and \(b(v+e_2)=b(v)\) for every site \(v\). An \(N\)-box contains \(N^{d-1}\) independent choices of its \(a\)-line values and \(N^{d-1}\) independent choices of its \(b\)-line values; every choice extends because the two fields are independent. The \(N^d\) values of \(c\) are arbitrary. Its language size is exactly \(p^{N^d+2N^{d-1}}\), so \(h(X)=\log p\). Dropping the third field gives \(h(X/C)=0\).

At any site \(v\), choose the first configuration to have \(a\) the indicator of \(v+\mathbb Z e_1\) and \(b=c=0\). Choose the second one with \(b'\) the indicator of \(v+\mathbb Z e_2\) and \(a'=c'=0\). Their coordinatewise commutator is the \(c\)-spike at the unique intersection \(v\). By §2, every abelian factor has zero entropy. A nontrivial Bernoulli group factor must have \(|F|=p\) by entropy and the \(p\)-group restriction, and all such groups are abelian. Hence there is none. The plain projection onto the \(c\) field is an equal-entropy topological factor (not a homomorphism).

## 4. Coupled neighbors: even Haar-Bernoulli shifts can lose entropy algebraically

For \(d\ge1\), require \(b(v)=a(v+e_1)\) and leave \(a,c\) arbitrary. Projecting onto \((a,c)\) is a topological conjugacy with the full shift on \(\mathbb F_p^2\); the inverse recovers \(b\) from the single offset \(e_1\). In particular \(h(X)=2\log p\), and \(X/C\) is the full \(p\)-shift given by the homomorphism \(x\mapsto a\).

For the commutator at \(v\), take the first \(a\) field to be the indicator of \(\{v\}\), the second \(a'\) field the indicator of \(\{v+e_1\}\), both \(c,c'\) zero, and \(b,b'\) the required shifted \(a,a'\). Then \(a b'\) is the spike at \(v\), and \(a'b\) is identically zero because \(v-e_1\ne v+e_1\) in \(\mathbb Z^d\). Thus the same full central subgroup \(C\) is the closure of the commutator subgroup. Any algebraic Bernoulli factor must use a group of order at most \(p^2\) which is a \(p\)-group. Such groups are abelian (a group of order \(p^2\) has nontrivial center, and if its quotient by the center is cyclic it is abelian). Therefore that factor descends through \(X/C\), and has entropy at most \(\log p\). The \(a\)-projection attains this bound.

Finally, under the \((a,c)\) conjugacy the Haar probability of \(X\) is the independent uniform product measure on the \(a,c\) fields. To see this, left multiplication by an arbitrary fixed element sends \(a\) to its fieldwise translate by a deterministic field and sends \(c\) to \(c\) plus a field determined by the fixed element and \(a\). Conditional on \(a\), the translated \(c\) is again uniform product and remains independent of the translated \(a\). Hence this measure is left invariant and is Haar by uniqueness. It is a Bernoulli product measure with the claimed alphabet, not just a measure supported by a topologically Bernoulli system. Equivalently the finitely supported \((a,c)\) pairs produce dense homoclinic points, giving complete positivity by Boyle–Schraudner Proposition 2.5(4). This does not assert nonexistence of Bernoulli measure factors or topological factors.
