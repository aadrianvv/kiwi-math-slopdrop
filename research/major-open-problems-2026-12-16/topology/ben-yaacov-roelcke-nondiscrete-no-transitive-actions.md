# Nondiscrete uniform distance without a transitive complete metric space

Research manuscript, 18 December 2026.

**Theorem.** The connected Roelcke-precompact Polish group
\[
                  G=\operatorname{Homeo}^+([0,1])^{\mathbb N}
\]
has nondiscrete uniform distance, but every continuous, transitive isometric action of \(G\) on a complete metric space is on a singleton. This answers [Ben Yaacov, Question 4.5(ii), author PDF p.12](https://math.univ-lyon1.fr/~begnac/articles/NoTrans.pdf#page=12) negatively. Part (i) is not addressed. The preceding related Banff question is [§1 of the 2015 problem list](https://cdm.ucalgary.ca/article/download/71723/55020/218407#page=1).

In fact, for a countable product of Roelcke-precompact Polish groups, a nontrivial complete transitive isometric action exists if and only if it exists for one factor. We use Ben Yaacov's original factor-group example and Bohr theorem, not a new proof of either.

## 1. Complete metric quotients by normal orbit closures

Let \(X\) be a nonempty complete metric space with a continuous isometric action of a topological group \(P\), and let \(N\triangleleft P\). Define
\[
                     d_N(x,y)=\inf_{n\in N}d(x,ny).
\]
This is a pseudometric: symmetry uses \(n^{-1}\), the triangle inequality uses \(nm\) and isometry, and \(P\)-invariance uses normality. Let \(X_N\) be the corresponding metric quotient; its zero-distance classes are the orbit closures of \(N\). Indeed \(d_N(x,y)=0\) means \(x\) is in the closure of \(Ny\), and then symmetry and the triangle inequality identify the two closures. The quotient map is \(1\)-Lipschitz and onto.

To see completeness, choose from a quotient Cauchy sequence a subsequence with successive distances \(<2^{-j-1}\). Starting with any lift, choose the next lift in the \(N\)-orbit of an arbitrary representative of the next class, at \(d\)-distance \(<2^{-j}\) from the current lift. The lifts are Cauchy and converge in \(X\). Their images converge to the image of this limit, so the original quotient Cauchy sequence converges. The induced action on \(X_N\) is isometric and continuous: on a fixed class, displacement is bounded by displacement of any representative, and isometry then gives joint continuity. It remains transitive if the original action is transitive. In a product with \(N\) a subproduct kernel, it is an action of the complementary subproduct, by restriction to that natural embedded subgroup.

## 2. Finite products

Let \(P=P_1\times\cdots\times P_k\), where each \(P_i\) is Roelcke-precompact Polish and has no nontrivial complete transitive isometric space. Suppose \(P\) acts transitively on \(X\) as above. Take \(N_i=\prod_{j\ne i}P_j\), embedded with identity in position \(i\). By Section 1, \(P_i\) acts transitively on the complete metric quotient \(X_{N_i}\); by hypothesis it is a singleton. Thus every \(N_i\)-orbit is dense in \(X\).

For each \(g\in P_i\), the function \(y\mapsto d(gy,y)\) is constant: on a dense \(N_i\)-orbit this follows from commutation, and then from continuity. Fix \(x\in X\). Consequently
\[
                        \delta_i(g,h)=d(gx,hx)
\]
is a continuous bi-invariant pseudometric on \(P_i\). For example \(d(gx,hx)\) is the displacement of \(h^{-1}g\) at \(x\), and simultaneous right multiplication evaluates the same displacement at a different point, leaving it unchanged. Divide by the zero subgroup and complete in this metric. It is a complete metric topological group \(B_i\), since multiplication is uniformly continuous in the sum of the two distances and inverse is an isometry.

The group \(B_i\) is compact. Given \(\epsilon>0\), choose an identity neighborhood \(U\subseteq P_i\) of \(\delta_i\)-radius at most \(\epsilon/2\), and a finite \(F\) with \(P_i=UFU\) using Roelcke precompactness. Bi-invariance bounds the \(\delta_i\)-distance from \(u f v\) to \(f\) by the sum of the two displacements, so the image is totally bounded. The natural continuous homomorphism \(P_i\to B_i\) has dense image, and is surjective by [Ben Yaacov, Theorem 5.5](https://math.univ-lyon1.fr/~begnac/articles/NoTrans.pdf#page=13): any dense homomorphism to a compact group factors through the Bohr compactification, onto which a Roelcke-precompact Polish group maps surjectively. If \(B_i\) were nontrivial, it would itself be a nontrivial complete transitive isometric \(P_i\)-space by left multiplication and its completed metric. Therefore \(B_i\) is trivial. This makes every \(P_i\) trivial on \(X\), and transitivity forces \(X\) to be a singleton.

## 3. Countable products and the example

For the countable product \(P=\prod_i P_i\) of factors with the same hypotheses, let \(N^{(k)}\) be the tail subgroup trivial on the first \(k\) coordinates. A complete transitive isometric \(P\)-space \(X\) gives the analogous space \(X_{N^{(k)}}\) for the first \(k\) factors. Section 2 makes every such quotient a singleton, so all tails act densely. At any \(x\in X\), continuity at the identity implies that for every \(\epsilon>0\), some full tail subgroup moves \(x\) by less than \(\epsilon\) (an identity neighborhood restricts finitely many coordinates). A dense orbit in that ball puts all of \(X\) in its closure. Since \(\epsilon\) is arbitrary, \(X\) is a singleton. Conversely any factor's nontrivial action lifts to the product by projection. In fact, in an arbitrary transitive product action the tail displacements are uniformly small on all of \(X\), by normality and transitivity; hence these metric quotients approximate its metric uniformly.

For \(H=\operatorname{Homeo}^+([0,1])\) in the usual uniform topology, [Ben Yaacov, Theorems 3.2(iv) and 3.7](https://math.univ-lyon1.fr/~begnac/articles/NoTrans.pdf#page=7) establish Roelcke precompactness and the lack of nontrivial complete transitive isometric spaces. The group is Polish and path-connected: for \(f\in H\), the maps \((1-t)\operatorname{id}+tf\) give a continuous path through increasing homeomorphisms from the identity to \(f\). Products are connected and Polish. A product is Roelcke-precompact here since any basic identity neighborhood restricts finitely many coordinates, so a finite product of finite double-coset net sets covers in those coordinates, and the unrestricted coordinates impose no condition. Hence \(G=H^{\mathbb N}\) satisfies the full hypothesis of Question 4.5.

To check uniform distance, take a compatible left-invariant metric \(d_0\le1\) on \(H\), and use \(d_L(g,h)=\sum_{j\ge1}2^{-j}d_0(g_j,h_j)\) on \(G\). A fixed nonidentity homeomorphism in the \(j\)-th factor alone gives \(g^{(j)}\ne1\). For every \(f\in G\), \(d_L(g^{(j)}f,f)\le2^{-j}\), so \(d_u(g^{(j)},1)=\sup_f d_L(g^{(j)}f,f)\to0\). This property is independent of the compatible left-invariant metric, since two such metrics generate the same left uniformity and the uniform comparison persists on taking the supremum. This proves nondiscreteness and finishes the counterexample.

Focused searches by the exact question number, the uniform-distance language and product groups did not find this counterexample or the product closure argument stated earlier. The source's individual-group theorem and its Bohr theorem are the explicit imported inputs.
