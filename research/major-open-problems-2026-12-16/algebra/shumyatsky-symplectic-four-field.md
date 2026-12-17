# Coprime commutators in every symplectic rank over \(\mathbb F_4\)

**Theorem.** Every element of \(\mathrm{Sp}_{2n}(4)\), \(n\ge1\), is a coprime commutator. More precisely it is \([X,Y]\) with \(|X|=3\) and with \(|Y|\) having no prime factors other than \(2,5\); alternatively it is such a commutator with \(Y\) unipotent and \(|X|\mid15\). Together with the [split-torus/unipotent theorem](shumyatsky-symplectic-unipotent-conjugator.md), this gives every symplectic rank over every even field with at least four elements. It leaves the all-rank \(q=2\) and odd-field questions open, and is another scope of [Kourovka Problem 18.117](https://eprints.maths.manchester.ac.uk/2087/1/18tkt.pdf#page=141), not the whole problem.

## 1. Isolate just one bad primary block

Use [Nielsen, Corollary 2.18](https://arxiv.org/pdf/2509.26237#page=9) to assume \(g=\mathcal L(C)\mathcal U(B)\), with \(B,C\) symmetric. This also holds in rank one by the elementary argument in the companion. As in that proof, \(H=BC\) on \(L\) and \(H^T=CB\) on \(L^*\) satisfy the polynomial intertwining relations with \(B,C\). Thus the primary direct sum of \(H\) on \(L\), together with its dual direct sum on \(L^*\), induces a \(g\)-invariant orthogonal symplectic direct sum: \(B\) and \(C\) preserve corresponding primary pairs. On all components other than \(h=1\), the same companion proof applies with the constant \(a=\xi\), where \(\xi\) is a root of \(\xi^2+\xi+1=0\) in \(\mathbb F_4\). It has order \(3\), and \((\xi-\xi^{-1})^2=1\); the only excluded residue in that proof is exactly \(h=1\). On these components \(X\) has order \(3\) and \(Y\) is unipotent.

Suppose that the remaining \(H\)-primary component has dimension \(d\) on \(L\). The characteristic polynomial of \(g\) on the paired \(2d\)-space is
\[
\det\big((x-1)^2 I-xH\big)=(x^2+x+1)^d .
\]
For the first formula, Schur complement at \(xI-I\) using the blocks of \(g\); interchanging \(CB\) and \(BC\) in the determinant is valid even if a shear is singular. Alternatively \(B,C\) are invertible on this particular component since their product is invertible there. The generalized eigenspaces at \(\xi,\xi^{-1}\) are complementary dual lagrangians. For instance the form \(J\) satisfies \(J(gv,w)=J(v,g^{-1}w)\), and on the same primary eigenspace the eigenvalues of \(g\) and \(g^{-1}\) are different; coprime annihilating polynomials imply the form vanishes on that same space. Nondegeneracy now pairs the two spaces perfectly.

Consequently on this component \(g=\mathcal D(G)\), where \(G\) has only eigenvalue \(\xi\). Put \(G\) in Jordan form. For a Jordan block of length \(k\), represent the first lagrangian block as the ring \(A=\mathbb F_4[\epsilon]/(\epsilon^k)\), with \(G\) equal to multiplication by \(u=\xi+\epsilon\); represent its dual by a second copy of \(A\) through the pairing \((a,b)\mapsto\varphi(ab)\), where \(\varphi\) extracts the \(\epsilon^{k-1}\) coefficient. This pairing is nondegenerate (multiply a polynomial with nonzero bottom term of degree \(j\) by \(\epsilon^{k-1-j}\)). Thus \(\mathrm{SL}_2(A)\) on \(A^2\) embeds in the corresponding symplectic group, by applying \(\varphi\) to the \(A\)-valued determinant pairing. The target here is \(\operatorname{diag}(u,u^{-1})\in\mathrm{SL}_2(A)\). We give two coprime factorizations on every such block.

## 2. An order-three first factor over the local ring

Let \(s=1\), and set
\[
b=\frac{s(1+u)}{u+u^{-1}},\qquad
X=\begin{pmatrix}b&1\\b(s+b)+1&s+b\end{pmatrix},\qquad
Z=\operatorname{diag}(u^{-1},u)X .
\]
The denominator has residue \(1\), so it is a unit. Both \(X,Z\) have determinant one and trace \(s\) (for \(Z\) use the defining equation for \(b\)). Their common characteristic polynomial \(x^2+x+1\) splits over \(A\) with unit root difference, so each has a decomposition into two rank-one free eigenspaces. The rank statement follows by the spectral idempotents, whose reductions have rank one, and freeness of projective modules over a local ring. Both \(X,Z\) have order \(3\).

At the residue field, subscripts \(0\) denoting reduction, we have
\[
X_0=\begin{pmatrix}\xi^2&1\\0&\xi\end{pmatrix},\qquad
Z_0=\begin{pmatrix}\xi&\xi^2\\0&\xi^2\end{pmatrix},\qquad
Y_0=\begin{pmatrix}\xi^2&\xi\\1&1\end{pmatrix}.
\]
Multiplication checks \(Y_0X_0=Z_0Y_0\) and \(\det Y_0=1\). Its characteristic polynomial \(x^2+\xi x+1\) is irreducible over \(\mathbb F_4\); its roots are nontrivial norm-one elements of \(\mathbb F_{16}^{\times}\), hence \(Y_0\) has order \(5\). Lift \(Y_0\) to a conjugator \(Y\) by matching eigenbases of \(X,Z\) lifting the prescribed residual ones. This initially has unit determinant with residue one; rescale one target eigenvector by the inverse determinant to normalize to \(\mathrm{SL}_2(A)\) without altering the reduction. The kernel of reduction to \(\mathrm{SL}_2(\mathbb F_4)\) is a 2-group, for example by the filtration \(I+\epsilon^j M_2(A)\) with additive elementary abelian successive quotients. Thus \(|Y|\) divides \(5\) times a power of two. Finally \(YXY^{-1}=Z\) and \(XZ^{-1}=\operatorname{diag}(u,u^{-1})\) prove the desired local commutator. Taking the direct sum with the good-primary witnesses gives the order-three assertion.

## 3. Optional unipotent second factor

In the same local formulas instead set \(s=\xi\). The characteristic polynomial of \(X,Z\) is now \(x^2+\xi x+1\); it divides \(x^5-1\) over \(\mathbb F_4\) by the norm-one calculation, so \(X,Z\) have order \(5\) over \(A\). At the residue field
\[
X_0=\begin{pmatrix}1&1\\\xi&\xi^2\end{pmatrix},\qquad
Z_0=\begin{pmatrix}\xi^2&\xi^2\\\xi^2&1\end{pmatrix},\qquad
Y_0=\begin{pmatrix}0&\xi^2\\\xi&0\end{pmatrix}.
\]
Now \(Y_0X_0=Z_0Y_0\), \(\det Y_0=1\), and \(Y_0^2=I\).

Both \(X,Z\) are cyclic over \(A\); for example \(e_2,Xe_2\) and \(e_2,Ze_2\) have invertible column determinants. Choose \(w\) lifting \(Y_0e_2\); then \(w,Zw\) is a basis (reduce modulo \(\epsilon\)) and the map matching \(e_2,Xe_2\) to \(w,Zw\) is a conjugator reducing to \(Y_0\). Its determinant \(d\) is a unit congruent to one. The centralizer \(A[X]\) is \(\mathbb F_{16}[\epsilon]/(\epsilon^k)\) and its matrix determinant is the norm to \(A\), by the cyclic basis. The norm on units congruent to one is surjective onto \(1+\epsilon A\): at each depth \(j\ge1\)
\[
N(1+\epsilon^j z)\equiv 1+\epsilon^j\operatorname{Tr}_{\mathbb F_{16}/\mathbb F_4}(z)
\pmod{\epsilon^{j+1}},
\]
and the trace is onto. Choose a unit reducing to one with norm \(d^{-1}\) and compose the provisional conjugator with this centralizer unit. The normalized \(Y\) reduces to \(Y_0\); its order is a power of two by the reduction kernel, so it is unipotent also on the embedded symplectic space. We then again have \([X,Y]=\operatorname{diag}(u,u^{-1})\). Direct summation with the good-primary factors combines orders \(3\) and \(5\) for \(X\), and only 2-powers for \(Y\). This completes the alternative assertion.

## Scope and prior

The lower-rank bounded instances covered by [Ferudun](https://eulersolve.org/papers/kou-18-117/) are not new individually. The point here is the uniform treatment including all Jordan lengths over this field. Both local proofs use the old identity-corner normal form only to separate off the single residue \(h=1\); neither asserts order control follows automatically from a general conjugacy-class product. No claim is made for arbitrary odd characteristic or the exceptional even field of order two.
