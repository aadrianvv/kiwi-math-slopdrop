# General forms at the first power-ideal defect of size one
Research manuscript, December 17, 2026.

**Theorem.** Suppose \(n\ge6\), \(a=\lceil(n+3)/3\rceil\), \(d\ge a\), and \((n+2)(d-1)\equiv1\bmod3\). For \(n+2\) general degree-\(d\) forms in \(n\) variables in characteristic zero, the Hilbert function agrees with Fröberg's formula through
\[
                        t=\frac{(n+2)(d-1)+2}{3}.
\]
In fact one may leave \(n+1\) generators as powers of linear forms and perturb only the remaining power by one explicit monomial in suitable coordinates. In particular with six variables and eight forms this gives the extra degree \(8k-2\) for every \(d=3k\), \(k\ge1\). This is one uniform additional degree beyond the corresponding known power-ideal range, not a full Hilbert-series result except if the predicted value there is already zero.

## 1. Imported rank and a residue kernel vector

[Boij–Lundqvist, arXiv:2608.22823, Lemma 3.3, the calculation after (3.2), and Theorem 3.4](https://arxiv.org/pdf/2608.22823#page=8) give equality for the \(n+2\) powers up through \(g(n,d)=\lfloor((n+2)(d-1)+1)/3\rfloor=t-1\), and their excess at \(t\) is exactly one in the given congruence. Their exceptional pairs are not within this range, since at \(n=6\) we require \(d\ge3\), and \(n=7\) cannot satisfy the congruence. Their power coefficient at \(t\) is a positive integer, so the signed coefficient there, which is exactly one smaller, is nonnegative. It is the Fröberg target in this degree because the coefficients through \(t-1\) were strictly positive. No positivity assumption at \(t\) beyond nonnegativity is needed.

Write \(r=n+2\) for the number of generators and \(s=t-d\). In \(S=k[X_0,\ldots,X_{n-1}]\) let \(L(w)=\sum_{j=0}^{n-1} w^j X_j\). Pick distinct parameters \(z_0=0,z_1,\ldots,z_{n+1}\) and write \(L_i=L(z_i)\). The essential identity is
\[
                       r(s+1)=(n-1)t+2.
\]
Let \(c_{ij}=[w^{\,s-j}]\prod_{\ell\ne i}(z_i+w-z_\ell)^{-(s+1)}\) for \(0\le j\le s\). If a polynomial \(R\) has degree at most \((n-1)t\), the sum of the finite residues of \(R(w)/\prod_i(w-z_i)^{s+1}\) vanishes by the degree bound at infinity. Apply coefficientwise to \(L(w)^t\). Each \(j\)-th jet of this form at \(z_i\) is divisible by \(L_i^{t-j}\), hence by \(L_i^d\), so
\[
 \sum_i L_i^d a_i=0,\qquad
 a_i=L_i^{-d}\sum_{j=0}^{s}c_{ij}[w^j]L(z_i+w)^t \in S_s.       \tag{1}
\]
Put \(c=c_{0s}\ne0\) and \(F(w)=\prod_{\ell=1}^{n+1}(1-w/z_\ell)^{-(s+1)}\), so \(c_{0j}=c[w^{s-j}]F(w)\). Only \(a_0\) will be used in the perturbation.

## 2. A shifted Hankel cokernel form with prescribed local multiplicities

The congruence excludes \(n\equiv1\bmod3\), and \(2a\le n\) in the stated range (check \(n=6,8,9\), after which the ceiling bound is immediate). Use the degree-\(a\) form in dual variables
\[
                    \Delta'=\det(Y_{i+j+1})_{0\le i,j<a}.
\]
It vanishes with multiplicity at least \(a-1\) at each nonzero parameter point: its matrix has rank one there and a determinant term needs at least \(a-1\) variation columns. It vanishes with multiplicity \(a\) at parameter zero (all its entries have zero constant part there).

We construct \(B\), a product of \(b=t-a\) hyperplanes, each through \(n-1\) of the \(r=n+2\) marked points, i.e. omitting three. Let
\[
   M=s-a+1,\qquad N=d-1,\qquad b=M+N.
\]
Here \(M>0\): \(3s=(n-1)d-n\), \(d\ge a\), and \((n-4)a-n+3>0\). Prescribe \(N=d-1\) omissions at point zero and at most \(d-2\) omissions at each other point. Counts with total \(3b\) exist because \(3b-N\ge0\), and its difference from \((n+1)(d-2)\) is \(n+3-3a\le0\). Every individual count is \(\le b\). To realize the counts, concatenate the omission stubs of each label (all stubs of a given label consecutive) and assign them cyclically to residues \(0,\ldots,b-1\). Each residue receives exactly three stubs and no label repeats at a residue, since no label's run has length greater than \(b\). Repeated hyperplanes as factors are allowed. For each omission triple use the hyperplane whose restriction to the rational normal curve is the monic degree-\((n-1)\) polynomial with roots at the **other** nodes. This linear form in \(Y_0,\ldots,Y_{n-1}\) is uniquely prescribed by the polynomial.

The multiplicity of \(B\) at zero is at least \(M\), and its multiplicity at every other node is at least \(M+1\). Thus \(\Lambda=\Delta' B\) has degree \(t\) and multiplicity at least \(s+1\) at every node. The ordinary apolar differential pairing with these vanishing conditions annihilates each \(L_i^d S_s\): in local coordinates \(L_i=X_0\), these operators pair only with terms of non-\(Y_0\) degree at most \(s\). Hence \(\Lambda\) is an actual cokernel functional of the multiplication map for the old powers.

## 3. Collision evaluation of the first-variation pairing

Perturb just \(X_0^d=L_0^d\), by adding \(\varepsilon U\) with \(U=X_0^{d-a}X_a^a\). Define the normalized first-variation pairing by
\[
 \frac{\langle Ua_0,\Lambda\rangle}{a\,t!\,c}
 = \int_0^1 (1-A)^{a-1} [w^s,u^a]\,
       F(w)\Lambda(A,w,w^2,\ldots,w^a+u,\ldots,w^{n-1})\,dA .   \tag{2}
\]
The integral means the rational beta functional on polynomials in \(A\). For verification, a term of \(L(w)^t\) with non-\(X_0\) exponents \(\gamma_j\) and total \(q=\sum_j\gamma_j\) has coefficient \(t!/((t-q)!\prod\gamma_j!)\). Dividing by \(X_0^a\) and multiplying by \(X_a^a\) in (1), the differential pairing contributes \((t-q-a)!(\gamma_a+a)!\prod_{j\ne a}\gamma_j!\) from exponents. The \(u^a\)-coefficient supplies \(\binom{\gamma_a+a}{a}\), and integration supplies \((t-q-a)!(a-1)!/(t-q)!\), yielding exactly the normalization of (2). Terms with negative \(Y_0\)-exponent do not occur. The convolution by \(F\) records the \(c_{0j}/c\) weights.

We evaluate the right side at the **common limit** \(z_1=\cdots=z_{n+1}=1\), only as a continuity test for the pairing, not for any generic rank. At the arguments of (2) the Hankel matrix is \(w v v^{\mathsf T}+uJ\), where \(v=(1,w,\ldots,w^{a-1})^{\mathsf T}\) and \(J\) is the anti-diagonal permutation. The determinant lemma gives, exactly as a polynomial,
\[
           \Delta'=\det(J)\bigl(u^a+a w^a u^{a-1}\bigr).
\]
Indeed \(v^{\mathsf T}Jv=a w^{a-1}\). At \(u=0\) the \(M\) hyperplanes through zero in \(B\) evaluate to \(w(w-1)^{n-2}\), and the other \(N\) evaluate to \((-1)^{n-1}(R-(1-A))\), \(R=(1-w)^{n-1}\). The coefficient of \(u\) in a through-zero hyperplane is \(\pm\binom{n-2}{a-1}\ne0\), identical for all through factors in the collision limit. Also \(F=(1-w)^{-(n+1)(s+1)}\) there.

Up to a common nonzero sign, the contribution of the \(u^a\) determinant term in (2) is
\[
 [w^{a-1}] (1-w)^{-\alpha}\int_0^1 y^{a-1}(R-y)^N\,dy,
 \qquad y=1-A,\quad \alpha=(n+1)(s+1)-(n-2)M.
\]
Replacing the integration upper bound 1 by \(R\) changes the answer by \(O(w^{N+1})=O(w^d)\): on the extra interval substitute \(y=R+u'(1-R)\), giving an exact factor \((1-R)^{N+1}\). Since \(d\ge a\), the error disappears in the extracted coefficient. The completed beta integral is a constant times \(R^{N+a}\). But
\[
 (n-1)(N+a)-\alpha=a-2
\]
using \(3s=(n-1)d-n\), so the coefficient of degree \(a-1\) in \((1-w)^{a-2}\) is zero.

For the determinant term \(a w^a u^{a-1}\), we need one \(u\)-derivative from \(B\). If it falls to an outer factor, the minimal \(w\)-degree is \(M+a=s+1\), so this contributes nothing. Falling to a through factor removes one \(w\): the exact lowest degree is \(M-1+a=s\). Thus the extracted term gives a nonzero signed constant
\[
             \pm aM\binom{n-2}{a-1}\int_0^1(1-A)^{a-1} A^N\,dA .
\]
This is the entire surviving collision pairing. It proves that the original first-variation pairing is nonzero for distinct nonzero parameters sufficiently close to 1.

## 4. Genericity and rank conclusion

The collided set itself was only used to verify a continuous normalized explicit expression. The generic power ranks are an open condition in the distinct points. This open set has a nonempty restriction to the rational-normal-curve parameter slice with \(z_0=0\): \(n+2\) general points in \(\mathbb P^{n-1}\) lie on a rational normal curve (the fact used by [Boij–Lundqvist after Theorem 2.1](https://arxiv.org/pdf/2608.22823#page=3)), and projective changes and reparametrization preserve these ranks while placing the first node at zero and the others at finite parameters. Consequently choose rational, distinct parameters in the real open near the collision that also have the generic ranks. The pairing nonzero there means the first variation maps the special kernel nontrivially to the special cokernel. In bases putting the old matrix in rank normal form, the bordering minor corresponding to the nonzero kernel-to-cokernel entry has nonzero first-order coefficient. Thus the pencil gains at least one rank. Exactly one rank was missing. The old pure-power specialization already gives all earlier bounds, so openness and the Fröberg lexicographic lower bound give all coefficients through \(t\). In the case where the predicted coefficient there is zero, later degrees vanish by propagation. The calculations with rational parameters also certify nonvanishing over any characteristic-zero field.

## 5. Boundaries

Other congruences have higher first defects and require joint perturbative rank, not just one pairing. The theorem does not prove that the modified power tuple gives the Fröberg function at any subsequent positive degree. The \(n=5\) analog is already within the project's full equal-degree theorem; it is an alternate route only. The six-variable direct cubic computation is a special case and should not be counted separately. The [equal-degree result of Boij–Dannetun–Lundqvist](https://arxiv.org/abs/2605.03872) covers the second nontrivial degree, and [Van Duc Trung](https://arxiv.org/abs/1803.04997) gives differently separated degree conditions for at most $n+2$ forms. Targeted searches located the exact previously known pure-power range, not a prior generic deformation that removes this one-dimensional defect across the stated congruence family; priority remains provisional.
