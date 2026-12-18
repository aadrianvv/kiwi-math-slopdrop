# Only squared minors are universally Rayleigh on the positive orthant

For a full-row-rank real \(d\times m\) matrix \(V\), define
\[
 P_{V,\alpha}(z)=\sum_{\substack{I\subset[m],\,|I|=d\\ \det V_I\ne0}}
             |\det V_I|^\alpha z_I .
\]
The exponent \(\alpha=2\) is the only real exponent for which every such polynomial is ordinary Rayleigh on the positive orthant. The nonbases are omitted even when \(\alpha\le0\). One fixed integer matrix of rank seven with fourteen columns witnesses failure at the all-ones vector for **every** other exponent. This is a positive-orthant statement, not just failure of real stability.

**What is prior.** The universal real-stability exponent classification already follows from [Choe–Oxley–Sokal–Wagner, Example 11.5, pp. 77–78](https://arxiv.org/pdf/math/0202034#page=77): the normalized non-Fano family is stable if and only if its distinguished coefficient is four, which for determinant powers means \(2^\alpha=4\). [Brändén–González D'León, Example 4.1, p. 7](https://arxiv.org/pdf/0906.1071#page=7) explicitly extend that to the whole positive non-Fano stable-weighting space, a single variable-rescaling orbit. Both their result and the direct prior consequence for a real non-Fano minor or its dual are recalled in §2, with a short alternate calculation. No novelty is claimed for those facts or for the low-rank comparison in §3.

[Srivastava's 2015 interlacing-families problem list, §3](https://math.berkeley.edu/~nikhil/courses/270/open.pdf#page=2) asks the volume-polynomial (exponent one) warm-up, separately from the \(L^1\) Weaver partition question. The exponent-one disproof is prior, in particular already by COSW Example 11.5. [ProbXiv's August 2026 record](https://probxiv.com/problems/math-270-interlacing-families-open-problems-5) gives another explicit exponent-one zonotope nonhyperbolicity witness. At this same single exponent, [Skorupiński, arXiv:2608.07702](https://arxiv.org/abs/2608.07702) gives a four-dimensional zonotope violating volume log-submodularity on addition of two segments, a positive Rayleigh violation, and [Sra et al., arXiv:2608.29595v1, Appendix A](https://arxiv.org/html/2608.29595v1) exhibits another. These are scope comparators, not new exponent-one claims. The contribution here is the exact *ordinary* Rayleigh classification for all real exponents with a common integer witness at positive unit inputs. Neither the \(L^1\) Weaver partition nor thin trees are addressed.

## 1. An ordinary Rayleigh violation at every subquadratic exponent

For a polynomial multiaffine in two distinguished variables \(x,y\) write \(P=D+Bx+Cy+Axy\), evaluating all other variables at one. Its Rayleigh difference \((\partial_xP)(\partial_yP)-P\partial_{xy}P=BC-AD\) is independent of \(x,y\). A negative value violates ordinary Rayleigh, and in particular real stability.

For the subquadratic witness, in \(\mathbb R^5\) take distinguished columns \(e_0\) and \(w=e_1+e_2+e_3+e_4\), and the eight other columns \(v_i^\pm=e_i\pm e_0\), \(1\le i\le4\), which come in four types. Use \(x\) for \(e_0\) and \(y\) for \(w\). Directly,
\[
 B=16,\qquad A=32,\qquad D=32\,2^\alpha,\qquad
 C=16\,\mathbb E|S_4|^\alpha+48\,2^\alpha ,
\]
where \(S_4=\epsilon_1+\cdots+\epsilon_4\) for four independent fair signs, with zero terms omitted in the expectation. Indeed, when \(e_0\) is present, choose respectively four distinct types or three distinct types if \(w\) is present; every determinant then has modulus one. With neither distinguished column, exactly one type must be doubled and the other three represented once; there are \(4\cdot2^3\) choices, determinant modulus two. With \(w\) alone, taking four different types gives determinant modulus \(|\sum_i\epsilon_i|\) by eliminating the coordinate components of \(w\); taking one doubled and one missing type gives modulus two, with \(4\cdot3\cdot2^2\) choices. Taking two doubled types cannot span. The probabilities of \(|S_4|=4,2\) are \(1/8,1/2\), respectively. Therefore
\[
                      BC-AD=2^{\alpha+5}(2^\alpha-4).
\]
This is strictly negative for every \(\alpha<2\), in the same fixed matrix at all variables one.

For \(\alpha>2\), take the four columns \(e_1,e_2,e_1+e_2,e_1-e_2\) in \(\mathbb R^2\), with the first two distinguished. Then \(A=1,\ D=2^\alpha,\ B=C=2\), giving \(BC-AD=4-2^\alpha<0\). Their direct sum with the rank-five example gives the single rank-seven integer configuration: the generating polynomial is a product in disjoint variables, so a negative Rayleigh difference in either block is multiplied by the positive square of the other polynomial at one. For each fixed \(\alpha>0\), \(\alpha\ne2\), by continuity one can also perturb the relevant witness to make all maximal minors nonzero without losing strict negativity. This last perturbation assertion is not made for \(\alpha\le0\).

At \(\alpha=2\), Cauchy–Binet gives \(P_{V,2}(z)=\det(V\operatorname{diag}(z)V^T)\), which is nonzero when all imaginary parts are positive by positive definiteness of the imaginary part. This proves the universal classification. The same examples rule out any universal stronger Rayleigh-type condition for the other exponents.

## 2. Non-Fano weight rigidity: alternate proof of a known result

Label the non-Fano matrix by
\[
 v_1=e_1,\quad v_2=e_2,\quad v_3=e_3,\quad
 v_4=e_1+e_2,\quad v_5=e_1+e_3,\quad v_6=e_2+e_3,\quad
 v_7=e_1+e_2+e_3 .
\]
The only nonbases of size three are \(124,135,236,167,257,347\). The basis \(456\) has determinant modulus two, and the other 28 bases have modulus one. This follows directly from the columns: a triple containing a unit vector is a two-by-two zero-one determinant; among the four other columns the only modulus two is on \(456\). The three nonunit labels \(4,5,6\) off the set \(F=\{1,2,3,7\}\) each encode two opposite edges of the tetrahedron on \(F\): the edges \(ij\) such that \(ijc\) is a nonbasis.

Suppose real positive weights on these 29 bases give a real-stable polynomial. Use the [degenerate quadrangle identity, Brändén–González D'León, Theorem 2.1](https://arxiv.org/pdf/0906.1071#page=3): if \(i,j,c\) is a nonbasis and four triples \(iju,ijv,icu,icv\) are bases on distinct \(i,j,c,u,v\), the ratio \(w_{iju}/w_{icu}\) equals \(w_{ijv}/w_{icv}\). First rescale the four variables on \(F\) so that all four weights on \(FFF\) equal one. In logarithms the system has coefficient matrix \(J_4-I_4\), hence is invertible. For each \(i\in F\) and \(c\in\{4,5,6\}\), take \(j\) as the opposite-edge partner of \(i\) in the pairing encoded by \(c\). The identity with the two remaining \(F\) vertices shows that \(w_{icu}\) does not depend on the allowed \(u\in F\). For fixed \(c\), the graph of the allowed \(F\) pairs is the connected complement of a matching in \(K_4\), so all \(FFc\) weights have the same value. Rescale the variable of \(c\) to make that value one. Finally for \(i\in F\) and distinct \(c,d\in\{4,5,6\}\), apply the same identity in contraction by \(i\), comparing \(j\) and \(c\) against \(d\) and any \(u\in F\setminus\{i,j\}\). The three already normalized weights force \(w_{icd}=1\). Now all weights except \(w_{456}=u\) are one.

Take the Rayleigh difference for \(1,2\) and evaluate the five other variables in order \(3,4,5,6,7\) as follows:
\[
\begin{array}{c|rrrr|r}
 (z_3,z_4,z_5,z_6,z_7)& D&B&C&A&BC-AD\\ \hline
 (2,-2,1,-2,-2)&4+4u&-10&2&-1&4(u-4)\\
 (1,-1,-1,-1,-1)&2-u&2&2&-2&-2(u-4).
\end{array}
\]
The table is obtained by summing monomials over all triples other than the six nonbases, giving \(456\) weight \(u\). For real stability a multiaffine real polynomial has nonnegative Rayleigh differences at *all real* inputs (e.g. [Brändén, Theorem 5.6](https://arxiv.org/abs/math/0605678)); this forces \(u=4\). Conversely \(u=4\) is the squared-determinantal polynomial just proved stable. This establishes the exact rescaling orbit.

Every real representation with this support is projectively equivalent to the displayed matrix: the four \(F\)-points form a projective frame, and the other points are the intersections of the two lines of the corresponding opposite-edge pairs. Row changes and nonzero column scalings change \(P_{V,\alpha}\) only by a constant and positive variable scalings. Deletion of a noncoloop and contraction of a nonloop give the same determinant-power construction for the corresponding representation by setting a variable to zero, or differentiating and using a row coordinate with the contracted column equal to a unit vector. These operations preserve real stability when the result is nonzero. Stability also passes to the coefficient-complement polynomial under \(z_i\mapsto -1/z_i\) and multiplication by \(\prod_i z_i\) (up to one global sign); complementary maximal minors of a real orthogonal row complement agree in modulus up to a common constant. Hence either of the two indicated minors obstructs every exponent other than two.

## 3. Low rank or corank: comparison

In rank two, choose a common affine chart for all nonzero columns by a row change. After positive variable rescalings the coefficients are \(|a_i-a_j|^\alpha\), with \(a_i\in\mathbb R\) the slopes. For \(0<\alpha<2\) the matrix with these entries is conditionally negative semidefinite on the zero-sum hyperplane: use the integral of \(1-\cos(t(a_i-a_j))\) against a positive multiple of \(t^{-1-\alpha}\,dt\), and the resulting squared Fourier sum with negative sign. For \(\alpha=2\) the same property follows by expanding the squares. Thus this symmetric matrix has at most one positive eigenvalue. If the associated quadratic vanished at \(x+iy\) with \(y>0\), its real and imaginary equations would give two quadratic-form-orthogonal vectors \(x,y\) of equal strictly positive quadratic value, contrary to the inertia bound. (The value at \(y\) is positive because the rank is two.) This proves real stability; corank two follows by the stated complementary-minor duality. Ranks zero and one, or their duals, give a monomial or a linear polynomial, so cause no exception.
