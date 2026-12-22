# Exact finite h-vector envelopes at prescribed depth, and the sharp continuous lower envelope

Same-package companion to the [smooth Wagner–Welzl upper extremizers](wagner-welzl-sharp-random-hull-at-prescribed-halfspace-depth.md), 19 December 2026. The componentwise inequalities are old. The new claims are exact *simultaneous finite attainment* and the full admissible discrete \(h\)-vectors, and hence sharpness of the continuous lower hull-depth profile at every sample size. Bukh–Matoušek–Nivasch already established the simplicial (\(N=d+1\)) lower asymptotic.

## 1. Exact finite theorem

Fix \(d\ge2,\ n\ge d+1\), put \(D=n-d-1\), \(s=\lfloor D/2\rfloor\), and assume \(S\cup\{0\}\) is in affine general position, with \(S\) consisting of \(n\) distinct nonzero points in \(\mathbb R^d\). Write \(a\) for the halfspace depth count of zero in \(S\), and \(F_k\) for the number of \((d+1+k)\)-subsets whose hull contains zero. Use zero for binomial coefficients with integer upper index smaller than the nonnegative lower index. Define \(h_j=h_j(S,0)\), \(0\le j\le D\), by the invertible transform \(F_k=\sum_{j=0}^D\binom jk h_j\).

The feasible depths are \(0,\ldots,s+1\). At depth zero all \(h_j\) vanish. At every depth \(1\le a\le s+1\), both componentwise extremes
\[
 L_j=\binom{\min\{j,D-j,a-1\}+d}{d},
 \qquad
 U_j=\binom{\min\{j,D-j\}+d}{d}
        -\binom{\min\{j,D-j\}-a+d}{d}
 \tag{1}
\]
are attained, each by one \(S\) simultaneously for all \(j\). Consequently \(\sum_j\binom jk L_j\) and \(\sum_j\binom jk U_j\) are the exact smallest and largest \(F_k\) at that depth, simultaneously for all \(k\).

More generally, all feasible nonzero \(h\)-vectors at depth \(a\) are precisely the palindromic vectors with \(h_0=1\) whose first differences \(g_0=1,\ g_j=h_j-h_{j-1}\), \(1\le j\le s\), are a truncated Hilbert function of a standard graded quotient of the polynomial ring in \(d\) variables and satisfy
\[
 g_j=\binom{j+d-1}{d-1}\quad(0\le j<a),\qquad
 g_a<\binom{a+d-1}{d-1}\quad\text{if } a\le s.
 \tag{2}
\]
In (2) only indices \(\le s\) are considered.

**Old bounds and depth test.** Every \(d\) vectors in \(S\) are linearly independent. At any origin hyperplane, its at most \(d-1\) sample vectors can all be moved to the negative side by perturbing the normal; solve the finitely many strictly negative dot-product conditions on these independent vectors. This does not change the remaining signs. Hence the depth equals the minimum positive count over hyperplanes avoiding \(S\), also equals the closed-halfspace depth, and is attained off \(S\). Taking the hyperplane spanned by any \(d-1\) vectors and orienting its smaller open side proves \(a\le \lfloor(n-d+1)/2\rfloor=s+1\). Depth zero is equivalent to strict separation from the hull.

For \(a>0\), [Welzl’s Gale correspondence, recorded in Wagner’s thesis, Theorem 4.5, and (4.12)](https://ti.inf.ethz.ch/ew/research/phdtheses/wagner03.pdf#page=48) identifies \(h\) with the \(h\)-vector of a simplicial \(D\)-polytope with at most \(n\) vertices. The same thesis [Theorem 4.15](https://ti.inf.ethz.ch/ew/research/phdtheses/wagner03.pdf#page=59) gives \(h_j\le U_j\). Its [Lemma 4.33](https://ti.inf.ethz.ch/ew/research/phdtheses/wagner03.pdf#page=73) gives \(h_j=\binom{j+d}{d}\) for \(j<a\) on the first half, and the GLBT makes \(h_j\) nondecreasing there; hence \(h_j\ge L_j\). More precisely, if \(a\le s\), applying the upper bound at \(j=a\) gives a strict deficit from \(\binom{a+d}{d}\), and there is no earlier deficit. If no first-half deficit occurs then \(a=s+1\). This proves the equivalence of the depth test in (2) with the location of the first deficit in \(h\). Stanley’s necessity in the \(g\)-theorem gives the Hilbert function requirement; the number of degree-one variables needed is at most \(n-D-1=d\).

**Realization.** For \(D\ge2\), the [Billera–Lee sufficiency theorem](https://doi.org/10.1016/0097-3165(81)90058-3) realizes any \(g\)-vector of the stated kind by a simplicial \(D\)-polytope \(P\) with exactly \(D+1+g_1\le n\) vertices. Add \(n-(D+1+g_1)\) points in the interior, as extra labels, without changing its proper faces. Perturb all \(n\) positions to affine general position while retaining the simplicial face lattice and the interior positions. All old facets have strict separation from all their nonmembers and hence persist. No new facet can appear under arbitrarily small perturbations: by a subsequential limit of its supporting hyperplane it would have \(D\) original labels on a proper supporting face, and simpliciality forces that face to be the original facet with exactly those \(D\) labels. For \(D=1\) use the two endpoints of a segment and the required number of distinct interior labels. For \(D=0\) the only positive-depth case is a \(d\)-simplex surrounding zero.

For the resulting \(n\) labeled positions in \(\mathbb R^D\), form the \((D+1)\times n\) augmented coordinate matrix, including the row of ones. A basis of its kernel as rows gives a \(d\times n\) Gale matrix with columns \(v_i\). Any \(d\) columns are linearly independent: a nonzero row combination vanishing on those columns would give a kernel vector supported on at most the complementary \(D+1\) labels, whose augmented columns are independent. Rescale the individual rays positively and generically to make the positions \(v_i\) affinely generic as well. Indeed each affine determinant on \(d+1\) such positions is a nonzero polynomial in its radial factors, with any cofactor of the row of ones a nonzero \(d\)-column determinant times a different monomial.

The face correspondence holds also with the interior labels. A face-label set \(I\) is the zero set on the positions of an affine functional strictly positive on all remaining labels if and only if a strictly positive linear dependence among \(\{v_i:i\notin I\}\) holds. This is because the vector of functional values is precisely in the row space of the augmented matrix, which is the kernel of the Gale matrix. Under the established general position, any origin containment among the complementary columns is interior, and then one may find a dependence with strictly positive coefficients on *every* complementary column (average feasible representations each giving positive weight to one such column). Thus the hull counts are exactly the face counts of \(P\), in the \(h\)-transform above. Positive ray rescaling leaves containment and depth unchanged. It follows that \(S=\{v_i\}\) has the prescribed \(h\)-vector and that (2) gives exactly depth \(a\), not merely at least \(a\). This also treats the case \(a=1\): missing vertices are precisely the extra labels accommodated by the construction, not extra vertices of \(P\).

The first-half differences of \(L\) in (1) are the Hilbert function of the quotient by \((x_1,\ldots,x_d)^a\), truncated at degree \(s\). Those of \(U\) are the truncated Hilbert function of the quotient by \((x_1^a)\). Both have the required first deficit. This establishes simultaneous attainment of both old bounds and the full classification.

## 2. Continuous exact lower envelope

Let \(p_N(\mu)\) and \(a(\mu)\) be as in the upper companion, now with \(a\in[0,1/2]\) a mass rather than a count. Write \(N=d+k+1\). Then
\[
\boxed{\
\inf_{a(\mu)=a}p_N(\mu)
=(d+1)\binom{N}{d+1}\int_0^{1/2}
      \{y^k+(1-y)^k\}\min(y,a)^d\,dy .
\ }\tag{3}
\]
Both the lower envelope here and the upper envelope of the companion can be approached at each specified depth \(0<a\le 1/2\) by everywhere-positive smooth densities, using the same approximating sequence for all fixed sample sizes for each envelope; at \(a=0\) a smooth law supported in one halfspace attains both bounds. This does not assert attainment by a single absolutely continuous law at intermediate depths.

The lower bound follows directly from [Wagner’s thesis Theorem 4.26 (CGLBT), Lemma 4.33 and proof of Theorem 4.32](https://ti.inf.ethz.ch/ew/research/phdtheses/wagner03.pdf#page=73): the continuous \(h\)-function equals \((d+1)y^d/2\) up to \(a\) and is increasing in the non-strict sense up to \(1/2\), then reflected. Wagner already integrates this lower profile. At \(k=0\), the resulting value is \((d+1)a^d-2d a^{d+1}\); [Bukh–Matoušek–Nivasch, Theorem 1.5 and §3](https://arxiv.org/pdf/0804.4464#page=3) gave its sharp leading finite asymptotic at every \(a\), by a different symmetric-plus-cluster construction. The all-\(k\) sharpness below uses the finite simultaneous realization instead.

For \(0<a<1/2\), choose the depth \(a_n=\lfloor an\rfloor\) and a finite extremizer from §1, for all sufficiently large \(n\). Replace each ray position by a smooth nonnegative probability bump supported in a tiny ball about it, giving weight \(1/n\) to each bump. By the boundary-normal perturbation above, every direction has at least \(a_n\) strictly positive dots with the centers. The \(a_n\)-th largest dot is continuous on the compact direction sphere and therefore bounded below by some positive constant for this finite configuration. Bumps of sufficiently small radius leave at least \(a_n\) entire bumps positive in every direction. For a fixed minimizing direction avoiding \(S\), choose the radii also small enough to preserve all its signs. The smoothed law thus has depth exactly \(a_n/n\). We also take the radii small enough to preserve the origin-hull decision for every distinct-label subset of the finite configuration: successful ones contain zero in their interior by general position, unsuccessful ones miss it by positive distance. This is a finite list, with no uniform radius in \(n\) required.

Conditional on \(N\) distinct sampled labels their hull decision is the original one, and their set of labels is uniform. Repeats cause at most \(O(N^2/n)\) total probability error. Finally mix with a fixed even positive smooth density in proportion
\[
 \rho_n=(a-a_n/n)/(1/2-a_n/n),
\]
which makes the depth exactly \(a\) and changes \(p_N\) by at most \(N\rho_n=O_{a,N}(1/n)\). If \(\rho_n=0\), first replace \(a_n\) by \(a_n-1\) for those \(n\), keeping the same limits and giving everywhere positive approximants. At \(a=0\) a density in one halfspace yields zero, and at \(a=1/2\) the two bounds coincide and an even law attains them.

For \(L\) or \(U\), divide \(\sum_{j=0}^D\binom jk h_j\) by \(\binom n{d+k+1}\). The uniform fixed-degree binomial approximations at \(j/n=y\) turn this into a Riemann sum. In the lower case the limiting integrand on \([0,1]\) is \(y^k\min(y,1-y,a)^d\), with prefactor \((d+k+1)!/(d!k!)\). Reflection gives precisely (3). In the upper case the corresponding factor is \(y^k[b(y)^d-(b(y)-a)_+^d]\), \(b(y)=\min(y,1-y)\), giving an independent discrete-to-continuous proof of sharpness of the upper envelope. For the lower continuous \(h\)-profile, its \(L^1\) sharpness follows too: the \(k=0\) mass difference tends to zero and the difference is nonnegative pointwise by Wagner’s lower bound.
