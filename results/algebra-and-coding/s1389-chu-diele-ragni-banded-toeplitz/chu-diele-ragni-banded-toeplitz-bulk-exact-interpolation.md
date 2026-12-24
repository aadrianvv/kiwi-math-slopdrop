# Arbitrary distinct bulk targets in a fixed-band Toeplitz matrix at all large orders

**Theorem.** Fix \(m\ge1\) and pairwise distinct real numbers \(\lambda_0,\ldots,\lambda_m\). For every sufficiently large \(n\), there is a real symmetric \(n\times n\) Toeplitz matrix of half-bandwidth at most \(m\) which has these \(m+1\) numbers as eigenvalues. All target eigenvalues are simple. In fact there are chosen bulk sine indices and a locally unique coefficient vector in an explicit interpolation chart; solving the problem in that chart is a contraction iteration. The required order can be chosen uniformly over a compact family of target tuples with positive minimum separation. This does not claim existence at every \(n\ge m+1\) when \(m>2\), or for repeated targets in those wider bands.

This is the large-order, distinct-target form of the all-band question in [Chu–Diele–Ragni, *Inverse Problems* 21 (2005), 1879–1894, opening paragraph of §1](https://mtchu.math.ncsu.edu/Research/Papers/penta06.pdf#page=1), which explicitly does not prescribe positions in the spectrum. Full all-order and repeated-target statements for bandwidth two are proved in the [same-package pentadiagonal note](chu-diele-ragni-pentadiagonal-arbitrary-three-eigenvalues.md). Landau’s 1994 unrestricted Toeplitz existence theorem allows \(n\) diagonals and does not ensure a fixed band. The [perturbed sine-algebra Toeplitz decomposition of Eidelman–Haimovici, Eq. (1.1) and Thm. 2.1](https://epub.oeaw.ac.at/0xc1aa5572%200x003e286a.pdf#page=1) and [monotone-symbol eigenvalue asymptotics](https://doi.org/10.1016/j.jmaa.2014.11.006) provide forward spectral information; the argument below gives exact inverse interpolation, with small parameter-dependent boundary perturbations controlled uniformly. Focused searches on fixed-width partial inverse eigenvalue problems did not locate this realization.

## 1. Sine interpolation and the boundary perturbation

By a common positive affine change, assume the targets are in a fixed compact subinterval of \((-2,2)\). Let \(J_n\) be the path-adjacency matrix, let \(h=1/(n+1)\), and let
\[
 t_j=2\cos(\pi jh),\qquad \phi_j(i)=\sqrt{2h}\sin(\pi ijh),
 \quad 1\le i,j\le n .
\]
These are its eigenvalues and an orthonormal eigenbasis. Pick \(j_r=j_r(n)\) so \(t_{j_r}=\lambda_r+O(h)\), using nearest angle. For large \(n\) these indices are distinct, their scaled indices are bounded away from 0 and 1, and their nodes are separated by a fixed positive distance.

For \(y=(y_0,\ldots,y_m)\) in the closed cube \(\|y-\lambda\|_\infty\le h^{3/2}\), let \(p_y\) be the real polynomial of degree at most \(m\) interpolating \(p_y(t_{j_r})=y_r\). In the monomial coefficient norm,
\[
                              p_y(x)=x+O(h).
\]
In fact the interpolated increments \(y_r-t_{j_r}\) are \(O(h)\), and the coefficients of the Lagrange basis are uniformly bounded by node separation. The same coefficient bound holds for every derivative of \(p_y\) with respect to a \(y_r\) (the corresponding Lagrange basis element). In particular \(\tfrac12\le p_y'(x)\le2\) on \([-2,2]\) for large \(n\).

Let \(T(y)\) be the Toeplitz matrix of the Laurent polynomial \(p_y(z+z^{-1})\), i.e. coefficient of \(z^{i-j}\) in entry \((i,j)\). Compare it with
\[
                         D(y)=p_y(J_n),\qquad T(y)=D(y)+E(y).
\]
For a monomial of degree \(\ell\), the two matrices count length-\(\ell\) nearest-neighbor walks in the line versus the finite path. Walks that leave the path start and end within \(\ell\) sites of an endpoint. So \(E(y)=P E(y)P\) for the coordinate projection \(P\) onto the first and last \(m\) sites. The corrections for degree zero and one are zero, and each higher monomial correction has norm at most \(2^{\ell+1}\) (use the line and path adjacency norms). Hence
\[
                 \|E(y)\|=O(h),\qquad
                 \|\partial_{y_s}E(y)\|=O(1).
\]
Each boundary mass satisfies \(\|P\phi_j\|\le C_m\sqrt h\).

## 2. Exactly one real eigenvalue in every moving target circle

For \(j\ne j_r\), the cosine difference formula and the bulk bound on \(j_r h\) give \(|t_j-t_{j_r}|\ge c h|j-j_r|\). The monotonicity bound on \(p_y\) gives the same inequality for \(\xi_j=p_y(t_j)\) and \(\xi_{j_r}=y_r\). On the circle \(|z-y_r|=h^{3/2}\), the compressed resolvent satisfies
\[
 \big\|P(D(y)-z)^{-1}P\big\|
 \le \sum_{j=1}^n\frac{\|P\phi_j\|^2}{|\xi_j-z|}
 \le C\bigl(h^{-1/2}+\log(1/h)\bigr).
\]
The bound is uniform over the closed interpolation cube, every \(r\), and the entire circle. Its product with \(\|E(y)\|\) tends to zero; hence \(D(y)+sE(y)-z\) is invertible there for every \(s\in[0,1]\). For instance any hypothetical kernel vector would give a kernel vector of \(I+sP(D(y)-z)^{-1}P E(y)\) on the boundary subspace; that operator is invertible by Neumann series. The eigenvalues of these real symmetric matrices vary continuously in \(s\). The unperturbed circle contains exactly the one simple value \(y_r\); the number counted with multiplicity cannot change along the homotopy. Denote the one final eigenvalue by \(\mu_r(y)\). It is simple, and is continuous and locally analytic as a function of \(y\): the moving discs stay separated, and locally a simple eigenvalue gives the unique branch in its disc.

One can already finish by Brouwer: \(\Phi(y)=\lambda+y-\mu(y)\) is a continuous map from the cube to itself because \(|\mu_r(y)-y_r|<h^{3/2}\). A fixed point satisfies \(\mu_r(y)=\lambda_r\) for every \(r\).

## 3. Uniform derivative and the contraction refinement

For a normalized real eigenvector \(w=\gamma\phi_{j_r}+w_\perp\) of \(T(y)\) at \(\mu_r(y)\), let \(R_\perp\) be the inverse of \(D(y)-\mu_r(y)\) restricted to \(\phi_{j_r}^\perp\) and extended by zero on the missing direction. Its norm is \(O(h^{-1})\), and its compression \(P R_\perp P\) has norm \(O(\log(1/h))\) by the same sum as in §2, omitting the target term. The eigenvalue equation projected onto the complement gives \(w_\perp=-R_\perp E(y)w\). Projecting further onto the endpoint coordinates yields
\[
 \|Pw\|\le C\sqrt h+\|P R_\perp P\|\,\|E(y)\|\,\|Pw\|.
\]
Thus \(\|Pw\|=O(\sqrt h)\), \(\|w_\perp\|=O(\sqrt h)\), and \(|\gamma|\ge1/2\) for large \(n\). Projecting the eigenvalue equation onto \(\phi_{j_r}\) now improves \(|\mu_r(y)-y_r|\) to \(O(h^2)\); the product of the two boundary norms and \(\|E(y)\|\) bounds the numerator, and the denominator is \(|\gamma|\).

For each interpolation coordinate \(y_s\), the derivative of \(D(y)\) is \(\ell_s(J_n)\), where \(\ell_s\) is the corresponding Lagrange element. It has uniformly bounded norm, shares the sine eigenbasis, and acts on \(\phi_{j_r}\) by the scalar \(\delta_{rs}\). The mixed term between \(\phi_{j_r}\) and \(w_\perp\) vanishes. The expectation of this derivative in \(w\) differs from \(\delta_{rs}\) by \(O(\|w_\perp\|^2)=O(h)\). The expectation of \(\partial_{y_s}E(y)\) is \(O(\|Pw\|^2)=O(h)\). Hence the elementary simple-eigenvalue derivative formula gives
\[
                                  D\mu(y)=I+O(h)
\]
uniformly on the cube, including its boundary by local continuation. For fixed \(m\), \(\Phi\) is therefore a contraction in the maximum norm for sufficiently large \(n\). Starting at \(y=\lambda\) and repeatedly computing the \(m+1\) isolated real eigenvalues produces the unique fixed point in this cube. The iteration is an exact existence/uniqueness statement within this chosen chart, not a claim of global uniqueness for banded Toeplitz realizations. All estimates used only \(m\), a bulk distance and node separation, giving the asserted uniformity.