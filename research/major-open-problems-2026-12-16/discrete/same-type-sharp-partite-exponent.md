# The sharp polynomial exponent in the partite same-type lemma

Research manuscript, 17 December 2026. Independent proof audit passed; final priority checking remains separate.

The **partite same-type constant** \(c(m,d)\) is the infimum, over \(m\) nonempty finite point sets \(X_0,\ldots,X_{m-1}\) in \(\mathbf R^d\) with disjoint union in general position, of the largest \(c\) for which there are \(Y_i\subseteq X_i\), \(|Y_i|\ge c|X_i|\), such that all choices of a point in each \(Y_i\) have the same order type. Thus the sign of the affine determinant on points in each fixed ordered \(d+1\) tuple of distinct colors is independent of the choices.

**Theorem.** For every fixed \(d\ge2\),
\[
             c(m,d)=\Theta_d(m^{-d^2}).
\]
The lower bound is due to [Bukh and Vasileuski, Theorem 1](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v31i2p60) ([full text](https://par.nsf.gov/servlets/purl/10575968#page=2)), who established
\(d^{-50d^3}m^{-d^2}\le c(m,d)\le d^dm^{-d}\) for \(m\ge d\). We prove the matching upper exponent, including when all color classes are required to have the same cardinality. The qualitative partite lemma is due to [Bárány and Valtr, Theorem 2](https://link.springer.com/article/10.1007/PL00009350) (1998). This does **not** close the separate nonpartite variant requiring all classes to be drawn from the same point set.

## 1. Generate a fine grid of hyperplanes from few anchor colors

Let \(b=\lfloor(m-1)/d^2\rfloor\), initially assuming \(b\ge2\). Put \(T=b^d\), \(\Delta=4/(T-1)\), and let \(Q=[-1,1]^d\). There is one focal color. For each coordinate \(i\in\{1,\ldots,d\}\) allocate \(d\) groups of \(b\) distinct anchor colors, with one point per anchor color, so there are \(d^2b\) anchor colors. Any remaining colors can be arbitrary additional singletons.

In the transverse coordinate space \(e_i^\perp\simeq\mathbf R^{d-1}\), take the simplex vertices \(v_1=e_1,\ldots,v_{d-1}=e_{d-1}\), and \(v_d=-\sum_{g<d}e_g\) (using transverse coordinates). Their centroid is zero. In group \(g\) for axis \(i\), the point of anchor color \(k\in\{0,\ldots,b-1\}\) has transverse coordinates \(R v_g\) and \(i\)-coordinate
\[
             u_{g,k}=-2+d\Delta\,k b^{g-1}.                          \tag{1}
\]
Take \(R=100d^2T\). These heights satisfy \(|u_{g,k}|\le4d\).

Choose one anchor from each of the \(d\) groups of axis \(i\), using digits \(k_1,\ldots,k_d\). Their transverse projections are affinely independent, so they span a hyperplane that is the graph of an affine function \(h(x_\perp)\) in the \(i\) direction. Its height over \(x_\perp=0\) is the average of (1), namely
\[
            \lambda_r=-2+\Delta r,\qquad
            r=\sum_{g=1}^d k_gb^{g-1}.
\]
All \(0\le r<T\) occur, exactly once. For any \(x_\perp\in[-1,1]^{d-1}\), its barycentric coefficients in the simplex \(Rv_g\) differ from \(1/d\) by at most \(2/R\): the defining equations are \(\lambda_g-\lambda_d=x_{\perp,g}/R\) for \(g<d\) and \(\sum_g\lambda_g=1\). (The barycentric coefficients here are unrelated to the level notation \(\lambda_r\).) Thus
\[
                  |h(x_\perp)-\lambda_r|
                  \le 8d^2/R < \Delta/4.                             \tag{2}
\]
So \(d b\) anchor points generate \(b^d\) nearly parallel cuts separated on the central cube, and the construction applies to each of the \(d\) coordinate directions.

## 2. Every focal pair gives different signs

Let \(V\) be the set of midpoints of adjacent levels \(\lambda_r,\lambda_{r+1}\) that lie in \([-1,1]\). The spacing is \(\Delta\), and \(|V|\ge \lfloor(T-1)/2\rfloor\ge T/4\) for \(T\ge4\). Take the focal prototype set \(X_0=V^d\). Any distinct two focal points differ in some coordinate \(i\), and a level \(\lambda_r\) lies between their \(i\)-coordinates, at distance at least \(\Delta/2\) from both. The corresponding selected \(d\) anchors for this axis span a hyperplane whose height changes by less than \(\Delta/4\) from \(\lambda_r\) throughout \(Q\), by (2). The focal points are therefore on strictly opposite sides. In particular, the two ordered affine determinants using those same \(d\) anchors and the two different focal points have strictly opposite signs.

All of these strict sign requirements persist if every prototype point is independently perturbed sufficiently little: there are finitely many requirements and each affine determinant is continuous in all its inputs. Consequently we may achieve pairwise distinct points and union in general position, by choosing outside the vanishing sets of the finitely many determinant polynomials for the labeled points. Even if unrelated prototypes coincide, these generic perturbations are available. For any nonempty same-type selection, all anchor colors are represented, so it cannot contain both points of any focal pair. Its focal part has size at most one. Hence
\[
   c(m,d)\le |V|^{-d}\le 4^d b^{-d^2}=O_d(m^{-d^2}).
\]
The finitely many smaller \(m\) are covered by increasing the constant.

For the equal-cardinality formulation, keep the focal points as single points and replace each singleton color by \(|V|^d\) labeled points in a sufficiently small neighborhood of its prototype. The same strict sign requirements hold uniformly for arbitrary choices in these neighborhoods, again by continuity and finiteness of the prototype requirements; choose all labeled points generically together. Thus whichever point is used from each anchor color, the same opposite signs distinguish the focal pair. The focal bound is unchanged. This is also the content of Bukh–Vasileuski's Lemma 5 on order-preserving blow-up. The size of the blow-up does not enter the separation margins.

## 3. Priority and exact contribution

The Electronic Journal of Combinatorics paper (2024), the public arXiv version [2309.10731v1](https://arxiv.org/abs/2309.10731) (no v2 was listed when checked), and the NSF-hosted full text give the upper exponent \(d\), with an all-classes-related construction also useful for the **nonpartite** question. Our anchor colors need not resemble the focal class, so the sharpness here is strictly for the **partite** parameter. Older Fox–Pach–Suk quantitative work supplied an exponential lower bound before the polynomial one. Searches on the exact lemma, authors and exponents, citations, singleton anchors and the matching upper bound did not locate this upper construction; this is a targeted check, not an absolute proof of priority.

The mathematical gain is the exponent \(d\) to \(d^2\) on the upper side and therefore the exact order already for \(d=2\), from \(m^{-4}\lesssim c(m,2)\lesssim m^{-2}\) to \(c(m,2)\asymp m^{-4}\). The proof does not claim optimal constants in \(d\), the nonpartite exponent, or conclusions for positive-fraction Erdős–Szekeres with all masses on the same distribution.
