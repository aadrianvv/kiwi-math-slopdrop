# Arbitrarily many asymmetric constant-width bodies with identical random chord laws

**Scope and prior.** Blaschke's unrestricted isotropic chord reconstruction question was already answered negatively by [Mallows–Clark (1970)](https://doi.org/10.2307/3212164), with polygonal examples. [García-Pelayo (2016), §5 pp.1294–1295](https://www.m-hikari.com/ams/ams-2016/ams-25-28-2016/p/garciaAMS25-28-2016.pdf#page=10) explicitly identifies the homometric local-cap mechanism, including capping a circle or sphere rather than a polytope. [Masai–McShane (2023/2026), §1 and Appendix 8](https://arxiv.org/abs/2308.12109) review that mechanism and the related finite autocorrelation constructions. The additional result here imposes constant width, smooth positive curvature and a trivial isometry group simultaneously, gives arbitrarily large common-data families in every dimension, and preserves the data in the indicated dual and parallel families. The construction still uses a ball as its common background, so it does not purport to settle García-Pelayo's differently worded §6 question about constructions not based on a symmetric body, or any real-analytic or generic uniqueness question. The [three-point companion](garcia-pelayo-random-triangles-do-not-reconstruct-constant-width.md) addresses García-Pelayo’s separate triangle-area question.

**Theorem.** For every $d\ge2$, $R>0$, and $k\ge1$, there exist $2^k$ pairwise non-affinely-equivalent $C^\infty$ convex bodies in $\mathbb R^d$, of positive curvature and width $2R$, in any prescribed smooth support-function neighborhood of $RB^d$, each with no nonidentity isometry. They have identical isotropic random chord laws and identical distributions of the distance between two independent uniform interior points. Both equalities persist for the centered polars and, at every common offset $s\ge0$, for the outer parallel bodies; indeed they persist for each family $aK+b(-K)$, $a,b\ge0$, $a+b>0$, and its centered polars. More strongly, the interpoint distance law with points from any two of the indicated constructions on the *same* body, one rotated by a prescribed angle in the construction plane, is identical for all family members.

## 1. Balanced angular configurations

Use the oriented coordinate two-plane $P=\operatorname{span}(e_1,e_2)$, and denote rotation on $P$ by $R_\theta$, acting as the identity on $P^\perp$. For each of $k$ independent choices of a digit set $D_j=\{0,1,3\}$ or $\{0,2,3\}$, take
\[
 A_\varepsilon=\left\{\sum_{j=0}^{k-1}10^j a_j:a_j\in D_j\right\},
 \qquad
 L=3\sum_{j=0}^{k-1}10^j .
\]
These $2^k$ sets are distinct by decimal uniqueness and have common endpoints $0,L$ and cardinality $3^k$. Their ordered difference multisets are all identical: each set's difference measure is the convolution of the $k$ scaled digit-set difference measures, and $\{0,2,3\}=3-\{0,1,3\}$ has the same difference measure, which is symmetric. No digit multiplicities intervene because the sum representation is injective.

Let $E\subset\mathbb R/(2\pi\mathbb Z)$ be the union of a regular triangle with vertex 0 and a regular pentagon rotated by $\omega$, where $\omega/\pi$ is irrational. It has no antipodal pair and no dihedral symmetry. In fact the triangle is its unique equilateral triple: a mixed triple would make a cross-angle difference rational in units of $\pi$, and the pentagon itself has none. A rotation preserving both regular polygons is trivial since 3 and 5 are coprime. A reflection $\theta\mapsto c-\theta$ preserving both would require $c\in(2\pi/3)\mathbb Z$ and $c-2\omega\in(2\pi/5)\mathbb Z$ modulo $2\pi$, impossible. Also $\sum_{\theta\in E}e^{i\theta}=0$.

For a fixed sufficiently small $\lambda>0$ form
\[
 S_\varepsilon=E+\lambda A_\varepsilon\pmod{2\pi}.
\]
Take $\delta=\lambda L$ smaller than one fifth of the minimum separation in $E\cup(E+\pi)$. The angular clusters are disjoint, and the same is true from all their antipodal copies. All ordered angular difference measures agree, by convolution with that of $E$. Each set is balanced, $\sum_{\theta\in S_\varepsilon}e^{i\theta}=0$, by the product formula. Their clusters are intrinsically recognizable by cutting at all cyclic gaps longer than $\delta$: within a cluster no gap exceeds $\delta$, and between clusters every gap exceeds it. The beginnings are precisely $E$ and the ends are $E+\delta$. Thus any circle rotation taking one $S_\varepsilon$ to another preserves $E$ and is the identity; any circle reflection would send beginnings to ends and, followed by subtraction of $\delta$, be a reflection of $E$, impossible. Therefore these angle data have no nontrivial isometry and are pairwise noncongruent.

## 2. Odd local support templates, with all symmetries removed

Choose disjoint small normal caps about all directions $R_\theta e_1$ and their antipodes for each of the finitely many configurations (disjointness is required within a configuration). Choose a smooth nonnegative function $g_+$ supported strictly inside the cap about $e_1$, with unique global maximum 1 at $e_1$. For $d=2$ take just a radially decreasing smooth cap bump. For $d>2$ one may additionally arrange
\[
 \int_{S^{d-1}} g_+(u)u\,d\sigma(u)\in\mathbb R e_1
 \quad\text{and no nonidentity orthogonal map fixing $P$ pointwise preserves $g_+$.}
 \tag{1}
\]
Here is an explicit choice. Start with a small radially decreasing bump of maximum 1 at $e_1$. Inside the cap but outside that bump, for each unit coordinate vector $e_j$ in $P^\perp$, place two much smaller disjoint radially decreasing bumps with identical unweighted profile at $\cos\alpha_j\,e_1+\sin\alpha_j\,e_j$ and $\cos\beta_j\,e_1-\sin\beta_j\,e_j$. Choose all the positive angles $\alpha_j,\beta_j$ distinct, and the bump openings small compared with the distances of their centers from each other and the two cap boundaries. Their first moments are a common positive constant times their center vectors, by rotation invariance. Weight the negative-side bump by $\sin\alpha_j/\sin\beta_j$ times the positive-side weight, both small so their heights are strictly below 1. This gives the moment assertion. A map fixing $P$ and preserving $g_+$ fixes each satellite maximum because its angle to $e_1$ is different from all others, hence fixes every $e_j$.

Define the odd template $g(u)=g_+(u)-g_+(-u)$. For a small positive parameter $\epsilon$ let
\[
 h_\varepsilon(u)=R+\epsilon\sum_{\theta\in S_\varepsilon}g(R_{-\theta}u),
\]
with $\varepsilon$ denoting the finite digit choices, distinct from $\epsilon$. For all sufficiently small $\epsilon$ the support curvature matrix $\nabla_S^2h_\varepsilon+h_\varepsilon I$ is positive definite, so this is the support function of a $C^\infty$ positively curved body $K_\varepsilon$, containing 0 in its interior. The support functions tend to $R$ in $C^\infty$ as $\epsilon\downarrow0$. Oddness gives $h(u)+h(-u)=2R$. Balance and (1) imply Steiner point zero, from the first moment formula for the Steiner point of a support function. The support maximum $R+\epsilon$ is attained precisely at the directions $R_\theta e_1$ for $\theta\in S_\varepsilon$. Thus any isometry between two such bodies has no translation and preserves $P$, their span of maximum directions. By §1 it fixes $P$ pointwise and the two digit choices agree. It must then preserve the local template at each positive cap, and (1) forces identity on $P^\perp$ too. This proves both noncongruence and trivial isometries. Finally an affine map carrying one width-$2R$ body to another must have orthogonal linear part: the width at $u$ after a linear map $T$ is $2R|T^{\mathsf T}u|$. Hence the stronger non-affine-equivalence.

## 3. Exact signed indicator decomposition and data

Write $K_*$ for the single-template body with support $R+\epsilon g$. We claim
\[
 1_{K_\varepsilon}=1_{RB^d}
       +\sum_{\theta\in S_\varepsilon}
             (1_{K_*}-1_{RB^d})\circ R_{-\theta}.
 \tag{2}
\]
The important point is that the odd support gluing is local even in the body indicator. The smooth positive support parametrization is $x(u)=h(u)u+\nabla_Sh(u)$, and the Gauss-normal to radial-direction map $u\mapsto x(u)/|x(u)|$ is a diffeomorphism. It is the identity outside the chosen normal caps and on a collar inside every one of them where the support is unchanged. Therefore it maps each cap onto itself: the complement is fixed, each cap has connected image lying in a single component of the complement of the fixed external set, and its own fixed collar identifies that component; bijectivity gives equality. In a cap the formula for $x(u)$ is exactly the corresponding rotation of the single-template formula, so the radial graphs there agree. Off the caps they equal the ball, proving (2) along every ray (or a.e., which is enough). For centered polars the radial function is $1/h$, so the same signed patch decomposition holds directly with baseline $R^{-1}B^d$ and the polar single template. For an outer parallel body substitute $R+s$ for $R$; for $aK+b(-K)$ substitute $(a+b)R$ and $(a-b)\epsilon$ for $R$ and $\epsilon$, respectively. Positivity of the curvature matrix is preserved by these nonnegative Minkowski sums, in the single-template bodies as well. This also proves the polar statement for those families.

For any compactly supported bounded radial test $\phi(|x-y|)$, expand
\[
 \iint \phi(|x-y|)\,1_{K_\varepsilon}(x)1_{K_\varepsilon}(y)\,dx\,dy
\]
using (2). The ball term is fixed, the ball–patch terms depend only on how many patches there are by rotational invariance, and the two-patch term for angles $\theta,\theta'$ depends only on the ordered angular difference $\theta'-\theta$. Their ordered difference multisets therefore give equality exactly. This also works for two different constructions covered by (2), and after rotating the second by an angle $\beta$ the relevant difference is just $\theta'-\theta+\beta$. The volumes agree directly by integrating (2), so these identities give equality of the normalized distance laws. They give equality as well of the radialized covariogram $s\mapsto\int_{S^{d-1}} |K\cap(K+su)|\,d\sigma(u)$, first a.e. from radial tests and then everywhere by continuity. In each direction write $\ell(z,u)$ for the chord length on the line through $z\in u^\perp$. Fubini gives
\[
 |K\cap(K+su)|=\int_{u^\perp}(\ell(z,u)-s)_+\,dz.
\]
Taking the negative right derivative of the angular average recovers the invariant measure of lines with chord longer than $s$; at $s=0$ it also gives the total hitting-line measure. Dividing by that common mass proves equality of the isotropic conditional chord laws. In particular all intrinsic volumes agree, also evident from the common parallel volumes and Steiner's formula.
