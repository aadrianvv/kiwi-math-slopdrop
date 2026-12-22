# Opposite normal pairing and an Euler obstruction for exponential Riesz bases

Let $\Omega\subset\mathbb R^d$, $d\ge2$, be a nonempty bounded open set with $C^2$ boundary $M$. We use the usual one-sided definition of a smooth boundary, so $\overline\Omega$ is a compact manifold with boundary; multiple connected components and holes are allowed. Write $\nu:M\to\mathbb S^{d-1}$ for the **outward** normal. We consider Riesz bases of ordinary exponentials $\exp(2\pi i\lambda\cdot x)$ in $L^2(\Omega)$ with **arbitrary real frequencies**. No periodicity, almost periodicity or model-set form is assumed.

**Theorem 1.** Suppose $\Lambda$ gives such a basis. For any ergodic translation-invariant probability on its translation hull, let $\Gamma$ be the group of measurable eigenfrequencies of the induced translation action. For almost every $u\in\mathbb S^{d-1}$ the finite sets $\nu^{-1}(u)$ and $\nu^{-1}(-u)$ have equally many points in each coset of $\Gamma$. Moreover, among these two fibres any two points $x,y$ in the same coset satisfy
\[
 D\nu_y=\begin{cases}
 D\nu_x&\nu(y)=\nu(x),\\
 -D\nu_x&\nu(y)=-\nu(x),
 \end{cases}                                                     \tag{1}
\]
identifying their tangent spaces by translation with $u^\perp$.

**Corollary 2.** In every **even** ambient dimension the existence of a basis forces
\[
                             \chi(\Omega)=0 .
\]
In particular a connected bounded planar domain with $C^2$ boundary must have precisely one hole.

**Corollary 3.** In **every** ambient dimension $d\ge2$, no such $\Omega$ with real-analytic boundary admits an exponential Riesz basis.

**Corollary 4.** No such bounded domain can be mean-convex in any ambient dimension $d\ge2$, where this means $\operatorname{tr}D\nu\ge0$ for the outward normal.

A separate [smooth example](riesz-smooth-annulus.md) shows that the planar topological requirement is attainable with $C^\infty$ boundary, even without straight arcs. Neither the vanishing of the Euler characteristic nor the normal pairing is asserted sufficient in general.

The input from [Ortega-Cerdà, arXiv:2609.18426v2](https://arxiv.org/pdf/2609.18426v2) is crucial. His Remark 6.4 already excludes domains having an appropriate boundary measure null on every nonzero translated overlap, e.g. an ordinary circular annulus with different radii. For connected real-analytic domains, the same remark can use the unique outer component as the boundary measure. More generally the maximal-component argument below puts the analytic case in the same-signed jump regime. The principal new step below concerns **actual boundary exchanges** and the equality of the two finite jumps, even when every boundary point is covered by some nontrivial translated patch. A related stationary method on flat faces uses different trace arguments.

## 1. Stationary input and the finite jump

Use the compact metrizable hull $X$ of translates of $\Lambda$ in the vague topology of counting measures and choose an ergodic invariant probability $\mu$ (the invariant probabilities form a nonempty compact convex set). On $\mathcal H=L^2(X,\mu)$ take the spectral resolution
\[
                 U_y f(\omega)=f(\omega+y),\qquad
                 U_y=\int e^{2\pi i y\cdot\theta}\,dE(\theta).
\]
The stationary comparison of [Ortega-Cerdà, §§2–5, in particular (3.3), (4.5), (5.6), (5.13)](https://arxiv.org/pdf/2609.18426v2#page=9) gives norm-continuous orthogonal projections $M_b$ and a constant $\gamma<1$ such that
\[
               \|E(\Omega-b)-M_b\|\le\gamma
                       \quad\text{for Lebesgue-a.e. }b.             \tag{2}
\]
Here $|\partial\Omega|=0$ as required. Formula (3.3) holds on **every** hull configuration. The probability in §3.3 of that paper is produced by averaging; after that construction §§4–5 use its invariance, not a particular averaging sequence. Thus one can take the specified ergodic probability. The scalar spectral cutoff of §4 agrees by the spectral theorem with $E(\Omega-b)$ at the good parameters. Equivalently one can reflect all spectral parameters if the opposite Fourier convention is used.

Let $\rho$ be a finite control measure with the same null sets as $E$: take a weighted sum of vector spectral measures for a countable dense set with positive summable weights after normalization. An atom $\theta$ is exactly an eigenfrequency. Each nonzero eigenprojection has rank one, since eigenfunctions have constant modulus by ergodicity, and dividing two normalized eigenfunctions of like frequency gives an invariant function. Products and conjugates show that the atoms form the countable group $\Gamma$, including zero. Write $\rho_c$ for the atomless part of $\rho$.

Fix $x\in M$ and $u$ such that $M-x$ carries no $\rho_c$-mass and meets $\Gamma$ in a finite set, all of whose points $\theta$ satisfy $\nu(x+\theta)=\pm u$. Take good parameters
\[
                        b^\pm_t=x\pm t u+o(t),\qquad t\downarrow0
\]
along two sequences, possible by the conull set in (2). At frequencies off $M-x$ the two translated indicators both tend to $\mathbf1_{\Omega-x}$. At a boundary atom the sign of the normal decides the limit: $b^+_t+\theta$ enters exactly for normal $-u$ and $b^-_t+\theta$ exactly for normal $u$. Thus by dominated convergence in each vector spectral measure the two cutoff projections converge strongly to
\[
 P^\pm=P_0+\sum_{\substack{\theta\in\Gamma,\ x+\theta\in M\\
                                      \nu(x+\theta)=\mp u}} E(\{\theta\}),
 \qquad P_0=E(\Omega-x).
\]
Both satisfy $\|P^\pm-M_x\|\le\gamma$ by norm continuity of $M_b$ and the strong limit.

For orthogonal projections $P,M$ with $\|P-M\|<1$, the restriction of $M$ maps $\operatorname{Ran}P$ isomorphically onto $\operatorname{Ran}M$. Indeed it is bounded below, and the reverse restriction is likewise bounded below and is its adjoint. Apply this to each $P^\pm$ with $M=M_x$ and quotient both isomorphisms by the common image $M_x(\operatorname{Ran}P_0)$. The two complementary finite dimensions agree. As all the atomic ranks are one, the two numbers of atoms are equal. This is the required jump argument; no infinite traces are subtracted.

## 2. Simultaneous regular fibres

The directions $u$ for which both $u,-u$ are regular values of $\nu$ form an open conull set by compactness and Sard's theorem in equal dimensions ($C^1$ suffices). At such directions both fibres are finite by compactness and local invertibility. Use countably many open charts of regular directions on each of which **all** preimages are enumerated by finitely many $C^1$ functions
\[
                    x_i(u)\in M,\qquad \nu(x_i(u))=s_i u,\quad s_i\in\{1,-1\}.
\]
The inverse-function theorem gives the local branches, and compactness excludes further ones after shrinking.

Fix one chart and branch $i$. For any fixed $\theta$, the set of $u$ with $x_i(u)+\theta\in M$ but $\nu(x_i(u)+\theta)$ not parallel to $u$ has sphere measure zero: this is the preimage under a local diffeomorphism of a transverse intersection of hypersurfaces, locally of dimension $d-2$. Fubini with $\rho$ shows that for almost every $u$ the set of all such transverse hits has $\rho$-measure zero, in particular contains no atoms. For that $u$ the remaining possible hits are among the finite differences $x_j(u)-x_i(u)$ and so carry no atomless mass. Taking the finite intersection over $i$ and the countable chart cover, the hypotheses of §1 hold at every preimage for almost every $u$. The atoms there correspond exactly to points in the coset $x_i(u)+\Gamma$. This proves the equal counts.

On each chart, for every $i,j$ and $\theta\in\Gamma$, at almost every point of
\[
                          x_j(u)-x_i(u)=\theta
\]
the two derivatives agree. Indeed where a scalar component of the difference has nonzero derivative, its level set is locally a hypersurface of measure zero. This discards only a null set in total since $\Gamma$ is countable. Differentiating the two inverse-branch identities separately at the remaining points gives
\[
                       D\nu_{x_i}D x_i=s_i I,\qquad
                       D\nu_{x_j}D x_j=s_j I
\]
on the common tangent space $u^\perp$. This proves (1), completing Theorem 1.

## 3. The Euler obstruction

Orient $M=\partial\overline\Omega$ by the outward-normal-first convention and use the same convention on the sphere. At $x$ the domain and target tangent orientations therefore agree under translation. The local degree at a regular preimage is $\operatorname{sgn}\det D\nu_x$, with the derivative viewed as an endomorphism of $\nu(x)^\perp$.

Take $u$ as in Theorem 1. Summing local degrees over the paired fibres, (1) gives
\[
            \deg(\nu)\ \text{computed at }-u
            =(-1)^{d-1}\deg(\nu)\ \text{computed at }u.
\]
Since the sphere is connected, these degrees are equal. Thus in even ambient dimension the degree vanishes. The degree of the outward Gauss map is $\chi(\overline\Omega)=\chi(\Omega)$; see e.g. [Nicolaescu, §2.5, Theorem 2.5.1](https://academicweb.nd.edu/~lnicolae/Micro.pdf#page=55). Directly, extend the normal field to a $C^1$ field on the closure nonvanishing near the boundary, perturbed in the interior to have only simple zeros. Normalizing the field on the complement of balls about the zeros equates the boundary degree to their total index; the outward Poincaré–Hopf theorem identifies that sum with the Euler characteristic. This argument works for $C^2$ boundaries, and a collar gives the equality for the open set. This proves Corollary 2.

For Corollary 4 choose a regular direction $u$ satisfying Theorem 1 and maximize $x\mapsto u\cdot x$ on $\overline\Omega$. At a maximum $x$ the outward normal is $u$. In a local graph over $u^\perp$ the height has a maximum there, so $D\nu_x$ is positive semidefinite. Regularity makes it positive definite. Its coset therefore contains a point $y$ with normal $-u$ and $D\nu_y=-D\nu_x$. Hence $\operatorname{tr}D\nu_y<0$, contradicting the stated mean-convexity condition.

## 4. The real-analytic obstruction

Assume $M$ is real analytic. Its finitely many connected components are compact embedded hypersurfaces. By Jordan–Brouwer separation each bounds a bounded inside, and $\Omega$ lies **locally** either on that side throughout the component or on the opposite side throughout. Choose a component $A$ whose bounded inside has largest volume. It cannot have another component around it, and the unbounded exterior of all outermost components is outside $\Omega$ since $\Omega$ is bounded. Hence the outward normal of $\Omega$ along $A$ is that of its bounded inside. Any component with the opposite side convention must be strictly enclosed by another component, so bounds a smaller volume than the maximum. Here we use only the elementary nesting of disjoint compact connected boundary components: their bounded insides are disjoint or strictly nested, and the common exterior of finitely many disjoint outermost insides is connected (detour around each along its connected outer collar).

Every direction has a preimage on $A$ by maximizing a linear functional on its bounded closure. Choose a nonempty connected open regular chart of §2 and a branch $x_i$ on $A$. All branches are now real analytic. For almost every $u$ in this chart, Theorem 1 gives an opposite-normal branch $x_j$ with $x_j(u)-x_i(u)\in\Gamma$. Finitely many $j$ and countably many differences imply that some fixed $j,\theta$ gives equality on a set of positive measure. A real analytic function vanishing on a positive-measure set vanishes identically on the connected chart, so the two boundary pieces coincide by translation on an open patch.

Real analytic continuation makes the whole component containing $x_j$ equal to $A+\theta$: on the first translated component the points of local coincidence form a nonempty open and closed set, since at limit points both surfaces are analytic graphs over their common tangent plane and agree on a nearby open set. Connectedness and compactness give equality of the two components. Their bounded insides are translates of each other and have the same maximal volume. Thus both use the outward normal of their bounded insides, contradicting the opposite normals. This proves Corollary 3.
