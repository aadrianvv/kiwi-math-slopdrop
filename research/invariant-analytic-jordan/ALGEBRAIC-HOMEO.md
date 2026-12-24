# An algebraic analytic Jordan curve mapped homeomorphically onto itself must be a circle

Research draft.

**Theorem.** Let $C$ be a nonsingular real-analytic Jordan curve in the sphere, contained in a real algebraic curve. Let $f$ be rational of degree $d\ge2$. If $f$ maps $C$ homeomorphically onto itself, then $C$ is a generalized circle.

**Corollary.** Even without the algebraicity assumption, the conclusion holds if there is a periodic point on $C$.

For the corollary use the [outgoing-side theorem](OUTGOING.md), including the Lattès exclusion by length. Thus for [Eremenko's homeomorphism question of December 2012](https://mathoverflow.net/questions/116040/invariant-curves-of-rational-functions), both the algebraic and periodic cases give no further examples. This is **not** the unrestricted question; it does not exclude a nonalgebraic curve with irrational rotation dynamics in the Julia set.

[Müller, arXiv:1502.07336, Theorems 1.4–1.5](https://arxiv.org/pdf/1502.07336#page=2) gives an obstruction for a two-factor construction and a descent theorem for complex decompositions of weakly injective real functions. We use the latter theorem. For the general semiconjugacy we use the orbifold and Galois-closure ideas of Pakovich; see [Invariant curves for endomorphisms of $\mathbb P^1\times\mathbb P^1$, §§2–3, especially Theorems 2.7 and 3.1](https://pakovich.github.io/inv.pdf#page=12). We include the needed arguments since we use a divisibility condition weaker than minimality, must make an enlarged orbifold compatible with both conjugation and the entire covering group, and require a simultaneous round metric on the final cover.

## 1. Normalization and primitivity

Put $f^*(z)=\overline{f(\bar z)}$. The Zariski closure of $\{(z,\bar z):z\in C\}$ in $\mathbb P^1\times\mathbb P^1$ is an irreducible algebraic curve: it is proper by hypothesis, and irreducibility follows by analytic continuation along $C$. Its normalization $Y$ carries the induced antiholomorphic involution from $(z,w)\mapsto(\bar w,\bar z)$ and the endomorphism $g$ induced by $(f,f^*)$. The graph along $C$ lifts to an embedded circle in the fixed locus of this involution. Indeed, even at a singular point the local analytic Schwarz graph of $C$ specifies a smooth complex branch, hence one point of the normalization, with first projection unramified. The lift is respected by $g$ by continuity from the smooth locus and $g$ acts homeomorphically there.

Let $h$ be the first projection. As $hg=fh$ (composition notation), $\deg g=d$. By Riemann–Hurwitz $Y$ has genus zero or one. In genus one $g$ expands the Euclidean metric of the torus by $\sqrt d$, impossible by the length of the lifted circle. Thus $Y$ is a sphere and we may make the involution ordinary conjugation; the lifted circle is the entire fixed circle $\widehat{\mathbb R}$. We have
$$
 fh=hg,\qquad g\in\mathbb R(z),\qquad
 \mathbb C(h,h^*)=\mathbb C(z).                                      \tag{1}
$$
The last equality holds because the two projections $h,h^*$ give the normalization map. Also $g|_{\widehat{\mathbb R}}$ is a homeomorphism, and $h$ is injective and unramified there.

Suppose $\deg h>1$. First,
$$
 \mathbb C(h,g)=\mathbb C(z).
$$
Otherwise a Lüroth generator $u$ gives a common right factor of degree $>1$. By Müller's Theorem 1.5 applied to the decomposition of $g$, postcomposing $u$ by a Möbius map makes it real. The theorem applies because a real homeomorphism on the circle has, in particular, a regular real argument whose image has no other real preimage. Then $u$ is also a right factor of $h^*$, contradicting (1).

Next $g$ has no exceptional point (a point with finite full backward orbit). Recall that such points form a completely invariant set of at most two points, permuted with full local degree. Indeed a finite backward orbit including its root must map bijectively to itself by counting preimages; the size bound follows by Riemann–Hurwitz. If the exceptional set is nonempty, some point $x$ in it is real: otherwise it consists of two conjugate points and a change sending them to zero and infinity turns the real line into a unit circle and $g$ into $c z^{\pm d}$, impossible on that circle. With a real exceptional point, all exceptional points are real. For a return $g^n(x)=x$, comparison of local degrees in (1) makes $h(x)$ fixed of full local degree for $f^n$. Hence $h^{-1}(h(x))$ is completely invariant under $g^n$ and consists entirely of exceptional points of $g$. This contradicts injectivity and absence of ramification of $h$ on $\widehat{\mathbb R}$.

## 2. A covering carrying the full fiber symmetry

Use the Galois closure of $h$ in ordered-tuple form. For $s=\deg h$, take an irreducible component of the curve of ordered tuples of all $s$ distinct elements of a generic fiber of $h$, and normalize its compact closure to $X$. Let $\pi:X\to Y$ be the first coordinate. Write $K$ for the permutations of coordinates preserving the chosen component, and $H$ for its subgroup fixing coordinate one. Then
$$
 X/H=Y \quad\text{via }\pi,\qquad X/K=\mathbb P^1 \quad\text{via }h\pi .
$$
Indeed, over the complement of the branch values, the tuple covering has disjoint components and any two tuples in a common fiber are related by a unique permutation, preserving the component if both tuples are there. The same holds fixing the first coordinate. In particular the groups act faithfully and $\pi$ has the same local degree $b(y)$ throughout its fiber over $y$.

By $\mathbb C(h,g)=\mathbb C(z)$, coordinatewise application of $g$ to a generic tuple again gives distinct entries, now over the image under $f$. Reorder them once, preserving coordinate one, to return to the chosen component. This is possible because each component projects surjectively to the first coordinate, so the components can be matched over the same generic first coordinate. We obtain a holomorphic map $G:X\to X$ with
$$
 \pi G=g\pi,\qquad Gk=\tau(k)G \quad(k\in K)
$$
for an automorphism $\tau$ of $K$: conjugate the permutations by that reordering. Surjectivity of the induced nonconstant map ensures the conjugated permutations preserve the component. The construction on generic tuples extends on the compact normalizations.

## 3. A compatible enlargement

Call a function $u:Y\to\mathbb N_{\ge1}$ equal to one off finitely many points a weight, and write $e_g$ for local degree. Say that it is compatible if
$$
 u(gy)\mid e_g(y)\,u(y)\qquad(y\in Y).                               \tag{2}
$$
The weight $b$ above is compatible, by local degrees in $\pi G=g\pi$. Pointwise least common multiples preserve (2). Put
$$
 \chi(u)=2-\sum_y(1-1/u(y)).
$$
Riemann–Hurwitz gives
$$
 (d-1)\chi(u)=\sum_y\left(\frac{e_g(y)}{u(gy)}-\frac1{u(y)}\right)\ge0.          \tag{3}
$$
In fact $\chi(u)>0$. Otherwise $u(gy)=e_g(y)u(y)$ everywhere. The corresponding flat cone metric has density comparable near each marked point to $|z|^{1/u(y)-1}$ in centered coordinates. To see it directly, put an unmarked point at infinity and take
$$
 ds=\prod_{u(y)>1}|z-y|^{1/u(y)-1}|dz|.
$$
This is regular at infinity since the exponents sum to $-2$. The log ratio of $g^*ds$ to $ds$ is harmonic off finitely many points and extends harmonically there by the local-degree equality. It is constant, giving expansion $\sqrt d$ by finite area. This contradicts the finite positive length of the real circle and homeomorphic action there. No symmetry of $u$ is needed for this exclusion.

We have $\chi(b)>0$, so $X$ is a sphere by Riemann–Hurwitz for $\pi$, since $\chi(X)=\deg(\pi)\chi(b)$. Call a weight good if its support (the points of weight greater than one) is empty, has two points of equal weights, or has at least three points. The quotient weight $b$ is good: for a nontrivial quotient with at most two branch values, the unbranched covering of the punctured sphere forces two branch values and equal full ramification there (equivalently use Riemann–Hurwitz). Good weights are closed under finite pointwise least common multiples.

There is a largest good compatible weight $m$ under pointwise divisibility. Indeed, (3) with strict positivity bounds the size of every support by three. Taking finite least common multiples shows their union still has size at most three. If the values at any point were unbounded, (2) would force unbounded values at each point of its full backward orbit, contradicting absence of exceptional points. Thus the required least common multiple is finite. In particular $b\mid m$ and $m(\bar y)=m(y)$ by reality of $g$.

On $X$ put
$$
 v(x)=m(\pi x)/b(\pi x).
$$
We claim $v$ is $K$-invariant. By the local-degree identity
$$
 e_g(\pi x)b(\pi x)=e_G(x)b(\pi Gx),
$$
compatibility of $m$ gives $v(Gx)\mid e_G(x)v(x)$. Thus
$$
 v'(x)=\operatorname{lcm}_{k\in K}v(kx)
$$
is compatible with $G$ as well, using $Gk=\tau(k)G$. Since $v'$ is $H$-invariant, $m'(\pi x)=b(\pi x)v'(x)$ is well-defined; by the same local-degree identity $m'$ is compatible with $g$.

Also $m'$ is good. It is a multiple of $m$, so this needs checking only for small supports. For $m=1$ it is immediate. If $m$ has two equal weights $r$, then either $\pi$ is unramified, hence Möbius, or $b$ has the same two points with equal weights $s_0=\deg\pi$, each with a single preimage. In either case $v$ is trivial or has just two equal weights, as a pullback with the indicated division. If $m'$ still has only two points of support, $v'$ cannot acquire any new marked preimages outside that pair of fibers. Thus $v'=v$ in this case and the two weights remain equal. This proves goodness. By maximality $m'=m$, proving the claim.

## 4. A simultaneous round metric

Use a finite spherical quotient $B:Z\to Y$ with $Z=\mathbb P^1$ and local degrees $m(Bz)$. It exists by the elementary spherical list: the trivial case, cyclic quotients with two equal weights, and triples $(2,2,n),(2,3,3),(2,3,4),(2,3,5)$ from the rotation groups of the dihedron, tetrahedron, octahedron and icosahedron. These exhaust the good weights of positive characteristic, and Möbius changes place up to three marked points arbitrarily.

We spell out the lifting rule used below. For a sphere map $A$ from a sphere with local degrees constant on each fiber, a nonconstant sphere map $D$ lifts through $A$ if at each point the local degree of $D$ is a multiple of the indicated degree of $A$ over its image. Indeed, outside inverse images of branch values, loops about each puncture have trivial monodromy on every sheet by that divisibility, and generate the fundamental group. The lift extends at punctures by local power coordinates. One can prescribe a sheet over a regular base value. In particular $A$ is a regular quotient: lift $A$ itself to obtain Möbius deck maps transitive on generic fibers. Two lifts of the same map differ by such a deck map. The analogous statement for antiholomorphic maps follows by conjugation of the source.

By $b\mid m$, write $B=\pi q$ with $q:Z\to X$ of local degrees $v(qz)$. Since $v$ is $K$-invariant, each $k\in K$ lifts through $q$ to Möbius transformations of $Z$; denote the group of these lifts by $\widetilde K$. Each element preserves $hB$. Real symmetry of $m$ also gives a lift $\sigma$ of conjugation through $B$, chosen to fix a point over a regular real value. It is an anti-Möbius involution since its square is a deck map fixing an unramified point.

These transformations need not a priori be isometries in the same round metric. To prove this, lift $Gq$ through $q$ by compatibility of $v$ and call the rational lift $L$, so
$$
 qL=Gq,\qquad BL=gB .
$$
For each $\tilde k\in\widetilde K$ lying over $k$, $L\tilde k$ and any lift of $\tau(k)$ composed with $L$ have the same $q$-projection. They differ by a deck map of $q$, so $L\tilde k=\tilde k' L$ for some $\tilde k'\in\widetilde K$. Also $L\sigma$ and $\sigma L$ have the same $B$-projection, so they differ by a deck map of $B$. Every such deck map lies in $\widetilde K$ since $\pi q=B$ and $\pi$ is the quotient by $H$. Therefore in the group $\mathcal D$ generated by $\widetilde K$ and $\sigma$, for every $a$ there exists $a'\in\mathcal D$ with
$$
 La=a'L.
$$
This relation holds also with every iterate of $L$ (changing $a'$). Hence $\mathcal D$ preserves the critical set of each iterate. Some such set contains at least three points: $L$ has no exceptional point, since a full-degree periodic return for $L$ would project by $B$ to one for $g$ by comparing local degrees. Thus any critical point has infinite backward orbit. Since Möbius transformations are determined by three images, $\mathcal D$ is finite, allowing also the antiholomorphic coset.

In suitable Möbius coordinates this whole finite group acts by spherical isometries: for instance lift the transformations to linear or antilinear maps on $\mathbb C^2$ with determinant modulus one for their matrix parts, then average the squared Hermitian norm (the phase ambiguity has no effect). Hence the fixed locus of $\sigma$ is a great circle $E$, and $B(E)\subset\widehat{\mathbb R}$.

## 5. The intersection obstruction

For any $\tilde k\in\widetilde K$ there exists $z\in E$ with $\tilde k z\in E$, because two great circles intersect. Since $hB\tilde k=hB$ and $h$ is injective on $\widehat{\mathbb R}$, we have $B(\tilde k z)=B(z)$. Moreover $h$ is unramified there. Thus the same equality holds on a neighborhood of $z$ by local injectivity of $h$, hence everywhere. Projecting to $X$, this implies $\pi k=\pi$ for every $k\in K$. So $K=H$, contradicting $\deg h>1$.

We conclude that $h$ is Möbius, and $C=h(\widehat{\mathbb R})$ is a generalized circle.
