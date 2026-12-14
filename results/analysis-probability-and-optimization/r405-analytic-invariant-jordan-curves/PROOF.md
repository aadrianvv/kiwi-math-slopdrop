# Homeomorphic analytic invariant curves: circles or rotation levels

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r405.md). This is not peer review or formal verification.

Research draft.

**Theorem.** Let $f$ be rational of degree $d\ge2$ on the Riemann sphere. Suppose $C$ is a nonsingular real-analytic Jordan curve and $f$ maps $C$ homeomorphically onto itself. Then either

1. $C$ is a generalized circle; or
2. $C$ is a level curve of a linearizer in an invariant Siegel disk or Herman ring.

In particular, a noncircular such curve cannot even meet the Julia set. This gives a negative answer to the existence question in [Eremenko (2012), p. 263](https://www.impan.pl/shop/en/publication/transaction/download/product/88356#page=1) and [MathOverflow 116040 (December 2012)](https://mathoverflow.net/questions/116040/invariant-curves-of-rational-functions). It also answers [Question 1 of the November 2025 problem note](https://www.math.purdue.edu/~eremenko/dvi/invariant.pdf#page=1) negatively: in that version the action is assumed topologically conjugate to an irrational rotation, and both circles and rotation-domain levels are excluded. In its terminology there are no **analytic** degenerate Herman rings. Compare also [the 2009 Oberwolfach problems of Eremenko and Bergweiler](https://publications.mfo.de/bitstream/handle/mfo/3156/OWR_2009_54.pdf?isAllowed=y&sequence=1#page=32) on invariant curves and irrational rotations. [Left to Solve's entry](https://lefttosolve.com/p/mo-116040) lists the existence question as a target, not a solution; this manuscript is not a Lean formalization. This is specific to the analytic regularity: [Fei Yang, Theorem A and the paragraph following it](https://arxiv.org/pdf/2207.06770#page=3) gives smooth examples and explicitly distinguishes the analytic question.

The main input besides classical function theory and complex dynamics is the [algebraic homeomorphism theorem](ALGEBRAIC-HOMEO.md) in this folder. We replace the Poincaré parametrization of [Eremenko (2012), pp. 264–265](https://www.impan.pl/shop/en/publication/transaction/download/product/88356#page=2) by a surface of forward image germs of a whole Schwarz collar. No periodic point, smooth conjugacy to a rotation, or noncriticality of the restriction is required.

## 1. A surface carrying the entire curve

In fact we first prove the following stronger reduction:
$$
 f(C)\subseteq C,\qquad C\cap J(f)\ne\varnothing
 \quad\Longrightarrow\quad C\ \text{is algebraic or } f\ \text{is Lattès}.       \tag{1}
$$
Here algebraic means contained in a real algebraic curve.

By a Möbius change put $C$ in the finite plane. On a connected collar $U$ of $C$ let $S$ be its holomorphic Schwarz function: $S(z)=\bar z$ for $z\in C$. This exists by local analytic straightening, uniqueness on overlaps at the curve and shrinking the collar. Put $f^*(w)=\overline{f(\bar w)}$ and
$$
 A=(f,f^*):(\mathbb P^1)^2\to(\mathbb P^1)^2,\qquad
 P_j(z)=A^j(z,S(z)),\quad z\in U,\quad j=0,1,\ldots .
$$
Take a separate copy $U_j$ of $U$ at each stage. At a parameter $z\in U_j$, take the pointed irreducible complex curve germ traced by $P_j$ near $z$. In the disjoint union of the $U_j$, identify parameters exactly when **both the point and this image germ** agree, with the quotient topology. Denote the quotient by $X$, and the maps from the copies by $\iota_j$.

We check the surface construction, in particular that no closedness of the union of the images in the ambient product is needed.

* In centered local coordinates a parametrization has the form
  $$
  (t^k,\ \sum_{\ell\ge1}a_\ell t^\ell).
  $$
  Its first component is nonconstant since it comes from $f^j$. Dividing all exponents by the greatest common divisor $b$ of $k$ and the indices with nonzero coefficients gives a primitive parametrization in $s=t^b$. It is injective in a sufficiently small disk: none of the finitely many nonidentity rotations fixing the first monomial preserves the second series, so after shrinking there are no nonzero coincidences. It is regular off the center and parametrizes the irreducible image germ. Two primitive parametrizations of the same germ have invertible holomorphic change of variable, by matching on punctured neighborhoods and removing the singularities at the centers.
* The quotient projection is open. In fact if an open parameter set contains a representative of a germ, its image contains all the pointed germs along a sufficiently small primitive disk there. At any other representative of that germ, a sufficiently small parameter disk therefore projects into the same image, by the preceding primitive identification. This proves openness by the definition of the quotient. Each small primitive disk thus supplies an open chart: in the corresponding parameter disk the identification is exactly by $t^b$, and the projection is continuous and open. These charts have holomorphic transitions. The quotient is second countable by openness and countability of the disjoint union.
* For different image points, separate by disjoint ambient neighborhoods. For different germs at the same point, distinct irreducible curve germs have isolated intersection there (equivalently compare series after a common root substitution in the first coordinate). Choose small representatives meeting only at that point. Their open chart images in $X$ are disjoint since even at that point the germs differ. Thus $X$ is Hausdorff. Accumulation of other, unrelated sheets in the ambient space does not affect these separations.

The two coordinates give holomorphic maps $h,h_2:X\to\mathbb P^1$, with $(h,h_2)\iota_j=P_j$. In particular $\iota_0$ is an embedding with $h\iota_0=\mathrm{id}_U$. For $z\in C$ we have
$$
 \iota_j(z)=\iota_0(f^j(z)).                                         \tag{2}
$$
Indeed near $z$ the identity $(f^*)^j\circ S=S\circ f^j$ holds by analytic continuation from the real arc, since $f^j(C)\subseteq C$. As $f^j$ is open, this gives the entire Schwarz graph germ, even at critical points. Thus all the connected chart images $\iota_j(U)$ meet $\iota_0(U)$, so $X$ is connected.

Advancing one stage induces a holomorphic self-map $g$ of $X$:
$$
 g\iota_j=\iota_{j+1},\qquad hg=fh,\qquad h_2g=f^*h_2.                 \tag{3}
$$
Equal image germs remain equal under the finite ambient map $A$, so advancement is well-defined. It is continuous by the quotient topology, and holomorphic since in each primitive chart the holomorphic parametrization of the next stage is constant on the fibers of $t\mapsto t^b$ and hence factors holomorphically through this power. In particular (2) realizes the entire lifted curve $K=\iota_0(C)$ as a compact embedded circle with $g(K)\subseteq K$.

We also have a finite valence bound
$$
 \#g^{-1}(x)\le d^2\qquad(x\in X).                                  \tag{4}
$$
Indeed for $h(x),h_2(x)$ avoiding the respective critical values of $f,f^*$, the pointed image germ at $x$ has only $d^2$ possible inverse germs under $A$, each determining at most one point of $X$. Such $x$ are dense since both coordinates are nonconstant. More than $d^2$ distinct preimages of any other point would persist over an open set by taking disjoint neighborhoods and using openness of $g$. We need no surjectivity here.

## 2. Normality and the non-hyperbolic alternatives

Suppose $X$ is hyperbolic, with universal cover $\pi:\mathbb D\to X$. Choose a small simply connected disk $D\subset U$ about any point $z_0\in C$. Every $g^n\iota_0|_D$ lifts through $\pi$ to the unit disk. The lifts can be chosen to have their values at $z_0$ in a **fixed compact subset** of $\mathbb D$: the projected values lie in $K$, which is covered by finitely many relatively compact subneighborhoods of covering charts, each with a chosen inverse sheet. Thus from every sequence we can extract locally uniformly convergent lifts by Montel, with limit still in $\mathbb D$ by the maximum principle and the basepoint bound. Composing with $h\pi$ gives local uniform convergence in the spherical metric of the corresponding iterates
$$
 h g^n\iota_0|_D=f^n|_D .
$$
This proves normality near every point of $C$ in the original coordinate, contradicting the Julia-set hypothesis of (1).

By uniformization, $X$ is therefore compact, or conformally $\mathbb C$ or $\mathbb C^*$. If compact, the two meromorphic functions $h,h_2$ are algebraically dependent. A nonzero polynomial relation restricts on $K$ to a relation in $z,\bar z$, giving (1).

In the noncompact cases (4) and the great Picard theorem extend $g$ to a rational map of the sphere: an essential singularity at a missing point would contradict the valence bound. If the degree were one, this Möbius map would permute the missing points, since their preimages must be missing. On $\mathbb C$ it would be affine, on $\mathbb C^*$ a scaling or $z\mapsto c/z$. On $\mathbb C$, a multiplier of modulus greater than one is impossible because $g^n(K)\subseteq K$ and $K$ has positive diameter; the remaining affine iterates are locally equicontinuous, with bounded translations by boundedness of a single orbit. On $\mathbb C^*$ an inversion has order two, and a scaling preserving the compact forward orbit constraint must have modulus one. In all cases the iterates have locally uniformly convergent subsequences with values in $X$ along any sequence, so (3) gives the same normality contradiction. In the affine contraction case the subsequential limit may of course be constant.

Thus the rational extension of $g$ has degree at least two. All missing points are exceptional for it, as their full backward orbits remain among the missing points. If both $h,h_2$ extend rationally we again get algebraic dependence. Otherwise restrict a non-rational coordinate to the sphere minus the exceptional set of $g$; it still cannot extend rationally by the identity theorem. By (3) this is a holomorphic sphere-valued semiconjugacy to $f$ or to $f^*$. Apply [Buff–Epstein, From local to global analytic conjugacies, Theorem 2](https://www.math.univ-toulouse.fr/~buff/Preprints/Conjugacy/Conjugacy.pdf#page=3), a result credited there to Eremenko: the target is an integral Lattès map. This gives the Lattès conclusion for $f$ in either case, and proves (1).

## 3. The homeomorphic case

Now suppose $f$ maps $C$ homeomorphically onto itself. If $C$ meets $J(f)$, use (1). A Lattès map expands the length metric descending from its Euclidean torus by $\sqrt d$ away from the finite branch and critical sets. The length of $C$ in this metric is finite and positive, since a cone point of order $s$ gives an integrable density of order $|z|^{1/s-1}$ in centered coordinates along the nonsingular analytic arc. The image traverses the same curve just once, contradicting expansion. Hence $C$ is algebraic, and the [algebraic homeomorphism theorem](ALGEBRAIC-HOMEO.md) makes it a generalized circle.

If $C$ misses $J(f)$, connectedness puts it in a single Fatou component $V$. Since $f(C)=C$, this component is invariant. No sequence of iterates can converge locally uniformly to a constant on $V$, as the images of the compact set $C$ all have the same positive diameter. By the classical classification of periodic Fatou components for rational maps, $V$ is a rotation domain, a Siegel disk or Herman ring. In linearizing coordinates the image of $C$ is a compact Jordan curve invariant under an irrational rotation. It contains a nonzero point, hence the entire centered circle of that radius by density of the orbit. One Jordan curve cannot properly contain another. This is exactly the asserted level-curve alternative.

## 4. The non-injective onto case

**Corollary.** Under the same degree and curve hypotheses, if $f(C)=C$ and $f|_C$ is not injective, then $C$ is contained in a real algebraic curve or $f$ is a Lattès map.

Indeed, the Fatou-component argument in §3 uses only $f(C)=C$. If $C$ missed the Julia set, it would be a rotation level and the restriction would be injective. Thus $C$ meets the Julia set and (1) applies.

For this onto interpretation of [Eremenko's Question 3](https://www.math.purdue.edu/~eremenko/dvi/invariant.pdf#page=2), the corollary needs no repelling point or additional critical-point, parabolic-point or Julia-set hypotheses. Compare [the original Theorem 1 and Corollary](https://www.impan.pl/shop/en/publication/transaction/download/product/88356#page=2), where a repelling periodic point is required together with **either** condition (a) **or** condition (b). Neither the theorem above nor this corollary classifies proper forward images.
