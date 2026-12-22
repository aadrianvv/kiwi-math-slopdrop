# Jointly periodic points for affine relative cellular automata

Research draft, 17 December 2026. Independent proof audit passed; final priority checking remains separate. A restricted result on the Blanchard–Tisseur/Boyle–Kitchens periodic-point problem for onto cellular automata. It gives a closure property under affine-relative extensions; it does not solve the arbitrary onto case.

Let \(B,C\) be finite alphabets and write a triangular cellular automaton on \((B\times C)^{\mathbb Z^s}\) as
\[
             F(b,z)=(P(b),F_b(z)).
\]
Here \(P\) is a CA and the second coordinate is given by one fixed finite local rule applied to the two tracks. For a fixed \(b\), the map \(F_b\) need not itself commute with all shifts. A configuration is **jointly periodic** if it is periodic under the automaton and invariant under a finite-index subgroup of spatial translations.

**Theorem.** If the triangular CA \(F\) is onto, then \(P\) and every fiber map \(F_b\) are onto. In addition every \(F_b\) preserves the uniform Bernoulli measure of \(C^{\mathbb Z^s}\). If \(C\) is any finite group, every \(F_b\) is affine on the coordinatewise group, and \(P\) has dense jointly periodic points, then \(F\) has dense jointly periodic points. Thus one may add any finite tower of such relative affine tracks over a base already known to have dense jointly periodic points.

Here “affine on the coordinatewise group” means \(F_b(z)=a_b L_b(z)\) with \(L_b\) a continuous group homomorphism, and \(a_b\in C^{\mathbb Z^s}\). There is no assumption that \(L_b\) is independent of \(b\), that the full two-track automaton is a homomorphism, or that either fiber or base is closing.

## 1. Fiberwise surjectivity without affine structure

The base is onto by projection. If \(F_b\) is not onto, its compact image misses a whole output cylinder. Whether a word on that finite output region can be attained depends on only a finite \(b\)-patch, by locality in both tracks. Extend that \(b\)-patch to a spatially periodic configuration \(b'\) by taking a sufficiently large period in all axes. The map \(F_{b'}\) still misses the same output cylinder. Since \(b'\) is periodic, \(F_{b'}\) commutes with translations by the period sublattice and is an ordinary CA after recoding into spatial blocks on that lattice. By the Moore–Myhill Garden-of-Eden theorem, failure of surjectivity gives two different fiber configurations with finite difference set and the same fiber image. Together with the same base \(b'\), this contradicts preinjectivity of the onto \(F\). Conversely, base and fiber surjectivity plainly imply total surjectivity.

For any finite output region, choose a periodic \(b'\) matching the relevant \(b\)-patch as above. Under uniform Bernoulli input the joint output distribution in that region is identical for \(F_b\) and \(F_{b'}\). The latter, after grouping, is an onto CA on a full shift, hence preserves uniform Bernoulli by the balance theorem. Grouping a uniform Bernoulli measure gives uniform Bernoulli measure on the grouped alphabet. This proves the claimed preservation for every \(b\), not just for typical environments.

## 2. Affine return along a periodic driver

Fix a cylinder in the full two-track space. First choose a jointly periodic base \(b\) extending its base patch. There are a positive integer \(q\) and a spatial period \(p\) in all axes with \(P^q(b)=b\) and \(b\) invariant under \(p\mathbb Z^s\). Each \(P^j(b)\) is also invariant under those spatial translations. The return map
\[
                   R=F_{P^{q-1}(b)}\circ\cdots\circ F_b
\]
is an onto affine CA over the blocked finite-group alphabet \(C^{\{0,\ldots,p-1\}^s}\); onto follows from §1, and the affine property is closed under composition on noncommutative groups as well. Thus \(R(z)=aL(z)\) with an onto group CA \(L\) on the blocked full shift.

Block-constant configurations form a nonempty finite \(R\)-invariant set. Pick one on a cycle, say \(R^m(z_*)=z_*\). Since \(R^m(z)=a_m L^m(z)\), the identity
\[
       R^m(z_* z)=a_m L^m(z_*)L^m(z)=z_* L^m(z)
\]
conjugates \(R^m\) to \(L^m\) by left translation by the block-constant configuration \(z_*\); this commutes with block shifts. The known periodic-density theorem for group CA gives joint spatial and temporal periodic density of \(L^m\), hence of \(R^m\) and \(R\). Choose its periodic point in the given fiber cylinder. Combined with \(b\), it yields a jointly periodic point of \(F\) in the original cylinder. Induction gives the finite tower version.

The same argument works if the pointwise affine assumption is replaced by the weaker condition that the fiber return maps over a dense set of jointly periodic bases are affine in the blocked coordinates. More generally the proof shows that density lifts whenever those return maps already have dense jointly periodic points; §1 supplies surjectivity automatically.

## 3. Example outside closing and global affine rules

In one dimension take two binary driver tracks \(u,v\) and a binary fiber \(z\). Let \(P\) shift \(u\) by one site to the left and \(v\) by one site to the right, and set \(b_i=u_i+v_i\bmod 2\) for the control at site \(i\). Define the fiber update over \(\mathbb F_2\) by
\[
 (F_{u,v}z)_i=
 \begin{cases}
     z_i+z_{i+1},& b_i=b_{i+1}=0,\\
     z_i+z_{i-1},& b_i=b_{i-1}=1,\\
     z_i,&\text{otherwise.}
 \end{cases}
\]
Every fiber map is onto: solve independently on each maximal constant-control run. For a finite run, solve successively from the identity end (right end for a 0-run, left end for a 1-run). For an infinite run, either solve from an identity end, or choose one bit freely and propagate along the adjacent XOR equations. Thus \(F\) is onto and has dense jointly periodic points by the theorem. It is not left- or right-closing: take control \(b_i=1\) for \(i<0\), \(b_i=0\) for \(i\ge0\), for instance by \(v=0,u=b\); the all-zero fiber and the flip of either half-line have identical images with the same drivers. On a constant control, every fiber output has exactly two preimages; on an alternating control the fiber is the identity with exactly one preimage. The base is reversible, so the total map also has these different preimage cardinalities. This rules out conjugacy to any onto affine endomorphism of a group, whose nonempty fibers are cosets of one fixed kernel. Moreover the opposite driver speeds imply sensitivity for every spacetime shear \(\sigma^a F^b\) with \(b>0\): at least one driver translate per iterate is nonzero and propagates arbitrarily remote driver disagreements to the origin. In particular it is not reduced to an almost equicontinuous rule by such a shear.

## 4. Prior and scope

* [Boyle–Kitchens, *Periodic points for onto cellular automata*](https://doi.org/10.1016/S0019-3577(00)87901-X), Theorem 4.4, proves joint periodic density for closing onto one-dimensional CA. [Boyle–Lee](https://arxiv.org/abs/math/0607178) distinguish temporal and joint periodic density in their 2006 conjectures.
* [Béaur–Kari, *Effective projections on group shifts to decide properties of group cellular automata*](https://arxiv.org/abs/2301.11133), Corollary 5, is the group CA theorem used in §2. Their discussion identifies the general one-dimensional temporal periodicity problem of Blanchard–Tisseur, and their group theorem is stronger than the original additive special cases.
* [Pivato, *Multiplicative cellular automata on nilpotent groups: structure, entropy, and asymptotics*](https://arxiv.org/abs/math/0108084), §3, introduced the relative/multiplicative and affine-relative framework, and proved decompositions and entropy/asymptotic results. This argument uses that pre-existing class rather than claiming the setup itself as new. The statement here is joint periodic density for a general affine relative extension over a suitable base, and the fiberwise onto lift is independent of affine structure. A targeted search did not locate the same periodic closure result; priority is provisional. No claim concerns arbitrary onto CA or more general group alphabets in the spatial action.
