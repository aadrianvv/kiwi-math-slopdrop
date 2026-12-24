# Small integral representatives for finite matrix groups

*Short consequence of [Polynomial simultaneous reduction of a lattice and its dual](FULL-REDUCTION.md).*

**Corollary.** For every finite subgroup $G\subseteq\operatorname{GL}_n(\mathbb Z)$ there exists a single $P\in\operatorname{SL}_n(\mathbb Z)$ such that
$$
 \max_{g\in G}\max_{i,j}|(P^{-1}gP)_{ij}|\le Cn^{1441}
$$
with an absolute $C$. Equivalently this holds for the image of every integral representation of a finite group, without a faithfulness assumption. The earlier bound in [Seysen, *A Measure for the Non-Orthogonality of a Lattice Basis* (1999)](https://doi.org/10.1017/S0963548399003764) is $\exp(O(\log^2 n))$.

**Proof.** Equip $\mathbb Z^n$ with the inner product obtained by summing the ordinary inner product over $G$, so the group acts by lattice isometries. Use the filtration of §4 of the companion, at each stage choosing a normalized-covolume minimizer of **largest rank**. It is unique: after scaling the minimum to one, two minimizing primitive sublattices $J,J'$ satisfy
$$
 \det(J+J')\,\det(J\cap J')\le\det J\,\det J'=1.
$$
Indeed, project $J'$ perpendicular to $\operatorname{span}J$ when measuring the sum; this does not increase the volume obtained by projecting just perpendicular to $\operatorname{span}(J\cap J')$, whose resulting covolume is $\det J'/\det(J\cap J')$. Here the spans are lattice-rational, the intersection is primitive, and the zero lattice has determinant one. Both factors on the left are at least one, also after saturation. Hence the saturated sum is another minimizer, proving uniqueness at largest rank. The chosen subspace is therefore invariant under every isometry, and the same applies successively in the orthogonal quotients.

Write the companion's basis as $ODW$ in orthonormal coordinates for this metric. In the frame $O$ every $g\in G$ is orthogonal and block diagonal for the filtration above. The diagonal entries of $D$ within each block have ratio at most $O(n^{1430})$ by (14), since their common scale cancels. Thus $D^{-1}O^\top g O D$ has operator norm $O(n^{1430})$, where $g$ here denotes its matrix in orthonormal coordinates. Every row of $W^{-1}$ and column of $W$ has Euclidean length at most $2\sqrt n(n+1)^5$. Sandwiching gives the asserted entry bound. The basis is integral unimodular in the original coordinates; reversing a column if necessary makes its determinant positive without changing absolute entries of the conjugates. $\square$

