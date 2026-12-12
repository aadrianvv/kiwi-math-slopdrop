# Which densities can approach Edwards' book bound?

**Proposed stability theorem.** Suppose a sequence of graphs of growing order $n$ has $m\ge\lfloor n^2/4\rfloor$ edges, contains a triangle and has booksize
$$
 b=2m/n-n/3+o(n).
$$
Write $T$ for the number of triangles and $Q$ for the sum of squared degrees. Every limit point of $2m/n^2$ belongs to
$$
 \{1/2,2/3\}\ \cup\
 \left\{\frac{2(s-1)}{3s}:s=5,6,\ldots\right\}.
$$
Along any subsequence with convergent density, $o(n^2)$ edge edits suffice to reach one of the corresponding [equality patterns](supporting/regular/EQUALITY.md) with class sizes rounded to integers. At $1/2$ one may need different patterns or different parameters along the subsequence. For $J(a,c)$ the nine grid proportions are $1/12$, the three extra row proportions are equal and the three extra column proportions are equal, with one of each adding to $1/12$. All listed densities occur by exact examples. In particular every compact subset of $[1/2,1]$ disjoint from the list has a uniform positive gap in $b/n$ above Edwards' bound for sufficiently large graphs under the same edge and triangle hypotheses. The grid examples are classical, see [Bollobás and Nikiforov, Example 4](https://arxiv.org/abs/math/0405080). The claim here is necessity and stability. See also the [literature checks](supporting/regular/EQUALITY.md).

## Reductions in a cut limit

Take a cut-convergent subsequence with $2m/n^2\to d$. Put $\lambda=d-1/3$. For $d=1/2$, [the earlier proof](p7i-triangle-densities.md) excludes a triangle-free limit and classifies the cases where zero-codegree edges have positive mass. Otherwise that argument gives a graphon $W$ of degree $d$ and common-neighbor integral $\lambda$ on almost every edge. Moreover, in graphon sampling, almost surely each further vertex sees exactly one or two members of any triangle.

These same properties hold for $d>1/2$. Indeed divide
$$
 (6b-n)mb/3\ \ge\ (6b-n)T\ \ge\ b(Q-mn)\ \ge\ bm(4m/n-n)
$$
from [the finite argument](supporting/regular/EQUALITY.md) by $n^4$. The outside limits coincide. As $6\lambda-1>0$, degree variance after normalization tends to zero and the codegree averaged over edges divided by $n$ tends to $\lambda$. These limits pass by homomorphism densities. The graphon codegree on edges is at most $\lambda$ by taking every fixed book moment just as in the earlier proof. Thus equality holds almost everywhere on edges. For a sampled triangle, the conditional expected sum of the three adjacency indicators of a further vertex minus their three pair products is $3(d-\lambda)=1$. This difference is the indicator of seeing one or two triangle members. Hence the claimed property holds, excluding in particular a four-clique. Also the common nonneighbor integral on edges is $p=1-2d+\lambda=2/3-d\ge0$.

## The limit is zero-one

We work up to null sets throughout. For a typical $x$ use the measure $d\nu(z)=W(x,z)\,dz$ of mass $d$. Under this measure the kernel $W$ is $\lambda$-regular by the edge codegree condition. Suppose $0<W(x,y)<1$ on a positive mass of pairs. For a typical such pair, on almost every edge $zw$ under $\nu$ the vertex $y$ must meet exactly one of $z,w$. Indeed both outcomes of its adjacency to $x$ have positive conditional probability and $xzw$ is a triangle. Independence of the two remaining edge choices forces $W(y,z),W(y,w)$ to be zero and one in some order. As $\lambda>0$, this gives a bipartition under $\nu$ whose sides have equal mass by regularity. But the mass with $W(y,z)=1$ is exactly $\lambda$, by the codegree of $xy$. Thus $\lambda=d/2$, forcing $d=2/3$.

Here $p=0$. For fixed typical $x$, almost all pairs $y,z$ in the fractional part of its row satisfy $W(y,z)=1$, since on $xy$ the integral of $(1-W(x,z))(1-W(y,z))$ vanishes. A positive fractional part would thus give a four-clique with positive probability. This proves the assertion.

## Separation and finite reduction

Write $A=N(x)$ and use Lebesgue measure for set sizes. For $d=2/3$, nonadjacent pairs have identical rows almost everywhere. Indeed for a typical nonedge $xy$, almost every neighbor $z$ of $x$ must see $y$ by the zero common nonneighbor integral on $xz$. Equal degrees give the conclusion.

Suppose $d<2/3$ and take a typical nonedge $xy$. Put $P=A\cap N(y)$ and $r=|A\setminus P|$. If $r>0$ take a typical $v\in A\setminus P$. By the [common-neighbor partition argument](supporting/regular/PROOF.md), $P$ splits into independent parts of measures $\lambda$ and $d-r-\lambda$. Indeed $A\setminus P$ is independent since $y$ cannot miss an entire triangle through $x$. Thus $v$ sees $\lambda$ inside $P$. These neighbors form an independent set since a four-clique is forbidden, and the rest of $P$ is independent since $v$ cannot miss an entire triangle through $y$. Each assertion here holds almost everywhere by Fubini applied to the forbidden configurations.

Every vertex of $P$ up to a null set has degree between $\lambda-r$ and $\lambda$ in $P$, by regularity inside $A$. Counting cross edges gives
$$
 (d-r-\lambda)(\lambda-r)\le\lambda^2.
$$
Since $d>2\lambda$, this fails for all sufficiently small $r>0$. Thus the $L^1$ distance $2r$ of the two rows is either zero or bounded away from zero in terms of $d$. Adjacent rows have distance $2(d-\lambda)$, so the separation holds for almost every pair.

The row distribution in the separable space $L^1[0,1]$ is therefore countably atomic. Cover the space by countably many balls of diameter smaller than the separation. On each ball of positive mass two independent conditional rows agree almost surely, forcing a point mass. By symmetry and Fubini, $W$ is constant on every pair of resulting classes, and each diagonal block is zero by the distance for adjacent rows. There are in fact only finitely many classes. Truncate the list after classes of total mass greater than one minus the separation. Coincidence on this finite list forces two binary rows to agree everywhere up to null sets.

## From finite types to edit distance

The positive class masses sum to one. For the fixed zero-one adjacency matrix on these types, prescribing the common degree $d$ and the edge codegrees $d-1/3$ gives a rational linear system in the masses **and** $d$. Include $d=1/2$ or $d=2/3$ at either endpoint. By rational elimination approximate this solution by rational ones preserving positivity and the strict inequalities in the interior. Clearing denominators now produces finite graphs to which the [exact classification](supporting/regular/EQUALITY.md) applies. Thus $d$ lies in the displayed closed list. For an interior limit the grid size is eventually fixed since each interior density is isolated. At the endpoints the stated patterns form a compact family, allowing zero masses in the extra classes. The approximations converge to $W$ in cut distance by convergence of masses, so $W$ has cut distance zero to one of the listed patterns.

Finally cut convergence to a finite zero-one step graphon gives the asserted edit approximation by the rounding argument in [§1 of the earlier proof](p7i-triangle-densities.md). If a subsequence remained a positive normalized edit distance from the allowed family, extract a further cut-convergent subsequence to contradict this conclusion. Compactness gives the stated uniform gap in the same way.
