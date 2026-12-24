# Brownian distance critical balls have a unique contact simplex and distinct radii

**Research draft, 19 December 2026.** This is a geometric companion to the [solution of Honzl's 2009 critical-point conjecture](./honzl-brownian-distance-critical-centers-countable.md), using its fixed-window contact estimate. It is not a second answer to the same conjecture.

Let \(B\) be standard Brownian motion in \(\mathbb R^d\), \(d\ge2\), on a fixed deterministic interval \([0,T]\). For each critical center \(x\) of distance from \(K=B[0,T]\), let \(r_x=\operatorname{dist}(x,K)>0\) and \(N_x=K\cap\partial B(x,r_x)\). Almost surely, simultaneously for every such center:

1. \(N_x\) is exactly an affinely independent simplex of between two and \(d+1\) vertices, and \(x\) is strictly in its relative interior.
2. Each point in \(N_x\) is visited exactly once by \(B\) on \([0,T]\).
3. Two distinct critical centers always have distinct radii.

In particular the geometric critical values identify the critical centers without multiplicity. There is no assertion here that every critical value changes topology or that the full critical set is discrete.

## 1. One extra contact or visit is too costly

Use the notation of the countability paper. Given \(k\) affinely independent minimal contacts \(p_1,\dots,p_k\), their affine circumcenter \(c(p)\) and radius \(r(p)\) are smooth in the contact coordinates on bounded nondegenerate localizations. We always restrict to such a fixed localization, a positive radius lower bound, and deterministic disjoint time windows with interior margins for the designated visits. As in that proof we may intersect over a countable family of these localizations, and path endpoints cannot be contact points.

Round the minimal tuple to the \(\epsilon\)-grid, with \(O(\epsilon^{-dk})\) choices. Its rounded circumcenter and radius are \(O(\epsilon)\) from the true ones, and as before shrink it by a sufficiently large multiple of \(\epsilon\), making the candidate closed ball lie strictly inside the true empty ball. If another, **spatially distinct** contact existed, its rounded location would be in a shell of thickness \(C\epsilon\) about the sphere determined by this rounded tuple. There are only \(O(\epsilon^{-(d-1)})\) choices for this extra lattice point, by disjoint grid-cell volumes in a slightly larger shell. Choose disjoint windows for all \(k+1\) visits. The fixed candidate-ball tests then have simultaneous probability \(O(\epsilon^{d(k+1)})\), by §2 of the countability paper, even though all windows belong to the same Brownian path. Combining entropy and probability bounds the expectation of the number of viable configurations by \(O(\epsilon)\). Along dyadic \(\epsilon\) this is summable. Any true configuration in the localization would force viable configurations at every sufficiently fine scale. Thus almost surely no extra contact exists. Minimality of the tuple gives strictly positive convex weights.

For a **repeat visit** to a contact point, select separate windows for its two visits, in addition to the other \(k-1\) contacts. The same candidate cap is tested in both visits, so there is no increase above \(O(\epsilon^{-dk})\) in the number of grid tuples. The probability of the \(k+1\) time-window tests is still \(O(\epsilon^{d(k+1)})\) by the uniform-in-the-starting-point conditional estimate. The \(O(\epsilon^d)\) resulting bound is summable as well, proving uniqueness of the visit times.

## 2. A coincidence of two critical radii loses one grid coordinate

Suppose two distinct centers \(x,y\) had the same positive radius. Write \(A,J\) for the labeled index sets of their contact simplices within the union of their \(m\) distinct spatial contacts. The two sets may share contacts. They cannot be equal: an affinely independent set has just one circumcenter in its affine span. Interchange the centers if necessary and choose an unshared label \(i\in A\setminus J\).

For an affinely independent tuple with center \(x=c(p)\) of positive radius \(r=r(p)\), use the affine weights \(\lambda_j\) such that \(x=\sum_{j\in A}\lambda_j p_j\), \(\sum\lambda_j=1\). At the tuple of interest these weights are positive by §1. Differentiating \(r^2=|x-p_j|^2\) and averaging the differential identities with these weights eliminates \(dx\), giving
\[
                            dr=\sum_{j\in A}\lambda_j
                                     \frac{p_j-x}{r}\cdot dp_j.             \tag{1}
\]
The weights in this calculation are evaluated at the base tuple; the identical left sides are being averaged, not differentiated with their weights. The unshared label \(i\) therefore gives a nonzero coordinate derivative of
\(F(p)=r(p_A)-r(p_J)\). Use a small box in the \(dm\) contact coordinates whose enlargement preserves the two nondegeneracy and positive-radius conditions and keeps one signed coordinate derivative of \(F\) bounded away from zero. These boxes can be chosen from a countable rational family, with a rational lower derivative bound, so they cover every possible coincidence.

Round the \(m\) distinct contacts in this localization to an \(\epsilon\)-grid. A true equality of radii forces \(|F(q)|\le C\epsilon\). For any fixed setting of all grid coordinates but the chosen coordinate, the mean value theorem makes the admissible part of that last grid line an interval of length \(O(\epsilon)\). There are thus \(O(\epsilon^{-(dm-1)})\) viable rounded spatial configurations before testing the Brownian path. Each determines two deterministic shrunken candidate balls. For every distinct spatial contact choose one assigned candidate ball to which it belongs. A contact shared by both simplices needs only one of the two tests for this upper bound. Choose disjoint time windows for the \(m\) distinct visits. All the fixed-ball tests have joint probability at most \(C\epsilon^{dm}\), again conditionally at the start of each window. The expected number of passing configurations is \(O(\epsilon)\), summable along dyadic scales. Any true coincidence would pass all sufficiently fine grid approximations in a fixed rational localization. Borel–Cantelli, followed by the countable union over overlap types, boxes and windows, proves the asserted distinctness of all positive critical radii.
