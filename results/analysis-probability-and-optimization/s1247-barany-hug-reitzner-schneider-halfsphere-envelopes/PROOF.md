# Exact almost-sure Hausdorff envelopes for random halfsphere hulls

[Bárány–Hug–Reitzner–Schneider, *Random points in halfspheres* (2016), Theorems 8.4–8.7](https://arxiv.org/pdf/1505.04672#page=16) give unmatched almost-sure upper and lower bounds for the spherical Hausdorff error, distinguishing nested samples from independent rows. The [2016 Oberwolfach report](https://publications.mfo.de/bitstream/handle/mfo/3515/OWR_2016_11.pdf?isAllowed=y&sequence=1#page=41) explicitly points out the open gap. We determine both upper-envelope constants and complete lower-envelope integral tests. The one-row zero-cell distribution is a corollary of the scaled gnomonic hull theorem of [Kabluchko–Marynych–Temesvari–Thäle (2019), Theorem 2.1](https://arxiv.org/abs/1801.08008); it is not claimed as the new envelope result.

Let \(P_n\subset H\) be the spherical convex hull of \(n\) uniform points in a closed hemisphere \(H\subset\mathbb S^d,\ d\ge2\), and \(D_n=d_{\rm H,sph}(P_n,H)\). In the **nested** iid model and the **independent-row** model, respectively,
\[
   \limsup_{n\to\infty}\frac{n D_n}{\log\log n}=\pi\quad\text{a.s.},
 \qquad
   \limsup_{n\to\infty}\frac{n D_n}{\log n}=\pi\quad\text{a.s.}        \tag{1}
\]
For a deterministic sequence \(a_n\downarrow0\), the nested model has \(D_n\le a_n\) infinitely often with probability one exactly when
\[
                        \sum_{j\ge1}\min\{1,(2^j a_{2^j})^{d+1}\}
                                     =\infty.                     \tag{2}
\]
Otherwise that probability is zero. In independent rows the corresponding criterion is \(\sum_n\min\{1,(n a_n)^{d+1}\}=\infty\), and monotonicity of \(a_n\) is unnecessary if \(a_n\to0\). In particular the lower log exponents are
\[
  \liminf_n\frac{\log(nD_n)}{\log\log n}=-\frac1{d+1}
       \quad\text{(nested)},\qquad
  \liminf_n\frac{\log(nD_n)}{\log n}=-\frac1{d+1}
       \quad\text{(independent rows)},\quad\text{a.s.}               \tag{3}
\]

## 1. Spherical error and empty lunes

Take the pole of \(H\) to be \(e\), and write a point as \((\sqrt{1-s^2}\,U,s)\), where \(s\in[0,1]\), \(U\in\mathbb S^{d-1}\), and define \(T=s/\sqrt{1-s^2}\). The variables \(U,T\) are independent; \(U\) is uniform and \(T\) has density continuous and positive at zero, with value \(\lambda_d=2|\mathbb S^{d-1}|/|\mathbb S^d|\). The gnomonic point is \(U/T\).

For \(0<\delta<\pi/2\), \(D_n\le\delta\) is equivalent to containment of the spherical cap of radius \(\pi/2-\delta\) centered at \(e\), or equivalently to containment of \((\cot\delta)B^d\) in the gnomonic point hull. The cap inclusion implies the distance bound along meridians. Conversely, if the cap fails to lie in the spherical hull, a great halfspace containing the hull excludes a point of the cap. Write its inward unit normal as \(a\). If \(a\cdot e\ge0\), it makes angle greater than \(\delta\) with \(e\), and the equatorial direction opposite its tangential component has distance from the halfspace equal to that angle. If \(a\cdot e<0\), then \(-a\in H\) is at distance \(\pi/2\) from the halfspace. Thus in either case the Hausdorff bound fails. Gnomonic projection of the cap is the stated Euclidean ball. This argument also handles hulls not containing the pole.

The direction \(u\in\mathbb S^{d-1}\) is inadequately supported at error level \(\delta\) when the lune
\[
                   W(u,\delta)=\{T<(\tan\delta)\langle U,u\rangle_+\}
\]
is empty. More precisely \(D_n>\delta\) implies a direction with an empty such lune, and emptiness for one fixed direction implies \(D_n>\delta\) almost surely (equalities have probability zero in a fixed direction). Its uniform hemisphere mass is \(\delta/\pi\): the angle of the projection of a uniform sphere point onto the plane of \(e,u\) is uniform, and the lune cuts an angular interval of length \(\delta\) out of the half-circle of length \(\pi\). For any fixed \(\varepsilon>0\), a finite angular net of sufficiently small mesh \(\eta\) gives the upper estimate
\[
 (1-\delta/\pi)^n\ \le\ \mathbb P(D_n>\delta)\
       \le C_\varepsilon e^{-n(1/\pi-\varepsilon)\delta}
                    \quad(0<\delta\le\delta_\varepsilon).         \tag{4}
\]
Indeed for a net point \(u'\) within \(\eta\) of \(u\) the trimmed lune \(T<(\tan\delta)(\langle U,u'\rangle-\eta)_+\) is contained in the original one, and loses mass at most \(C\eta\delta\) from the untrimmed lune of \(u'\) by boundedness of the density near zero. Take \(\eta\) small and union bound. This accounts for a continuum of directions with a **fixed** net after trimming, even when \(n\delta\to\infty\) slowly.

## 2. Small-error thresholds and the minimum number of points

Put \(t=\tan\delta\). The polar of the gnomonic hull is the intersection of \(\{y:U_i\cdot y\le T_i\}\), and it is contained in \(t B^d\) exactly on the containment event in §1. Only the points with \(T_i\le t\) can be needed to decide this: if their halfspaces allow any point outside \(tB^d\), by convexity along its radial segment they allow one just outside \(tB^d\) of norm less than the smallest remaining \(T_i>t\), and all other inequalities hold there. If there are no remaining points the statement is immediate.

A bounded intersection needs at least \(d+1\) of these near points, since at most \(d\) normals cannot positively span the whole space and then some ray satisfies all their inequalities. Conversely choose disjoint small angular neighborhoods of the \(d+1\) regular-simplex normals, where their positive-spanning margin is uniformly bounded below. One point in each neighborhood with \(T\le c_d t\) for a sufficiently small constant \(c_d>0\) makes the intersection lie in \(t B^d\). Splitting the observations into \(d+1\) disjoint index groups gives an independent chance at each prescribed marker. Together with the factorial-moment upper bound on the number of near points, this proves for sufficiently small \(\delta\) and \(n\) large
\[
        c\min(1,(n\delta)^{d+1})
       \le \mathbb P(D_n\le\delta)
       \le C\min(1,(n\delta)^{d+1}).                                \tag{5}
\]
The lower witness requires only the specified subset of observations, irrespective of any others.

There is also a precise small-tail coefficient. If \(n\to\infty\), \(\delta\to0\), and \(n\delta\to0\), the event with more than \(d+1\) near points has probability \(O((n\delta)^{d+2})\). Given exactly \(d+1\) near points, their directions are iid uniform and \(T_i/t\) tend in total variation to iid uniform on \([0,1]\). Thus
\[
             \mathbb P(D_n\le\delta)
               \sim C_d(n\delta)^{d+1},\qquad
 C_d=\frac{\lambda_d^{\,d+1}}{(d+1)!}
       \mathbb P\!\left[\bigcap_{i=1}^{d+1}
            \{y:U_i\cdot y\le S_i\}\subset B^d\right]\in(0,\infty),  \tag{6}
\]
where the \(S_i\)'s are iid uniform in \([0,1]\) and independent of the uniform directions. The positive simplex witness proves strict positivity without any general-position restriction on this probability.

## 3. Almost-sure upper envelopes

For independent rows put \(\delta=c\log n/n\) in (4). If \(c>\pi\), choose the trim so the probabilities are summable. If \(c<\pi\), the fixed-direction lune probabilities are at least \(n^{-c/\pi+o(1)}\), with divergent sum, and row independence gives infinitely many hits of the upper threshold. Countable choices of \(c\) give the row result in (1).

For nested observations apply the upper bound in (4) at \(n_j=\lfloor q^j\rfloor\), any fixed \(q>1\), with \(\delta=c\log\log n_j/n_j\). For \(c>\pi\) the probabilities are summable in \(j\) after sufficiently small trimming. Monotonicity of \(D_n\) in a nested sample bounds the intervening normalized errors by the endpoint bound times \(q+o(1)\). Take countable \(q\downarrow1\) and \(c\downarrow\pi\).

For the reverse inequality choose a fixed \(u\), put \(n_j=\lceil(j!)^a\rceil\) with \(a>1\), and test \(W(u,\delta_j)\) at \(\delta_j=c\log\log n_j/n_j,\ c<\pi\). With probability one, eventually no observation among the first \(n_{j-1}\) is in this lune: their chance to hit it is at most \(n_{j-1}\delta_j/\pi=O(j^{-a}\log j)\). The events that the **new** block \((n_{j-1},n_j]\) misses the lune are independent and have probabilities \((1-\delta_j/\pi)^{n_j-n_{j-1}}=(\log n_j)^{-c/\pi+o(1)}\), whose sum diverges since \(\log n_j\asymp j\log j\). Hence infinitely many whole nested samples miss the lune, giving the other half of (1). All boundary equalities at these countably many tested directions and levels may be discarded simultaneously.

## 4. Lower envelopes and the one-row law

For independent rows, both alternatives of Borel–Cantelli with (5) prove the stated series test. In the nested model, if \(D_n\le a_n\) in \([2^j,2^{j+1}]\), then \(D_{2^{j+1}}\le a_{2^j}\), by the two monotonicities. By (5) this has probability at most a constant times \(\min(1,(2^j a_{2^j})^{d+1})\), proving the convergence half of (2). For divergence, run the sufficient simplex-direction witness of §2 on the independent blocks \((2^{j-1},2^j]\) alone at threshold \(a_{2^j}\). Its probability is bounded below by the same series term times a positive constant, and a successful block forces the full-sample event no matter the other observations. This proves (2). Choosing power thresholds in these tests gives (3), and also gives the critical-series distinction at the iterated-log boundary.

Finally, the point process of \((U_i,nT_i)\) converges locally to a Poisson process of intensity \(\lambda_d\,d t\,d\sigma(U)\), where \(\sigma\) is uniform probability on \(\mathbb S^{d-1}\). Its halfspaces \(\{y:U_i\cdot y\le t_i\}\) define the isotropic Poisson hyperplane zero cell at this normalization. Its centered circumradius is the limit in law of \(nD_n\). This follows from the convex-hull limit cited above and the polar relation, or directly from bounded-window point process convergence: finitely many suitable simplex-direction marks give boundedness with probability tending to one as their allowed heights grow, and after bounding the cell all higher marks are irrelevant. The continuous positive offsets give continuity of the finite intersection there; on bounded windows one can also use binomial-to-Poisson total variation and couple the densities. Since \(\tan D_n\sim D_n\) on this scale, the metric agrees. From (4), monotonicity of tails and \(D_n\le\pi\), \(nD_n\) has a uniform exponential upper bound in its tail, so all fixed positive moments converge too. Formula (6) is the corresponding small-radius power for the zero cell, with the same coefficient by its near-mark Poisson count. The pathwise results (1)–(3) do not follow from this single-row weak convergence.
