# General planar random-walk winding: the sharp mass and its occupation measure

## 1. Scope and statement

[Schapira and Young, *Windings of planar random walks and averaged Dehn function*, AIHP 47 (2011), 130–147, Theorem 1.1 and §5, pp. 131 and 146](https://www.numdam.org/article/AIHPB_2011__47_1_130_0.pdf#page=2) obtain $(2\pi)^{-1}n\log\log n$ for the mean total absolute winding of the unit square walk. [Section 5](https://www.numdam.org/article/AIHPB_2011__47_1_130_0.pdf#page=17) explicitly identifies the symmetry-dependent excursion argument as an obstacle to extension and discusses the triangular/honeycomb cases. The theorem below drops increment symmetries, allows unbounded increments, and identifies the locations of the winding mass. It is not a result about minimal **disc** filling and does not settle their separate $n\log n$ conjecture for the averaged/random Dehn functions.

Let $S_0=0$ and let $S_n$ have i.i.d. increments $\xi$ in $\mathbb R^2$ with $\mathbb E\xi=0$, positive definite covariance $\Sigma$ and $\mathbb E|\xi|^{2+\delta}<\infty$ for some $\delta>0$. No lattice, reflection or rotation assumption is made. Join $S_0,\dots,S_n,S_0$ by straight lines in order; let $w_n(z)$ be the winding index of this polygon, set to zero on it, and put $j_n(z)=w_n(\sqrt n\,z)$. Let $X_n$ be the linearly interpolated walk on $[0,1]$ in this same spatial scale, and write $\operatorname{Occ}(x)=\int_0^1\delta_{x(t)}\,dt$. With $a=\sqrt{\det\Sigma}/(2\pi)$, both signs satisfy
$$
 \mathbb E\left|\frac{1}{n}\int_{\mathbb R^2} w_n^\pm(z)\,dz-a\log\log n\right|\le C,\qquad
 \mathbb E\,d_{\rm BL}\left(\frac{j_n^\pm(z)\,dz}{\log\log n},\
                       a\operatorname{Occ}(X_n)\right)\longrightarrow0. \tag{1}
$$
Here $u^\pm=\max(\pm u,0)$ and $d_{\rm BL}$ is the dual metric over functions with sup norm and Lipschitz constant at most one. For absolute winding, sum the two regions/measures and replace $a$ by $2a$. In particular the unscaled expected absolute winding is $\frac{\sqrt{\det\Sigma}}{\pi}n\log\log n+O(n)$, and the two normalized positive measures converge jointly with $X_n$ to $(a\operatorname{Occ}(B),a\operatorname{Occ}(B))$ for covariance-$\Sigma$ Brownian motion $B$. The covariance of the unit square walk is $I/2$, recovering its known mean coefficient.

An orientation-preserving linear change by $\Sigma^{-1/2}$ preserves the index, changes area by its determinant, and changes the bounded-Lipschitz test class by a fixed factor. It therefore suffices below to assume $\Sigma=I$, identifying the plane with $\mathbb C$. Choose $p=2+\min(\delta,1)$, so $\mathbb E|\xi|^p<\infty$.

## 2. A symmetry-free quadratic angular bound

For a single straight segment from $w$ to $w+h$ missing 0, the continuously lifted change in angle is the principal argument $A(w,h)=\operatorname{Arg}(1+h/w)$, of absolute value at most $\pi$. Define it arbitrarily with this bound in the excluded cases. For fixed $n$, by Fubini, almost every center $z$ is almost surely off all the segments and this convention is immaterial. Put $b(w)=\mathbb E A(w,\xi)$ and $f(w)=(1+|w|)^{-p}$. Uniformly in $w$,
$$
 |b(w)|\le C f(w),\qquad \mathbb E |A(w,\xi)|^2\le C(1+|w|)^{-2}. \tag{2}
$$
For $|w|\ge1$, Taylor-expand on $|h|\le |w|/2$ as $\Im[h/w-h^2/(2w^2)]+O((|h|/|w|)^p)$; the cubic error is bounded by the stated power. The unconditional means of $h$ and $h^2$ are both zero, the latter by identity covariance. On the complement, each missing Taylor term, and the bounded principal angle, has expectation of magnitude $O(|w|^{-p})$: for $q=0,1,2$ and $u\ge1/2$, $u^q\le 2^{p-q}u^p$. For the second moment simply use $|A(w,h)|\le C |h|/|w|$ on the small-step event and the $|w|^{-2}$ tail bound on its complement. Boundedness treats $|w|<1$.

The open-walk angle $\Theta_n(z)=\sum_{i=0}^{n-1}A(S_i-z,\xi_{i+1})$ has martingale and predictable parts $M_n(z)$ and $D_n(z)=\sum_{i<n}b(S_i-z)$. In a deterministic disk of radius $R\ge2$, (2) and orthogonality give
$$
 \int_{|z|\le R}\mathbb E M_n(z)^2\,dz \le C n\log R.
$$
Indeed any disk of radius $R$ has integral $O(\log R)$ against the radially decreasing $(1+|z|)^{-2}$, by taking a centered disk (or splitting at distance $3R$). On the entire plane, nonnegative majorization and translation give
$$
 \int\mathbb E D_n(z)^2\,dz
 \le C\sum_{0\le i,k<n}\mathbb E (f*f)(S_i-S_k)\le C n\log(n+1). \tag{3}
$$
For the last inequality, $f*f\le C f$ by splitting according to which factor has argument of norm at least half the total displacement. Also $\sup_x\mathbb P(S_\ell\in B(x,1))\le C/(1+\ell)$. For completeness, bound the ball indicator by a translate of a nonnegative integrable product of two squared sinc functions, with a large constant and frequency scale small enough to be bounded away from zero on the unit ball. Its Fourier transform is bounded and supported in a small box where $|\mathbb E e^{it\cdot\xi}|\le e^{-c|t|^2}$ by the covariance expansion. Fourier inversion bounds its translated expectation by $C\int e^{-c\ell|t|^2}\,dt\le C/\ell$ for $\ell\ge1$. Cover by unit cubes and sum their summable upper bounds for $f$ to obtain $\mathbb E f(S_\ell)\le C/(1+\ell)$. This works equally for arbitrary atomic and nonlattice laws.

Closing the chord adds an angle of magnitude at most $\pi$. Since the closed angle is $2\pi w_n(z)$ with integer $w_n(z)$, one has $\pi|w_n(z)|\le |\Theta_n(z)|$ whenever $w_n(z)\ne0$, and the inequality is trivial otherwise. On the complement of the disk, writing $H_n=\max_{k\le n}|S_k|$, winding is supported in the convex hull of the vertices and everywhere bounded by $(n+1)/2$. Doob–Rosenthal gives $\mathbb E H_n^p\le C n^{p/2}$, so the outside contribution to the integrated winding square is at most $C n^2\mathbb E[H_n^2;H_n>R]\le C n^{2+p/2}R^{-(p-2)}$. Take $R=n^A$ with $A(p-2)>1+p/2$. Combining the disk estimates and changing variables proves
$$
 \mathbb E\int |w_n|^2\le C n\log(n+1),\qquad
 \mathbb E\int |j_n|^2\le C\log(n+1). \tag{4}
$$
In particular clipping either sign at $L_n=\lfloor\log n\rfloor$ loses at most $L_n^{-1}\mathbb E\int |j_n|^2=O(1)$ in expected area-integrated winding.

## 3. Coupling and transfer of the marked measure

[Bass–Rosen, *An almost sure invariance principle for the range of planar random walks*, Ann. Probab. 33 (2005), §3, Lemma 2, printed p. 1866](https://www.math.csi.cuny.edu/~rosen/76-asip-range.pdf#page=11) is an $L^2$ coupling for arbitrary centered vectors with identity covariance and $2<p<4$, with $L^2$ maximal error through step $n$ bounded by $C n^{2/p-2/p^2}$. Embed the coupled Gaussian increments into Brownian motion with independent Brownian bridges between integer times; their maximum gives additional $L^2$ error $O(\sqrt{\log(n+1)})$ before scaling. Thus we can couple $X_n$ with a standard Brownian path $\beta_n$ on $[0,1]$ so that $\|\sup_t |X_n(t)-\beta_n(t)|\|_2=O(n^{-\gamma})$ for some $\gamma>0$ (since $2/p-2/p^2<1/2$). Each $\beta_n$ is standard; no convergence of this sequence on one fixed space is needed.

Set $\varepsilon=n^{-\gamma/2}$; the probability of sup distance greater than $\varepsilon$ is $O(n^{-\gamma})$. On the good event, close both paths with their chords using the same parameter interval; the uniform distance stays at most $\varepsilon$. Linear homotopy then preserves winding at every point outside the $\varepsilon$-neighborhood of the closed Brownian path. The expected area of this neighborhood is $O(1/|\log\varepsilon|)$: upon first hitting $B(z,\varepsilon)$ by time 1, Brownian motion spends conditional expected time at least $c\varepsilon^2|\log\varepsilon|$ in $B(z,2\varepsilon)$ over its next unit interval, by integrating the Gaussian lower bound over times $\varepsilon^2\le s\le1$. Integrating total occupation up to time 2 over $z$ gives $8\pi\varepsilon^2$. The chord separately contributes at most $2\varepsilon|\beta_n(1)|+\pi\varepsilon^2$. In particular the Brownian path and chord have zero area, almost surely.

Write $j_{\beta_n}$ for the index of the closed Brownian path. Off the good event, both clipped signs are bounded by $L_n$ and supported in a disk of radius $\max(\sup |X_n|,\sup |\beta_n|)$, with uniformly bounded $p$th moment of this radius by Doob–Rosenthal and Brownian moments. Hölder gives an expected cost $O(L_n\,\mathbb P(\text{bad})^{1-2/p})=o(1)$. On the good event the expected cost is at most $C L_n/|\log\varepsilon|=O(1)$. Thus
$$
 \mathbb E\int\left|\min(j_n^\pm,L_n)-\min(j_{\beta_n}^\pm,L_n)\right|\,dz=O(1). \tag{5}
$$
With (4), we may replace $j_n^\pm$ itself on the left at the same $O(1)$ cost.

For a standard planar Brownian path $\beta$ run to time 1 and closed by its chord, put $D_k^\pm=\{j_\beta^\pm\ge k\}$. [Sauzedde, *Planar Brownian motion winds evenly along its trajectory*, ALEA 20 (2023), 1359–1366, Theorem 1.1 and Lemma 2.2](https://alea.impa.br/articles/v20/20-50.pdf#page=2) gives $2\pi k\,1_{D_k^+}dz\to \operatorname{Occ}(\beta)$ weakly almost surely, and, for fixed $0<\theta<1/2$, $\|2\pi k|D_k^+|-1\|_2\le C_\theta k^{-\theta}$ by integrating its polynomial tail with exponent $>2$. Brownian reflection gives the negative-sign versions jointly. Since $\min(j_\beta^\pm,L)=\sum_{k\le L}1_{D_k^\pm}$, the mass of the clipped Brownian sign differs in $L^1$ from $(2\pi)^{-1}\sum_{k\le L}k^{-1}$ by at most $C\sum_{k\ge1} k^{-1-\theta}<\infty$. The same logarithmic averaging gives weak convergence of the measures divided by $\log L$ to $(2\pi)^{-1}\operatorname{Occ}(\beta)$ almost surely. It also gives convergence in expected bounded-Lipschitz metric: the normalized masses are uniformly $L^2$ by the same estimate, hence dominate the distances in a uniformly integrable manner. Use this for each Brownian marginal $\beta_n$. Finally, $d_{\rm BL}(\operatorname{Occ}(X_n),\operatorname{Occ}(\beta_n))\le\sup_t|X_n(t)-\beta_n(t)|$ and $\log L_n=\log\log n+o(1)$. Equations (4)–(5) give both statements of (1). Joint weak convergence follows by functional invariance and continuity of the occupation map.

## 4. Lattice bridge consequence

For a lattice law above, suppose its lattice local limit theorem holds with the actual reachable time/space classes: $\sup_v\mathbb P(S_k=v)\le C/k$ and $\inf \{ n\,\mathbb P(S_n=y): |y|\le M\sqrt n,\ \mathbb P(S_n=y)>0\}\ge c_M>0$ for large $n$. In particular this covers a strongly aperiodic full-rank lattice law and the usual time parity of the square walk. Let $y_n$ be reachable, $|y_n|\le M\sqrt n$. Under the law conditional on $S_n=y_n$, the second convergence of (1) holds, uniformly for these endpoints. In particular both conditional mass coefficients follow in $L^1$ at the normalized scale, without an asserted $O(n)$ error. If $y_n/\sqrt n\to u$, the joint limiting path is the covariance-$\Sigma$ Brownian bridge from 0 to $u$. This gives the leading coefficient and profile, beyond the bridge order discussed in Schapira–Young §5 and [Young's 2013 explanation](https://mathoverflow.net/questions/130532/area-of-a-brownian-bridge-on-the-plane).

Fix $0<\eta<1/2$ and $m=\lfloor(1-\eta)n\rfloor$. The bridge prefix through $m$ has density $\mathbb P(S_{n-m}=y_n-S_m)/\mathbb P(S_n=y_n)\le C_M/\eta$ relative to the ordinary walk. Under rescaling by $\sqrt n$ in place of $\sqrt m$, the prefix measures in (1) gain factor $m/n$ and a deterministic dilation of the base space. Since $\log\log m/\log\log n\to1$, (1) transfers on the bridge to this prefix with target $a\int_0^{m/n}\delta_{X_n(t)}\,dt$. The reversed suffix through $n-m$, shifted to start at zero, has density bounded by $C_M n/m\le2C_M$ relative to the walk with increments distributed as $-\xi$, by the same ratio. Its expected absolute winding divided by $n\log\log n$ is at most $C_M\eta+o(1)$ by (1).

Off the chords, full winding is the sum of the chord-closed prefix, chord-closed forward suffix, and the signed index of the triangle with vertices $0,S_m,y_n$ (cancel the segment terms). The triangle's area has expectation $O_{\eta,M}(n)$ under the prefix density bound and $\mathbb E|S_m|=O(\sqrt n)$. The absolute error of either positive part or negative part upon discarding the suffix and triangle is pointwise at most their combined absolute windings. Their normalized expected bounded-Lipschitz cost is therefore at most $C_M\eta+o(1)$ for fixed $\eta$. The missing occupation has mass $\eta+o(1)$. Let $n\to\infty$ then $\eta\downarrow0$. The usual bridge invariance argument here needs no strong coupling: the local limit theorem in the accessible classes gives limiting finite-dimensional densities by the Markov product formula, and tightness follows on each half from the bounded prefix and reversed-suffix densities and ordinary functional invariance. This gives the joint limit.

## 5. What the argument does and does not use

The high-winding upper bound is not a fixed-center limit theorem (such as Bélisle's): the key uniform integrated bound is (4), via cancellation of the first **two** angular Taylor terms after whitening. Without the second cancellation the far drift need not be integrable in the plane. Nor does an invariance principle alone bound the discarded high-index mass. The Brownian weak winding-occupation theorem is an input credited above; it is not claimed new. The conclusions neither assume finite winding mass of the uncut Brownian loop nor give a pointwise convergence of winding at any fixed center. They leave the borderline finite-second-moment-only question, non-i.i.d. walks, and the Schapira–Young disc-filling conjecture open.

## Earlier winding laws and exact scope

The original winding work states the mean laws for both square and triangular lattices; neither mean law is claimed here as new. Sauzedde (2023) also proves the related Brownian occupation result. The present extension concerns general increments and the winding profile and bridge refinements.
