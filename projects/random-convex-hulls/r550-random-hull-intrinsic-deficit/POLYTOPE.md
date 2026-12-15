# Independent non-Gaussian limits for the lower intrinsic volumes of random hulls in a polytope

Research draft.

## 1. Statement and antecedents

Let $K$ be any fixed full-dimensional polytope in $\mathbb R^d$, $d\ge2$. Let $g$ be a continuous, strictly positive probability density on $K$ with respect to $d$-dimensional volume. Let $P_n$ be the convex hull of $n$ iid observations with this density or of a Poisson process of intensity $n g(x)\,dx$ in $K$. Put $V_j(\varnothing)=0$.

**Theorem.** There are mutually independent, almost surely strictly positive, nondegenerate variables $Z_1,\ldots,Z_{d-1}$ such that in either model,
$$
 \left(n^{1/(d-j+1)}\{V_j(K)-V_j(P_n)\}\right)_{1\le j<d}
       \ \Longrightarrow\ (Z_j)_{1\le j<d},
 \tag{1}
$$
with convergence of all joint moments. The same limit works in both models. For $r=d-j+1$ there are constants $c,C>0$, depending on $K,g$, with
$$
               e^{-C t^r}\le\mathbb P(Z_j>t)\le C e^{-c t^r}
                           \qquad(t\ge1).
 \tag{2}
$$
In particular the mean deficits and variances have asymptotic equivalents with respective positive constants $\mathbb EZ_j$ and $\operatorname{Var}Z_j$ at powers $n^{-1/r}$ and $n^{-2/r}$. The constants and full laws are specified by (4)–(5) below. The statement does not include ordinary $d$-volume.

For uniform sampling, [Bárány (1989), Theorem 4, p. 674](https://www.renyi.hu/~barany/cikkek/34.pdf#page=4) gives the fixed-polytope mean **order** for all these indices, and records the sharper mean equivalent for $j=1$ of Buchta and Schneider. The symbol in Theorem 4 is a two-sided comparison with implied constants, not an equivalence with constant one. For $d=2$, the uniform polygon perimeter law already has precisely the vertex-process antecedent in [Bräker–Hsing (1998), §§3–4, Theorems 2 and 4–5](https://link.springer.com/content/pdf/10.1007/s004400050176.pdf#page=11); see also [Khamdamov–Chay–Sharipova (2022)](https://www.mathnet.ru/php/archive.phtml?jrnid=vtgu&option_lang=eng&paperid=948&wshow=paper) for a Poisson model. No new planar uniform perimeter law is claimed. Here **positive-dimensional** faces also give limit processes. The result of interest is the full joint law for arbitrary polytopes, including independence across different face dimensions, not the use of a Poisson process at a vertex.

## 2. The limit variables

By translation put $0\in\operatorname{int} K$. For a face $F$ of dimension $j-1$, put
$$
  U_F=\operatorname{lin}(F-F),\qquad r=d-j+1,\qquad s=s_{n,F}=n^{1/r}.
$$
Let $N_F\subset U_F^\perp$ be its outer normal cone, and let
$$
        C_F=\{w\in U_F^\perp:\langle\theta,w\rangle\le0
                                      \text{ for all }\theta\in N_F\}.
$$
Equivalently, use just the facet normals incident to $F$. This is the full-dimensional inward tangent cone in the $r$ normal coordinates. For a unit $\theta\in\operatorname{relint}N_F$ we have
$$
                    -\langle\theta,w\rangle\ge c_\theta |w|
                              \quad(w\in C_F),\qquad c_\theta>0 .
 \tag{3}
$$
Indeed a small ball about $\theta$ within $U_F^\perp$ lies in $N_F$.

Independently for all faces with dimensions from $0$ through $d-2$, take Poisson processes $\Pi_F$ on $F\times C_F$ with intensity $g(z)\,dz\,dw$. Here and below $dz$ is $(j-1)$-volume on $F$, counting measure at a vertex. For $z\in\operatorname{relint} F$ define
$$
 \mathcal H_F(\theta,z)=\inf\left\{\sum_i b_i(-\langle\theta,w_i\rangle):
   \ (z_i,w_i)\in\Pi_F,\quad b_i\ge0,\quad
   \sum_i b_i=1,\quad \sum_i b_i z_i=z\right\}.
 \tag{4}
$$
Only finite convex combinations are used. This is the lower convex envelope of the indicated heights over the face. It is measurable, for instance by restricting first to $|w|\le M$ for integer $M$, using the finite-dimensional linear program there with value $+\infty$ if infeasible, and taking the decreasing limit. For each fixed interior $z$, almost surely one can choose finitely many process points whose first coordinates enclose $z$ in their relative interior in $\operatorname{aff} F$: use small neighborhoods of the vertices of a simplex surrounding $z$, each having infinite intensity when the normal coordinate ranges over $C_F$. At a vertex take just one point. This proves finiteness. There is almost surely a positive minimum of $|w|$ over all the points of the process, so the value is strictly positive by (3).

Write $\pi_E$ for orthogonal projection to a $j$-plane $E$, $dE$ for Haar probability on that Grassmannian, $\kappa_i$ for unit-ball volume in dimension $i$, and $c_{d,j}=\binom dj\kappa_d/(\kappa_j\kappa_{d-j})$. Use those $E$ for which $\pi_E|_{U_F}$ is injective and $E\cap U_F^\perp$ contains a unit vector $\theta_E$ in $\operatorname{relint}N_F$; this is an open set $\mathcal E_F$. The intersection is then a line and the chosen vector is unique. Write $J_F(E)$ for the $(j-1)$-Jacobian of $\pi_E|_{U_F}$, with value $1$ in dimension zero. The limit variable is
$$
     Z_j=c_{d,j}\sum_{\dim F=j-1}
        \int_{\mathcal E_F} J_F(E)\int_F
                   \mathcal H_F(\theta_E,z)\,dz\,dE .
 \tag{5}
$$
The process is the **same** for all planes in each face integral. For almost every $E$, the facets of $Q_E=\pi_E K$ are exactly the $\pi_E F$ occurring here. In fact for each face $G$ the rank of its projected direction space is $\min(j,\dim G)$ almost surely, by the full rank of the corresponding minor for a generic plane. Every facet of $Q_E$ is the projection of the exposed face of $K$ in its normal, which by this rank property must have dimension $j-1$. Conversely the conditions defining $\mathcal E_F$ make $\pi_E F$ a facet. Also $\mathcal E_F$ is nonempty: take $E=U_F+\mathbb R\theta$ for $\theta$ as in (3).

## 3. Joint local processes, including nested faces

For a sample point $x$, let $z_F(x)$ denote its orthogonal projection to $\operatorname{aff}F$ and form the coordinate pair
$$
                 (z,w)=(z_F(x),s_{n,F}(x-z_F(x))).
$$
Here $z$ need not lie in $F$ at finite $n$, but $w\in C_F$ always, by the incident facet inequalities. The images of all samples, restricted to $|w|\le M$ for fixed $M$, converge jointly in total variation to the indicated independent Poisson windows, across all faces of all dimensions being used.

First, in each window the scaled mean measure has density
$$
                   g(z+w/s)\mathbf1_{\{z+w/s\in K\}}
 \tag{6}
$$
in the affine and perpendicular coordinates, since $s^r=n$ (interpret the expression as zero off $K$). For $z\in\operatorname{relint}F$ the nonincident facet inequalities hold eventually and the incident ones reduce to $w\in C_F$. For $z$ outside $F$ in its affine hull, $z\notin K$, and membership fails eventually. The relative boundary of $F$ is negligible. Since the tangential coordinate ranges in a fixed compact set and $g$ is bounded, dominated convergence gives convergence of the densities in $L^1$.

Second, if $F\ne G$, take $F$ to have the **larger or equal** dimension and integrate in its coordinates. For almost every $z\in F$, $z\notin\operatorname{aff}G$: if dimensions agree, coincident affine hulls would imply $F=G$ by intersecting with $K$, and otherwise the lower-dimensional affine space is null on $F$. Thus for almost every $z$ contributing to (6), and bounded $w$,
$$
          \operatorname{dist}(z+w/s_{n,F},\operatorname{aff}G)
                                  > M/s_{n,G}
$$
eventually. The mean number in both windows is therefore $o(1)$ by the same domination. This includes $G\subsetneq F$; no comparison assuming equal scales is made.

Remove the window intersections at total error probability $o(1)$. The remaining windows in physical space are disjoint, with the same $L^1$ intensity limits. For the Poisson model independence and convergence in total variation follow, for instance by coupling using the common part of each pair of intensity measures. For fixed sample size the counts in the finitely many disjoint windows are multinomial with cell probabilities asymptotic to the corresponding limiting masses divided by $n$; their joint mass functions converge pointwise to independent Poisson counts, hence in total variation. Conditional on the counts, positions are independent with the respective normalized restricted densities, which converge in total variation by (6). Truncating the tight counts proves the assertion.

Consequently there are windows $M_n\to\infty$ sufficiently slowly and a coupling with a **single** family $(\Pi_F)_F$ such that with probability tending to one all the finite-sample image windows of radius $M_n$ coincide exactly with the corresponding Poisson windows. Choose the radii by diagonalization over integer $M$, use maximal couplings for the restrictions, and conditionally extend to the full finite-sample configurations. All configuration spaces involved are standard Borel. Also $P_n\to K$ in Hausdorff distance in probability, since every fixed neighborhood in $K$ of every vertex has positive sampling probability, treating an empty sample as a failure. From any subsequence we may therefore take a further subsequence along which both eventual window equality and Hausdorff convergence hold almost surely.

## 4. The ray calculation and the remote points

For each $F$ fix $E\in\mathcal E_F$, $z\in\operatorname{relint}F$, and write
$$
          y=\pi_E z,\qquad \theta=\theta_E,\qquad h=h_K(\theta)>0.
$$
Write $\rho_n(E,z)$ for the largest $\rho\in[0,1]$ such that $\rho y\in\pi_E P_n$, with zero if none. We show in the above coupling
$$
                        s h (1-\rho_n(E,z))
                       \ \longrightarrow\ \mathcal H_F(\theta,z)
                             \quad\text{in probability}.
 \tag{7}
$$
Use the almost sure subsequence reduction from §3. In particular $0\in P_n$ eventually, since the support functions converge uniformly and $K$ contains a ball about zero.

There is a unique linear map $A:E\to U_F$ that takes $\pi_E v$ to $v$ for $v\in U_F$ and takes $y$ to zero: $\pi_E U_F=\theta^\perp\cap E$, whereas $\theta\cdot y=h>0$. A finite-sample point in §3 coordinates satisfies
$$
           A\pi_E x=z_F(x)-z+s^{-1}A\pi_E w,\qquad
           \theta\cdot x=h-s^{-1}t,\quad t=-\theta\cdot w .
$$
Thus a convex combination projects to the **line** through $y$ exactly when its corresponding combination of the first expressions vanishes. The projected scalar on that line is then $1-\sum_i b_i t_i/(sh)$. As the origin belongs to the hull, the largest scalar is nonnegative, so the left side of (7) is exactly the minimum of $\sum_i b_i t_i$ under this perturbed balancing condition.

For an upper bound choose a finite combination in (4) of cost at most $\mathcal H_F(\theta,z)+\varepsilon$. All its points occur in the sample window for large $n$, and its balancing error is $O(1/s)$. Choose also a fixed finite collection of anchor points of $\Pi_F$ whose first coordinates enclose $z$ with interior margin. Their perturbed balancing vectors still contain a ball about zero in their convex hull for large $n$. The error can be corrected by mixing in an $O(1/s)$ fraction of an anchor combination, at cost $o(1)$. For a vertex the balancing space is zero and no correction is needed.

For the lower bound let $b\in U_F$ be a subgradient at $z$ of the convex function $\mathcal H_F(\theta,\cdot)$ on the relative interior of $F$. Almost surely it is finite there simultaneously: the first coordinates of the Poisson points are dense in $F$ by a countable base, giving enclosing simplices at every interior point. A finite convex function has a supporting affine functional at each interior point. All process points have first coordinate in $\operatorname{relint}F$ almost surely, so
$$
                     t_i\ge \mathcal H_F(\theta,z)+b\cdot(z_i-z).
$$
This applies to the finite sample inside the coupled window. It holds **also outside** that window for all sufficiently large $n$: $t_i\ge c_\theta M_n$ by (3), whereas $z_i=z_F(x_i)$ stays in a fixed compact set. Average the inequality in a feasible combination. The perturbed balance and (3) give
$$
           \sum_i b_i t_i
              \ge\mathcal H_F(\theta,z)
                      -\frac{|b|\|A\|}{s c_\theta}\sum_i b_i t_i .
$$
This proves the lower bound; $b=0$ suffices at a vertex. We have proved (7).

## 5. Global domination and convergence of all moments

For $z\in\operatorname{relint} F$ let $m_F(z)$ be the $(j-1)$-volume of $(F-z)\cap(z-F)$, interpreted as one at a vertex. For every $r\ge2$,
$$
                         \int_F m_F(z)^{-1/r}\,dz<\infty .
 \tag{8}
$$
Indeed triangulate $F$. In a simplex the symmetric volume is bounded below by a constant times the product of the barycentric coordinates. To see this, eliminate a largest barycentric coordinate and vary each other coordinate independently in both signs by at most its value divided by $2j$, compensating in the largest one. All barycentric coordinates remain nonnegative. The product to power $-1/r$ is integrable since $1/r<1$. This proves (8) on the polytope by inclusion.

Use the radial deficit integrand
$$
           Y_{n,F}(E,z)=s\int_0^1
             \mathbf1_{\{(1-v)y\notin\pi_E P_n\}}(1-v)^{j-1}\,dv .
$$
On $0\in P_n$ this equals $s(1-\rho_n^j)/j$; by (7) it converges in probability to $\mathcal H_F(\theta_E,z)/h_K(\theta_E)$. For every real $p\ge1$ we have the uniform estimate
$$
              \|Y_{n,F}(E,z)\|_p
                      \le C\,p^{1/r} m_F(z)^{-1/r}
 \tag{9}
$$
with $C$ depending on $K,g$ but not $n,E,z,p$.

Here is the proof. For $0<v\le1/2$ the point $(1-v)z$ is the center of a full-dimensional symmetric body contained in $K$, namely
$$
       (1-v)\big[z+((F-z)\cap(z-F))\big]+v B_{U_F^\perp}(0,\varepsilon),
$$
where $B^d(0,\varepsilon)\subset K$. Its volume is at least $c_K v^r m_F(z)$ by the orthogonal product. A symmetric body of volume $a$ in $K$ has its center missed by the full sample hull with probability at most $C\exp(-c n a)$. Indeed normalize a central John ellipsoid to the unit ball, take small fixed balls surrounding the vertices of an interior simplex strictly enclosing zero, and use a union bound for an empty ball. Each has original sampling probability $\gtrsim_{K,g}a$ by positivity and continuity of $g$. The projected event in the integrand implies this full-space miss. For $v\ge1/2$ there is a ball of fixed positive radius centered at $(1-v)z$ in $K$, giving the bound $C e^{-cn}$. Thus Minkowski bounds the norm by
$$
                C s\left(\int_0^{1/2}
                     e^{-c n v^r m_F(z)/p}\,dv+e^{-c n/p}\right)
                  \lesssim p^{1/r}m_F(z)^{-1/r}.
$$
This proves (9). In particular for fixed $E,z$, the convergence in probability of $Y_{n,F}$ holds in every finite $L^p$ by the same bound with a higher power.

For almost every $E$ partition $Q_E$ into the pyramids from zero over its facets. Parameterizing one such pyramid by $(v,z)\mapsto(1-v)\pi_E z$ gives Jacobian $h_K(\theta_E)J_F(E)(1-v)^{j-1}$. Hence the Cauchy–Kubota formula gives the exact identity
$$
 s\{V_j(K)-V_j(P_n)\}=c_{d,j}\sum_{\dim F=j-1}
       \int_{\mathcal E_F} h_K(\theta_E)J_F(E)
                         \int_F Y_{n,F}(E,z)\,dz\,dE .
$$
The factors $h_K$ and $J_F$ are bounded. Apply Minkowski to the difference from (5), and dominated convergence to the pointwise $L^p$ errors using (8)–(9), also valid as an upper bound for the limit by Fatou. This proves convergence in $L^p$ in the coupling for each $p\ge1$ and each of the finitely many indices, hence joint convergence of laws and moments. Independence follows from §3 because (5) for each $j$ uses only the processes assigned to faces of dimension $j-1$.

## 6. Nondegeneracy and tail order

The variables in (5) are strictly positive almost surely by (3), the positive minimum of $|w|$, and the existence of open sets $\mathcal E_F$. The bound $\|Z_j\|_p\lesssim p^{1/r}$ follows from (8)–(9) and yields the upper estimate in (2) by Markov's inequality with $p$ of order $t^r$. For a lower estimate fix just one face $F$ and a positive-measure compact patch inside $\mathcal E_F$. By continuity and compactness $c_{\theta_E}$ in (3) and $J_F(E)$ are bounded below there. If $\Pi_F$ has no point with $|w|\le C_0 t$, formula (4) is at least $c C_0 t$ throughout that patch and the relative interior of $F$. For $C_0$ large this implies $Z_j>t$. The probability of the void is $\exp(-C t^r)$ by homogeneity of $C_F$. The variables are therefore nondegenerate with unbounded upper support, and cannot be Gaussian. This completes the proof.
