# Covariance limits and normal fluctuations for block-beta random polytopes

Take independent blocks $x_i\in B^{d_i}$ with densities $c_i(1-|x_i|^2)^{\beta_i}$, $1\le i\le m$, with $d_i\ge1$, $\sum d_i=d\ge2$ and **arbitrary real $\beta_i>-1$**. Write $\mu$ for their product law. Take the convex hull of $n$ independent samples, or of a Poisson sample with mean $n$. Let $\mathbf f$ be the vector of the numbers of faces in dimensions $0,\ldots,d-1$, with zero for the empty hull. Define
$$
s_i=(d_i+1)/2+\beta_i,\qquad
\alpha_i=(d_i-1)/(2s_i),\qquad \alpha=\max_i\alpha_i,\qquad
S=\{i:\alpha_i=\alpha\},\quad h=|S|,\quad
M=n^\alpha(\log n)^{h-1}.
$$
Thus $\alpha<1$, $M=o(n)$ and $M\to\infty$ (if $\alpha=0$, all blocks are one-dimensional and $h=d$).

**Theorem.** There is a common matrix $V$ for the two sampling models such that
$$
\frac{\operatorname{Cov}(\mathbf f)}M\longrightarrow V,\qquad
\frac{\mathbf f-\mathbb E\mathbf f}{\sqrt M}\ \Rightarrow\ N(0,V).
\tag{1}
$$
The limiting covariance has rank $\lfloor d/2\rfloor$, with strictly positive diagonal. For each fixed linear combination $F$ with positive limiting variance, and $\Phi$ the standard normal cdf,
$$
\sup_x\left|\Pr\left\{\frac{F-\mathbb EF}{\sqrt{\operatorname{Var}F}}\le x\right\}-\Phi(x)\right|
 = O(M^{-\gamma}),\qquad
\gamma=\frac{(1-\alpha)\min(1,\min_i(1+\beta_i))}{2400(d+1)}.
\tag{2}
$$
The exponent is not optimized. The constant $V$ is given by an absolutely convergent local covariance integral in §3. In particular this gives the variance equivalent and quantitative CLT asked in [Besau–Gusakova–Thäle, Open Problem 5.6](https://arxiv.org/pdf/2411.19163#page=35), not an assertion of an optimal rate. The proof is independent of the mean formulas.

## 1. Continuous local facet scores for the whole face vector

Except on an event of probability $O(e^{-cn})$ the origin lies in the interior: require an occupied small ball about each vertex of a fixed interior simplex surrounding it. Almost surely all relevant point tuples are in general position. On this event the positive cones on facets form a complete simplicial fan. Write $B_F$ for a matrix whose columns are the vertices of a facet $F$. For a standard Gaussian vector $g$, let $N_F(g)$ count the negative coordinates of $B_F^{-1}g$. Then the weight
$$
w_{k-1}(F)=\mathbb E_g\binom{d-N_F(g)}{k-N_F(g)}
\qquad (1\le k\le d)
\tag{3}
$$
counts $f_{k-1}$ upon summing over facets; binomials outside their natural ranges are zero. Indeed perturb a point in the relative interior of each $k$-dimensional face cone by an infinitesimal positive multiple of a generic $g$. It enters exactly one maximal cone. For any containing cone, it enters it iff the selected $k$-subset of rays contains every negative coordinate of $g$ in that basis. This proves the identity, including $k=0$ if we count one zero cone. The weights are bounded, invariant under rotation and depend on a single facet only.

Even without the origin condition, define the auxiliary sum over unordered $d$-tuples and the two orientations of their plane, counting an orientation if the open cap is empty of all other points. Use the same weights (3). Its difference from the face vector has exponentially small $L^2$ norm by polynomial bounds in the sample size, also for the Poisson law. We analyze this auxiliary sum. Fix any scalar combination of the weights; ensuing constants may depend on this combination and the fixed model parameters.

Write an oriented cap, ignoring null zero normal blocks, as
$$
 \sum_i r_i(1-v_i\cdot x_i)\le1,\qquad r_i>0,\quad |v_i|=1.
$$
This divides the normal by the gap from the cutting plane to support. Choose $\eta=1/(10\sqrt m)$. A label $\ell=(t,u)$ consists of $t_i\ge0$, $u_i\in\mathbb S^{d_i-1}$; put $R_i=e^{t_i/s_i}$. Give the cap to every label satisfying
$$
 a_i\le t_i\le a_i+1,\quad a_i=s_i\log\max(1,r_i),\qquad
 |v_i-u_i|\le\eta R_i^{-1/2}.
 \tag{4}
$$
For uniform probability $\sigma_i$ on that sphere let $H_i(t_i)$ be the $\sigma_i$-mass of a ball of this chordal radius. Under
$$
 d\nu(\ell)=\prod_i dt_i\,d\sigma_i(u_i)/H_i(t_i),
$$
each cap has total label mass one. Here and below a zero-sphere has two atoms with mass $1/2$. We have
$$
H_i(t)\asymp e^{-\alpha_i t},\qquad
H_i(t)e^{\alpha_i t}\to c_i^*=\frac{\kappa_{d_i-1}\eta^{d_i-1}}{|\mathbb S^{d_i-1}|},
\tag{5}
$$
where $\kappa_j$ denotes unit ball volume, $\kappa_0=1$, by tangent projection.

Let $X_\ell$ be the sum of the oriented empty-facet weights assigned to $\ell$, so the total is $\int X_\ell d\nu$. All assigned closed caps are contained in the product patch
$$
 P_\ell=\{1-u_i\cdot x_i\le C/R_i\ \forall i\}
$$
and their interiors include $P^-_\ell$ with $C$ replaced by $\eta^2$. Indeed $\sqrt{1-u\cdot x}$ is Lipschitz in $u$ with constant $1/\sqrt2$ by lifting $x$ to the sphere one dimension up. Use $r_i\le R_i$ for the inner assertion; for the outer one $r_i\ge R_i e^{-1/s_i}$ if $r_i\ge1$, and otherwise $R_i\le e^{1/s_i}$. Hence $X_\ell$ is determined by the process in $P_\ell$ alone: enumerate all its tuples and test (4) and emptiness there. Put
$$
 T=\sum_i t_i,\qquad y=n e^{-T}.
$$
Both patches have mass comparable with $y/n$, since one block cap of height $a/R$ for fixed $a>0$, $R\ge1$, has mass comparable with $R^{-s_i}$ by slicing. In addition, writing $b=\min(1,\min_i(1+\beta_i))>0$, deleting points for which
$$
 1-|x_i|<\tau/R_i\quad\text{for some }i
 \tag{6}
$$
removes mass at most $C\tau^b y/n$ from $P_\ell$ for $0<\tau<1/2$. Indeed in block $i$ one integrates the radial density $O((1-|x_i|)^{\beta_i})$ on that shell, with angular fraction $O(R_i^{-(d_i-1)/2})$ since $|x_i-u_i|^2\le2C/R_i$. The retained inner patch thus still has mass $\gtrsim y/n$ for small enough $\tau$.

For either sampling model and any fixed $q\ge1$,
$$
 \mathbb E|X_\ell|^q\le C_q y^d e^{-c_q y}.
 \tag{7}
$$
In fact the score is bounded by a constant times the $d$th power of the patch count, is zero for fewer than $d$ points, and requires the inner patch empty. Expand the count bound on counts $\ge d$ into an upper bound by finitely many falling factorials of orders from $d$ through $\lceil dq\rceil$. Their moments constrained to an empty inner patch are bounded by $C y^j e^{-cy}$ for order $j$: expose $j$ distinct points outside that inner patch, and require the remaining sample to avoid it. Polynomial factors for $y\ge1$ are absorbed into the exponential. The same proof applies to the score recomputed after deletion (6), and to Poisson intensities between $n$ and $2n$. We will also use
$$
\int y^a e^{-cy}\,d\nu=O(M)\quad(a>\alpha).
\tag{8}
$$
Indeed set $z=\sum_{i\in S}t_i$, $T_0=\sum_{i\notin S}t_i$; critical coordinates have measure $z^{h-1}dz/(h-1)!$ times uniform probability on their simplex of proportions (a point for $h=1$). Substitute $z=\log n-T_0-\log y$. Dividing by $M$, (5) bounds the resulting measure by a constant times
$$
 e^{-\sum_{i\notin S}(\alpha-\alpha_i)t_i}\,
 y^{-1-\alpha}(1+|\log y|)^{h-1}dy \ \prod_{i\notin S}dt_i
 \tag{9}
$$
times angular and proportion probabilities. This proves (8).

## 2. Integrable decorrelation across all scales

Use the Poisson model until §6. Put $\delta=t'-t$, $A=\sum_i(\delta_i)_+$, $B=\sum_i(-\delta_i)_+$, $y'=ye^{B-A}$. If patches are disjoint the scores are independent. If not, then
$$
 |u_i-u_i'|\le C'(R_i^{-1/2}+{R_i'}^{-1/2}),\qquad
 n\mu(P_\ell\cap P_{\ell'})\le C y e^{-A}.
 \tag{10}
$$
This follows block by block using the smaller mass bound in each block. Hence, at fixed $\ell,\delta$, the total weight of possible second angles under $\prod_i d\sigma_i(u_i')/H_i(t_i')$ is
$$
 O\left(\exp\left[\sum_i\alpha_i(\delta_i)_+\right]\right)=O(e^{\alpha A}).
 \tag{11}
$$
Resample the process on the intersection independently in the second score only. The new second score is independent of the first, with unchanged distribution. The difference is zero unless at least one of the two processes has a point in the intersection. By Hölder and (7), with $\rho=(1+\alpha)/2$, this gives
$$
 |\operatorname{Cov}(X_\ell,X_{\ell'})|
 \le C e^{-c(y+y')}(y e^{-A})^\rho .
 \tag{12}
$$
No fixed overlap fraction is assumed. The proof applies as well to recomputed scores and differences thereof.

The double integral of the absolute covariance is $O(M)$. Indeed after (9) and (11), writing $g_0=\rho-\alpha=(1-\alpha)/2$, the $y$ integral is bounded by
$$
 C e^{-g_0 A}\int_0^\infty y^{g_0-1}(1+|\log y|)^{h-1}
         e^{-cy(1+e^{B-A})}dy
 \le C(1+A+B)^{h-1}e^{-g_0\max(A,B)} .
 \tag{13}
$$
This is integrable over all $\delta$, and the noncritical exponential in (9) is integrable as well. Fubini for the variance identity follows also from (7)–(8) with $d/2>\alpha$.

We record the quantitative trimming needed later. Let
$$
 \widetilde F=\int_{\tau\le y\le1/\tau} \widetilde X_\ell\,d\nu,
$$
where $\widetilde X_\ell$ is recomputed after (6), and $F^\circ=\int X_\ell d\nu$. Then
$$
\operatorname{Var}(F^\circ-\widetilde F)\le C M\tau^\chi,\qquad
\chi=b(1-\alpha)/4 .
\tag{14}
$$
For omitted scales bound (12) in the double integral using the first label indicator
$\mathbf1_{\{y<\tau\ \text{or}\ y>1/\tau\}}\le\tau^\chi(y^{-\chi}+y^\chi)$. The same substitution in (13) is integrable since $\chi<g_0$; for the negative power one may use decay $e^{-(g_0-\chi)\max(A,B)}$. For retained scales use the difference scores. The first is zero unless the first patch contains a removed point, an event of probability at most $C y\tau^b$. In the resampling proof apply Hölder with indicator exponents $\rho$ for intersection occupancy and $(1-\alpha)/4$ for this removal event, leaving positive exponent for the score moments. No independence of the two events is needed. This inserts $(y\tau^b)^{(1-\alpha)/4}$ in (12), also integrable with gain $\tau^\chi$. The variance bound follows by the triangle inequality for centered $L^2$ norms.

## 3. The limiting variance integral

We prove existence as well as finiteness of the limit. In the covariance integral fix $u_i$ to be the first coordinate vector in each block by rotational invariance. Write $t_i=z p_i$ on $S$ in (9), with $p$ distributed uniformly on the proportions simplex. At fixed $t_{S^c},y,p$ with positive proportions, $z\to\infty$ and $R_i\to\infty$ on $S$; elsewhere $R_i$ stays fixed. At fixed $\delta$, require $t_i+\delta_i\ge0$ on $S^c$, automatic eventually on $S$.

For $i\in S$, (10) restricts contributing second directions to a bounded set in the coordinates
$$
 u_i'=(\sqrt{1-|\xi_i|^2/R_i},\ \xi_i/\sqrt{R_i}).
$$
For $d_i=1$ the only contributing direction is eventually $+1$ and $\xi_i$ is zero-dimensional. At fixed $\delta$ the normalized second angular measures converge on these bounded sets, with uniformly bounded densities, to
$$
 d\Lambda_i=\frac{e^{\alpha\delta_i}\,d\xi_i}{\kappa_{d_i-1}\eta^{d_i-1}},
 \qquad i\in S .
 \tag{15}
$$
This follows from tangent projection and (5). For $i\notin S$ put $d\Lambda_i=d\sigma_i(u_i')/H_i(t_i+\delta_i)$. A bounded set in (15) may depend on $\delta$; (11)–(13) apply **after** second-angle integration.

Transform points in every block by
$$
 Z_i=R_i(1-x_{i1}),\qquad W_i=\sqrt{R_i}\,x_{i,\perp},\qquad
 \theta_i=1/R_i.
$$
The transformed Poisson intensity is exactly
$$
 y\prod_i c_i(2Z_i-\theta_i Z_i^2-|W_i|^2)^{\beta_i}\,dZ_i\,dW_i
 \tag{16}
$$
on positive brackets, zero elsewhere. In the limit put $\theta_i=0$ on $S$. For fixed parameters and potentially overlapping directions the two patches lie in one fixed bounded box in these coordinates: (10) and the height Lipschitz bound give $Z_i\le C_\delta$, then $|W_i|^2\le2Z_i$. The intensities converge in $L^1$ on this box, even for negative $\beta_i$. Indeed take the box $0\le Z_i\le C_\delta$, $|W_i|\le\sqrt{2C_\delta}$ in each block. Densities converge almost everywhere, and integrated block masses converge by slicing, with scaled height factors proportional to $[Z_i(2-\theta_i Z_i)]^{s_i-1}$ on positive support. Only critical blocks change, and there these factors are dominated for large $n$ by $C Z_i^{s_i-1}$. This proves $L^1$ convergence by the minimum-of-densities identity. The two processes can thus be coupled to agree on the box with probability tending to one by using the common minimum intensity.

For clarity we describe how to compute the limiting scores on a fixed configuration in the box. Enumerate oriented tuples using an affine equation
$$
 \sum_i (a_i^0 Z_i+b_i^0\cdot W_i)=c^0
$$
with the cap on the smaller side. Use the same equation at each $n$ in transformed coordinates. If some $a_i^0<0$ on $S$, the corresponding block direction tends to $-u_i$ and both assignments fail eventually. Zero coefficients here are null events. Otherwise put
$$
 D_i^0=\sqrt{R_i^2(a_i^0)^2+R_i|b_i^0|^2},\qquad
 l=c^0-\sum_i(R_i a_i^0-D_i^0).
$$
These are the block normal norms and the original support gap, so
$$
 r_i=D_i^0/l,\qquad
 v_i=(R_i a_i^0,-\sqrt{R_i}\,b_i^0)/D_i^0.
$$
On $S$ the subtracted terms in $l$ tend to $-|b_i^0|^2/(2a_i^0)$; off $S$ they are fixed. Its limit $l_*$ is strictly positive because the plane contains interior points and these subtracted limits are the individual minima on the limiting supports. For critical blocks,
$$
 r_i/R_i\to a_i^0/l_*,\quad
 \sqrt{R_i}|v_i-u_i|\to |b_i^0/a_i^0|,\quad
 \sqrt{R_i'}|v_i-u_i'|\to e^{\delta_i/(2s_i)}|b_i^0/a_i^0+\xi_i|.
$$
Use these limits in (4), with $a_i-t_i=s_i\log(r_i/R_i)$ eventually for critical blocks and $a_i-t_i'=a_i-t_i-\delta_i$. The other blocks have direct finite limits. Equality thresholds can be ignored almost everywhere: the plane of a tuple of points with a density has absolutely continuous normal and offset law by the hyperplane change of variables. For fixed generic normal the positive gap varies with the offset; omit $t_i,t_i'\in\{0,1\}$ on noncritical blocks to avoid constant thresholds at the cutoff $r_i=1$. The angular thresholds are null in the normal variables (for a one-dimensional block the distances are $0$ or $2$ before scaling). Simultaneous degeneracies among finitely many tuples are therefore null. Emptiness in the box itself is a fixed affine test. Whenever a tuple is assigned, no point outside the box can affect it.

Finally (3) also converges for each such tuple. At fixed proportions the original vertex coordinates are finite sums of real exponentials in $z$ with fixed coefficients, since $R_i=e^{zp_i/s_i}$ on $S$. By Cramer's rule each sign is determined by the eventual signs of two finite exponential sums, which stabilize by taking the highest nonzero coefficient after collecting ties. Almost surely the determinants are not identically zero: already at one fixed $z$ the inverse coordinate change is nonsingular and the points and $g$ have densities. Bounded convergence over $g$ proves convergence of weights; one can use this highest-coefficient rule to define them on the limiting sample. The argument includes equal growth exponents. The uniform moment bounds, or domination by powers of the bounded-box count, now give convergence of the local covariance to that of these two limiting scores on the same process (16). Denote it by $K_*$. For directions too far apart to satisfy (10) eventually, use zero; equivalently compute on a larger bounded box containing both patches, in which case the scores are independent. Boundary equalities in a chosen cutoff can be removed by enlarging its constant.

Consequently, for the scalar weights under consideration, the limit of $\operatorname{Var}F^\circ/M$ is
$$
 \frac{\prod_{i\in S}(c_i^*)^{-1}}{(h-1)!}
 \int K_*\, dP(p)\ y^{-1-\alpha}dy
 \prod_{i\notin S}\frac{e^{-\alpha t_i}dt_i}{H_i(t_i)}
 \ d\delta\,\prod_i d\Lambda_i .
 \tag{17}
$$
Here $P$ is the proportion probability, $y>0$, $t_{S^c}\ge0$, and $\delta\in\mathbb R^m$ subject to the noncritical restrictions above. Indeed $z/\log n\to1$ and (5) gives the displayed factor. First take the second-angle limit at fixed $\delta$ by the bounded-domain convergence just proved; then (9), (11), (12) and (13) give an integrable majorant for the remaining variables. The same bounds applied to absolute values give absolute convergence. Polarization yields $V$.

## 4. Strict positivity and rank: disjoint switch cores with overlapping buffers

Write $r=\lfloor d/2\rfloor$. For $1\le p\le r$, $q=d+1-p$, define the vector
$$
 D^{(p)}_{k-1}=\binom{q}{k-p}-\binom{p}{k-q},\qquad 1\le k\le d .
 \tag{18}
$$
We prove that for any fixed coefficient vector $a$ the Poisson variance of $a\cdot\mathbf f$ is at least $c_p M (a\cdot D^{(p)})^2$ for all large $n$. We use local changes of triangulation; the point is to protect them **simultaneously** when profiles have different scales.

Use the affine coordinates of §3 with $R_i$ large on $S$, $R_i=1$ elsewhere, and an arbitrary choice of axes $u_i$ on $S$. Use a fixed interior neighborhood of $Z_i=1,\ W_i=0$ for all $i$, whose closure is in the positive-bracket support uniformly in these scales. In the plane
$$
 H:\quad \sum_{i\in S} Z_i=h
$$
choose $d+1$ points $C$ in that neighborhood forming a circuit with Radon partition $P,Q$ of sizes $p,q$. For example take tiny centered simplices of dimensions $p-1,q-1$ with complementary linear spans in $H$ and a common barycenter, interpreting the zero-simplex as that center. Their only affine dependence is the difference of the two barycenter expressions, with all coefficients nonzero. Any $d$ are affinely independent. Mark one circuit point as variable.

Surround their tangential projections onto $H$ by the **strict interior** of a larger $(d-1)$-simplex and put $d$ guard points with these latter projections slightly on the deeper side $\sum_{i\in S}Z_i>h$, still in the neighborhood. Take the guards generically in sufficiently small open sets so that all subsets of $d$ points are affinely independent, and all subsets of $d+1$ except $C$ are affinely independent. This is possible by adding each guard outside finitely many proper affine spans. All assertions about independence outside the one circuit survive small perturbations.

Here is the shield property. Any plane through a point close to a circuit point, with the guards in its retained closed halfspace, has inward unit normal close to the inward normal of $H$, uniformly for small perturbations. Indeed the convex hull of guard projections contains a tangential ball of fixed radius about each specified projection, and all guard heights are positive, small and strictly above the circuit neighborhoods. Convex combination at the given projection forces nonnegative inward normal component. Combining instead at a fixed tangential distance opposite its tangential component bounds that tangential component by the small height spread from the plane point divided by the fixed radius. In particular every critical $Z_i$ coefficient of the inward normal is bounded below by a fixed positive number. The closed cap of that plane lies in
$$
 U=\{Z_i\le C_0 \text{ for every }i\in S\}
$$
within the support, with $C_0$ fixed and large: the right side of the plane equation is bounded, noncritical blocks are bounded, and $|W_i|\le\sqrt{2Z_i}$ absorbs the negative transverse terms into half of the positive linear growth, up to a constant. Enlarge $C_0$ to include all guard and circuit neighborhoods.

Put small disjoint balls around the fixed points. For the variable point take two disjoint small balls on opposite sides of $H$ in its neighborhood. Uniformly for the fixed points in their balls, the two choices lie on opposite sides of the plane through the other $d$ circuit points; straight segments between choices stay within the neighborhood. Choose all these sets small enough that the genericity and shield properties hold throughout, and at the single crossing the Radon partition stays $P,Q$ by continuity. Assume there is one point in each prescribed set (one total in the two variable balls) and no other point in $U$.

We justify that switching balls changes the face vector by (18), up to a consistent overall sign, regardless of the exterior configuration in general position.
* A supporting plane passing through the moving point can use only local points, by the shield. During the motion a facet change must occur at such a support: a fixed tuple can change emptiness only by the moving point crossing its plane, and for tuples using the moving point take limiting supporting planes by compactness, including if affine degeneracy is suspected. All contacts on a limiting such plane are local, so degeneracy of $d$ contacts is excluded. Thus a change can only occur at a supporting coplanarity of $d+1$ local points, hence at the one circuit crossing. The crossing plane really supports because the guards are strictly deeper and its cap is shielded. These arguments apply also to a path within either ball.
* Immediately on the two sides the changing facets are $C\setminus\{i\}$ for $i$ in one Radon class and then in the other. To see the signs, project onto $H$ and take the unique affine dependence of the projected circuit with signs $P,Q$ and coefficients $\lambda_i$. For the heights $b_j$ above $H$, the omitted point's signed vertical gap above the plane of the others equals $(\sum_j\lambda_j b_j)/\lambda_i$. The sum changes sign, while every guard stays on the deeper side of these nearly horizontal planes and the exterior is excluded by the shield. No unchanged facet can contain all of $P$ or all of $Q$: at the crossing a limiting supporting plane containing one class must contain both by the positive Radon relation. The only supporting plane containing $C$ is its own plane and it has no other contacts. In the singletons case this pertains to the full class as well.
* Hence the changed $k$-subsets contain one full class but not the other, giving exactly the difference (18). Here $k\le d$, so a subset cannot contain both classes. This description uses only simplicial facets off the crossing and the fact that their subsets give all proper faces. It is valid conditionally almost surely for continuously sampled points; configurations elsewhere remain fixed during a single switch.

To pack such switches, choose
$$
 t_i=L k_i\ (i\in S),\qquad k_i\ge1\text{ integers},\qquad
 \sum_{i\in S} k_i=\lfloor(\log n)/L\rfloor,
$$
with fixed sufficiently large $L$, and $t_i=0$ otherwise. There are $\asymp(\log n)^{h-1}$ profiles and $1\le n e^{-T}<e^L$. Within each profile take a product of maximal sets of axes separated in each critical sphere by $D/\sqrt{R_i}$, for a large fixed $D$. Take $L$ large also relative to $D$. The number of choices is $\asymp\prod_{i\in S}R_i^{(d_i-1)/2}\asymp n^\alpha$ by spherical area comparison (including dimension one). At this profile the sets $U$ are disjoint for distinct axes, by the height bound there. For distinct profiles, **every variable region lies outside every other buffer**: on all fixed local balls, for critical $i$,
$$
 1-|x_i|=\frac{2Z_i-\theta_i Z_i^2-|W_i|^2}{R_i(1+|x_i|)}\ge c/R_i .
$$
For two profiles there is a critical coordinate with the other $t_i$ larger by at least $L$, and $c e^{L/s_i}>C_0$ suffices. Thus the required separation holds in both directions. Each buffer has intensity at most a constant by block slicing; each prescribed ball has intensity bounded above and below by positive constants by (16) and the uniform interior neighborhood. These constants may depend on $L$.

Expose everything outside the disjoint variable regions and the counts in those regions. Each cell has probability bounded below of being good, meaning exactly the occupancy requirements above, by the Poisson law and these intensity bounds. Goodness is already determined, since no other variable region meets that buffer. Expose also all variables in bad cells. Conditional on these data, switches in good cells are independent with both probabilities bounded below. Each switch has the fixed increment just proved regardless of the others. Therefore the conditional variance is at least a constant times the number of good cells times $(a\cdot D^{(p)})^2$. Taking expectations proves the lower bound without requiring disjointness of buffers.

For $1\le k\le r$, the entries in (18) are triangular with unit diagonal as $p$ varies. The limit therefore has rank at least $r$. For $p=1$ all $d$ entries are positive. For the upper rank bound, let $H_j$ be the sum over facets of $\Pr_g\{N_F(g)=j\}$. With the origin inside, $H_0=1$ by the zero cone identity, and $H_{d-j}=H_j$ by symmetry of $g$. Equation (3) expresses the face vector in the resulting fixed affine space of dimension at most $r$. The exponentially rare complement has negligible second moments. This gives exactly the rank and all positivity assertions for the Poisson limit.

## 5. Quantitative Gaussian approximation

Fix a scalar combination with positive limiting variance. Put $\varepsilon=1/(100(d+1))$ and $\tau=M^{-\varepsilon}$. Split the parameter set of the trimmed integral in (14) by $k_i=\lfloor t_i\rfloor$ and within each block by a measurable nearest-center partition for a maximal separated net of mesh $e^{-k_i/(2s_i)}$ on its sphere. Each cell has bounded $\nu$-measure by (5); the integral over it has bounded fourth moment by Jensen and (7). The number $N$ of cells meeting the band obeys
$$
 N\le C M^{1+2\varepsilon}.
$$
Indeed $|\sum k_i-\log n|\le\varepsilon\log M+m$ and the angular count at a profile is at most $C e^{\sum\alpha_i k_i}$. Group by $\sum k_i$, sum the noncritical exponential losses $e^{-(\alpha-\alpha_i)k_i}$, and count at most $C(1+\log n)^{h-1}$ critical compositions for each such sum. This gives $C(1+\log M)M^{1+\alpha\varepsilon}$.

Each cell's score is determined by the process in the following deterministic region: in block $i$ about its net center $u_i^0$, require
$$
 |x_i-u_i^0|\le C e^{-k_i/(2s_i)},\qquad
 c\tau e^{-k_i/s_i}\le1-|x_i|\le C e^{-k_i/s_i}.
$$
This follows from (6) and the outer patch. Intersection defines a dependency graph, by Poisson independence. Its maximum closed neighborhood size is $D\le C M^{d\varepsilon}$: intersecting profiles have $|k_i-k_i'|\le s_i\log(C/\tau)$, and for each such profile angular packing gives at most $C\tau^{-(d_i-1)/2}$ choices in that block. The product times $O((1+|\log\tau|)^m)$ has the claimed bound.

Let $W$ denote the trimmed sum centered and divided by its own standard deviation $\asymp\sqrt M$, by (14) and the positive limiting variance. Write $W=\sum Y_i$ in centered cell contributions. Thus $\|Y_i\|_4\le C/\sqrt M$. For any thrice differentiable test $\psi$ with bounded derivatives, a dependency-graph normal comparison gives, with $Z$ independent standard normal,
$$
 |\mathbb E\psi(W)-\mathbb E\psi(Z)|
 \le C\left(\|\psi''\|_\infty\frac{\sqrt{ND^3}}M+
      \|\psi'''\|_\infty\frac{ND^2}{M^{3/2}}\right).
 \tag{19}
$$
For completeness let $A_i$ be the neighborhood sum including $Y_i$. Then $W-A_i$ is independent of $Y_i$, $\mathbb E\sum_iY_iA_i=1$ and $\operatorname{Var}(\sum_iY_iA_i)\le C ND^3/M^2$: there are at most $ND$ ordered terms each dependent on at most $C D^2$ others, and apply Hölder. Differentiate $\mathbb E\psi(U)$ for $U=\sqrt s W+\sqrt{1-s}Z$, $0<s<1$, integrating by parts in $Z$. In the term $\sum_i\mathbb E[Y_i\psi'(U)]/(2\sqrt s)$ subtract $\psi'(U-\sqrt s A_i)$ inside and Taylor expand about $U$. The main term combines with the Gaussian term to give $\mathbb E[(\sum_iY_iA_i-1)\psi''(U)]/2$, and the error is bounded by $C\sqrt{s}\|\psi'''\|_\infty\sum_i\mathbb E|Y_i|A_i^2$. This proves (19) by integration.

Both coefficients on the right of (19) are $O(M^{-2/5})$. The original Poisson statistic centered and divided by its own standard deviation differs from $W$ in $L^2$ by $O(M^{-\varepsilon\chi/2})$ by (14), the auxiliary sum estimate and the reverse triangle inequality. Smooth upper and lower bounds on a half-line indicator in a strip of width $M^{-\gamma}$ have derivative norms of orders $j=1,2,3$ at most $C M^{j\gamma}$ and Gaussian mass error $O(M^{-\gamma})$. Since $\gamma=\varepsilon\chi/6$, (19) and the $L^2$ comparison prove (2).

## 6. Fixed sample size

We give details because a central limit comparison alone need not transfer the variance. In this section $B,P$ refer to the binomial and Poisson models with common parameter $n$. We claim
$$
 \left|\mathbb E_B X_\ell X_{\ell'}-\mathbb E_P X_\ell X_{\ell'}\right|
 \le \frac Cn(yy')^{d/2} e^{-c(y+y')},
 \qquad
 \left|\mathbb E_B X_\ell-\mathbb E_P X_\ell\right|
 \le \frac Cn y^{d/2}e^{-cy}.
 \tag{20}
$$
Consider the union of the two patches, mass $p$ and Poisson mean $\lambda=np\le C(y+y')$. If $p$ exceeds a sufficiently small fixed $p_0$, the first bound follows by Cauchy–Schwarz and (7), reserving half the exponential decay to pay for $1/n$. Otherwise the likelihood ratio conditional on the union count $k$ is
$$
 L(k)=e^\lambda(1-p)^n(1-p)^{-k}\prod_{j=0}^{k-1}(1-j/n)
$$
for $k\le n$, and zero beyond. Locations conditional on $k$ have identical laws. For $p\le p_0\le 1/4$,
$$
 |L(k)-1|\le C n^{-1}(1+k+\lambda)^2 e^{2pk}.
$$
Indeed $e^\lambda(1-p)^n$ differs from one by at most $Cnp^2$, the product extended by zero loses at most $k^2/n$, and $(1-p)^{-k}-1\le 2kp e^{2kp}$. In the Poisson expectation absorb $e^{2pk}$ by increasing intensity on this union by $e^{2p}\le2$, paying a factor $e^{\lambda(e^{2p}-1)}$. Under this new law,
$$
 \mathbb E[(1+k+\lambda)^2 |X_\ell|^2]
 \le C(1+\lambda)^2 y^d e^{-c y}.
$$
To see this, separate off the independent count outside $P_\ell$ but in the union, and use the same falling factorial bound as (7) for the extra powers of the count inside $P_\ell$. Apply Cauchy–Schwarz to the two scores, absorbing polynomial factors and the tilt cost in the exponential by choosing $p_0$ small enough. This proves the first assertion; the same calculation with a single patch and a constant second score proves the second. Combining (20) with (7)–(8), and $d/2>\alpha$, gives
$$
 |\operatorname{Var}_B F^\circ-\operatorname{Var}_P F^\circ|
 \le C M^2/n=o(M).
 \tag{21}
$$
Thus the same covariance limit holds for the actual face vectors.

For a coupling, use the same sequence of independent points up to a Poisson count or up to $n$. For deterministic $n/2\le l\le k\le2n$, the expected absolute change in the auxiliary statistic from $l$ to $k$ is $O((k-l)M/n)$. Indeed an old orientation can disappear only if a new point hits its patch, with probability at most $C(k-l)y/n$. Integrate the first absolute-moment estimate from (7) for the **unweighted count**, using (8) and $l\asymp n$. Every new empty orientation must contain a newcomer among its anchors, with expected count bounded by $d(k-l)/k$ times the expected unweighted count by exchangeability. Apply (7)–(8) again. The Poisson tails outside this interval are exponentially small even after polynomial count bounds, and the expected absolute count deviation is at most $\sqrt n$. The resulting expected absolute difference is $O(M/\sqrt n)$.

Consequently, by (21) the two centered and separately standardized statistics differ in $L^1$ by $O(\sqrt{M/n})$, also for the actual face counts. This is $O(M^{-(1-\alpha)/4})$ since $M\le n^{(1+\alpha)/2}$ eventually. The same smoothing comparison as in §5 proves (2) for the binomial law. Directions of zero limiting variance converge to zero after centering and division by $\sqrt M$ by the variance limit. Cramér–Wold now gives (1) in both models. $\square$

## Context

**Existing Kiwi work.** [R551, LOG-CONCAVE.md, §1](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/random-convex-hulls/r551-random-hull-mixed-gaussian/LOG-CONCAVE.md) already supplies two-sided covariance bounds and quantitative Gaussian approximation (in fact rounded mixed total variation together with the missing sampling mass) for every full-dimensional log-concave law. Thus it applies when all $\beta_i\ge0$. Its scale $n w(1/n)$ is comparable to $M$: writing $h_i=1-|x_i|$, halfspace depth is comparable to $\prod_i h_i^{s_i}$. For the lower bound every halfspace through $x$ contains the product of block halfspaces through $x_i$ with the corresponding block normals. For the upper bound take the cap $\sum_i(1-v_i\cdot x'_i)/h_i\le m$ with $v_i$ along $x_i$. Now $-\log h_i^{s_i}$ has tail comparable to $e^{-(1-\alpha_i)t}$ on $t\ge0$ by radial integration. Independence gives the sum tail comparable to $e^{-(1-\alpha)t}(1+t)^{h-1}$, by comparison with independent exponentials of these rates up to bounded shifts (integrate the equal slowest rates first). This proves the scale assertion. R551’s [smooth covariance companion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/random-convex-hulls/r551-random-hull-mixed-gaussian/GRYGIEREK.md) and [R215’s fixed-polytope result](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/discrete-geometry-and-tilings/r215-random-polytope-flag-expansions/PROOF.md) also give actual limits in particular uniform cases. We do not count these earlier conclusions as new. The advances over the general log-concave comparison are the **limiting covariance** in the block family, which includes mixed flat and curved products, and the extension of both limit and quantitative fluctuation results through the **singular parameters** $-1<\beta_i<0$. We do not improve the total-variation metric of R551.

[BGT §5](https://arxiv.org/pdf/2411.19163#page=35) separates the variance and fluctuation problem from mean asymptotics. Smooth positive-curvature uniform samples and simple polytopal uniform samples have substantial earlier theory, including the scaling and variance results of [Calka–Yukich on smooth convex bodies](https://arxiv.org/abs/1206.4975) and [on simple polytopes](https://arxiv.org/abs/1601.08025). [Grygierek](https://arxiv.org/abs/1904.00881) develops multivariate normal approximation and discusses the limiting covariance rank for intrinsic volumes together with the face vector. Here the rank conclusion is for the face submatrix only and in the block-beta family, not that larger question. The earlier Kiwi arbitrary-body wet-part variance result for the uniform law concerns two-sided orders rather than a limiting covariance and does not by itself give the theorem above. This argument uses a continuous normalization of overlapping scales, rather than a uniform bound on the number of comparable cap neighbors. The rate in (2) is only a positive-power bound, not a sharp Berry–Esseen exponent.
