# The reversed-Gumbel process above the shifted small-gap window

Companion to [the small-gap theorem](SMALL-GAPS.md), using the normalized posterior conventions in [the main paper](PROOF.md). This addresses one-time annealed posterior statistics, not empirical counts alone, a quenched fluctuation theorem, or the ordered macroscopic spectrum.

## 1. Setting and results

Let $G=G_n$ be deterministic connected simple $d$-regular graphs on $n\to\infty$ vertices, $d\ge3$ fixed, of girth tending to infinity. Suppose $\lambda_2(L_G)\ge a>0$ eventually, where all Laplacians are positive and unnormalized on counting measure. For each edge, independently, let $N_e\sim\mathrm{Pois}(t)$ and $W_e\mid N_e\sim\mathrm{Gamma}(N_e+1,\mathrm{rate}\ t+\beta)$, with $t=t_n>0$ and $\beta\ge0$ fixed. Write $0=\lambda_1<\lambda_2\le\cdots\le\lambda_n$ for the noisy eigenvalues. Put
$$
 T=t(t+\beta),\qquad \kappa=t e^t n^{-1/d}.
$$

**Theorem.** Suppose
$$
 \kappa\longrightarrow\infty,\qquad \log\kappa=o(t).
 \tag{1}
$$
Equivalently, $\kappa\to\infty$ and $t/\log n\to1/d$. There exists a deterministic centering $b_n\sim d\log\kappa$ specified by the mean-one equation (6) below, involving only finite neighborhoods of radius $O(\log t)$ and the edge law, such that
$$
 \sum_{j=2}^n \delta_{\,2\sqrt{dT\lambda_j}-b_n}
 \quad\Longrightarrow\quad \operatorname{PPP}(e^x\,dx)
 \quad\text{on }\mathbb R.
 \tag{2}
$$
The count laws converge jointly also on intervals unbounded to the left and bounded above; in particular the limiting survival function for the first point is $\exp(-e^x)$. No rate of divergence of the girth is required.

If additionally $\log\kappa=O(t^{2/3})$, let $R$ be the unique solution in $(0,dt)$ for all sufficiently large $n$ of
$$
 R+(d-\tfrac12)\log R-\frac{R^2}{4dt}
       =d\log\kappa-\log C_d,\qquad
 C_d=(2d)^{-d}(2\pi)^{-1/2}.
 \tag{3}
$$
Then the graph-independent centering
$$
 b_n=R-\frac{R^3}{8d^2(d-2)T}+o(1)
 \tag{4}
$$
is valid. The $R^2$ term in (3) is from damping of the gamma density and the $R^3$ term in (4) is from the eigenvalue correction to the incident-weight sum. The latter is negligible for $\log\kappa=o(t^{2/3})$, and both are negligible for $\log\kappa=o(\sqrt t)$, recovering the previous explicit regime. For larger growth allowed by (1), (6) is an implicit local centering, not an assertion that (4) still applies.

## 2. A local, deterministic centering rule

Decrease $a$ to at most one if necessary. Fix $u\in(0,1)$ so small that $(d+1)(1-\sqrt u)^2>d$, and set
$$
 h=\min\{1,(d-2)/2,a/4\},\qquad
 \gamma=u h^2/(2d),\qquad M=4(d+2),\qquad K=2dM+1.
$$
For sufficiently large $n$ set
$$
 m=\left\lceil(48K/\gamma)\log t\right\rceil,\qquad \ell=2m+2 .
$$
For a vertex $x$, let $S_x$ contain all vertices at graph distance between $1$ and $\ell$ from $x$. Construct the weighted Laplacian of the graph after deleting $x$ and its incident edges, using the remaining graph's own weighted degrees. Let $B_x$ be its principal submatrix on $S_x$; this includes diagonal contributions of edges to the exterior. **If** the spectrum of this matrix is not contained in $[\gamma/2,K]$, replace it by $\gamma I$ on $S_x$. Thus $B_x$ is determined without any weights incident to $x$ and uses only edges within distance $\ell+1$ of $x$.

Write $s_x=\sum_{y\sim x}W_{xy}$ and $p_{x,y}=W_{xy}/s_x$ for the proportions on its $d$ arms. For any vector $p$ of nonnegative proportions summing to one, regard $p$ also as a vector on $S_x$ supported on the neighbors of $x$, and let $D_p$ denote the diagonal matrix of this extended vector. For $s\ge0$ and sufficiently small $z\ge0$ put
$$
 H_x(s,p,z)=s-z-s^2 q_x(s,p,z),\qquad
 q_x(s,p,z)=p^*(B_x+sD_p-zI)^{-1}p .
$$
Fix $0<s_0<\min\{u,\gamma/32\}$ and $0<z_0<\min\{\gamma/4,s_0/(2(1+4s_0/\gamma))\}$. For $0\le z\le z_0$ there is a unique root $s=r_x(z,p)$ in $[0,s_0)$ of $H_x(s,p,z)=0$, and
$$
 H_x(s,p,z)\le0\ \Longleftrightarrow\ s\le r_x(z,p),\qquad
 r_x(z,p)=z+O(z^2),\qquad \partial_z r_x(z,p)=1+O(z).
 \tag{5}
$$
Indeed the inverse norm is at most $4/\gamma$, with $\partial_s q_x\le0$ and $\partial_z q_x\ge0$ both bounded in absolute value by $16/\gamma^2$. Thus $\partial_s H_x\ge1-8s/\gamma$ for small $s$ and $\partial_z H_x\le-1$. For all $s$, using $B_x-zI\succeq(\gamma/4)I$ in the inverse gives
$$
 H_x(s,p,z)\ge\sum_i\frac{sp_i}{1+4sp_i/\gamma}-z
             \ge \frac{s}{1+4s/\gamma}-z.
$$
This is positive for $s\ge s_0$. The root assertions and the derivative estimate follow by the equation and implicit differentiation. All estimates are uniform in the realized off-star matrix and in $p$.

For $y\ge0$ with $z(y)=y^2/(4dT)\le z_0$, define
$$
 \mathcal E_x(y)=\{s_x\le r_x(z(y),p_x)\},\qquad
 \mathcal M_n(y)=\sum_{x\in G}\mathbb P(\mathcal E_x(y)),\qquad
 \boxed{\mathcal M_n(b_n)=1}.
 \tag{6}
$$
These are ordinary probabilities under the independent edge law on the indicated finite neighborhoods. Thus $b_n$ does not require observing or sampling any global eigenvalues. Section 4 proves the existence and uniqueness of the solution for all sufficiently large $n$. We first show why these local events govern the small spectrum.

## 3. A local Schur replacement with polynomially small error

Call edges with $W_e<u$ weak, and let $\mathcal T$ be the vertices all of whose incident edges are weak. Let $C=V(G)\setminus\mathcal T$. For some fixed $\rho>1/(d+1)$,
$$
 p_u=\mathbb P(W_e<u)\le n^{-\rho}
$$
eventually: use the exponential Markov bound at $s=1-u^{-1/2}$ for $tW_e$, the limiting normalized log mgf $s/(1-s)$, and (1). Also $\max W_e\le M$ with high probability: at $s=1/2$ the mgf of $tW_e$ is at most $2e^t$, from the conditional gamma and Poisson laws. Choose a fixed integer $L\ge2$ with $d/(L+1)\le a/4$ and join weak edges at minimum endpoint distance at most $2L$. With high probability every resulting component has at most $d$ edges by the $O(n)$ count of connected $(d+1)$-sets and $np_u^{d+1}\to0$. Moreover with high probability
$$
 |\mathcal T|\le n^{1-d\rho/2},\qquad
 \mathrm{dist}(x,x')>2\ell+4 \quad(x\ne x'\in\mathcal T).
 \tag{7}
$$
The first bound is Markov applied to $np_u^d$. For the second, a pair of such stars requires at least $2d-1$ distinct weak edges. The union bound is at most $n\,t^{O(1)}p_u^{2d-1}=o(1)$, since $\ell=O(\log t)$, $t\sim(\log n)/d$, and $2d-1>d+1$ for $d\ge3$.

On this event the weighted Laplacian $A$ on $C$ with all its internal edges and its own degrees satisfies $A\succeq\gamma\Pi$, where $\Pi$ projects off constants in $\mathbb R^C$. This is the robust-core lemma of SMALL-GAPS.md, §2. Briefly, the strong graph on $C$ has edge expansion at least $h$ on sets of at most half its size. It suffices to consider induced strong-connected sets. Singletons have a strong edge; sets of size $2$ through $L$ induce a tree in $G$ for large $n$, with boundary $(d-2)|S|+2$ losing at most $d$ edges. For larger connected sets, one internal endpoint chosen from each touching weak boundary component has disjoint intrinsic radius-$L$ balls in the set, each of size at least $L+1$. Thus the loss is at most $d|S|/(L+1)$, whereas the original boundary is at least $a|S|/2$ by the centered indicator test. The unweighted coarea inequality applied to the squares of the two parts after subtracting a median, followed by Cauchy–Schwarz and multiplication by $u$, gives $\gamma$.

No two centers in $\mathcal T$ have a common neighbor or an edge between them. Let $V$ be the matrix with columns $s_xp_x$ on their neighbor sets in $C$ and $U$ the diagonal of all these incident weights on $C$, zero elsewhere. In particular $\|V\|\le du$. Put $H=A+U$, a principal submatrix of the full Laplacian, so $\|H\|\le2dM$. For $x\in\mathcal T$, $B_x$ before its fallback is the principal submatrix of $A$ on $S_x$, by (7). It is bounded below by $\gamma(1-|S_x|/|C|)I\ge(\gamma/2)I$ for all large $n$, since $|S_x|=t^{O(1)}$. Thus the fallback is not used for any of these centers, and the restriction of $H$ to $S_x$ is $B_x+s_xD_{p_x}$.

Use coordinates $(v,w)$ on $\mathbf1^\perp$ by placing $v$ on $\mathcal T$ and the mean-zero vector $w\in\mathrm{ran}\,\Pi$ on $C$, then subtracting the global mean. This is an isomorphism, with squared norm $\|v\|^2+\|w\|^2-|\sum_x v_x|^2/n$ and unchanged Laplacian energy. Write $D=\Pi H\Pi$ and let $G(z)$ be the inverse of $D-zI$ on $\mathrm{ran}\,\Pi$, extended by zero on constants. For $0\le z\le z_0$, the core block is positive. Block elimination shows that the negative and nonpositive eigenvalue counts of the shifted form on $\mathbf1^\perp$ are those of
$$
 \mathcal S(z)=\operatorname{diag}(s_x-z)-V^*G(z)V+
                  \frac zn\mathbf1_{\mathcal T}\mathbf1_{\mathcal T}^* .
 \tag{8}
$$
We claim, uniformly in this $z$ range, on the event above,
$$
 \left\|\mathcal S(z)-\operatorname{diag}_{x\in\mathcal T} H_x(s_x,p_x,z)\right\|
       =o(t^{-5}).
 \tag{9}
$$

To prove this, use the degree-at-most-$2m$ polynomial
$$
 P_{m,z}(b)=\big[1-(1-b/K)^m\big]\frac1K
                  \sum_{j=0}^{m-1}(1-(b-z)/K)^j .
$$
It vanishes at zero and approximates $(b-z)^{-1}$ on $[\gamma/2,K]$ with error $O_\gamma(\exp(-\gamma m/(4K)))=O_\gamma(t^{-12})$. Thus $P_{m,z}(D)$ approximates $G(z)$ in norm to that accuracy. Further,
$$
 \|D-H\|\le3\|U(I-\Pi)\|\le3u\sqrt{d|\mathcal T|/|C|}.
$$
This uses $A\mathbf1_C=0$. Telescoping the powers in the polynomial bounds $\|P_{m,z}(D)-P_{m,z}(H)\|$ by $O_K(m^3(1+z_0/K)^m)\|D-H\|$. The prefactor is polynomial in $t$ while the last norm decays as a negative power of $n$ by (7). Hence this error is $o(t^{-10})$.

Restrict $P_{m,z}(H)$ to the union of all center-neighbor sets. It is block diagonal there by (7) and finite propagation. Each block is exactly the corresponding neighbor restriction of $P_{m,z}(B_x+s_xD_{p_x})$: walks of length at most $2m$ starting at a neighbor stay inside $S_x$ in the core. The diagonal degrees include exterior boundary terms. Each local polynomial returns to the corresponding inverse with error $O_\gamma(t^{-12})$, uniformly in the number of blocks. Multiplication by $V^*,V$ costs at most $(du)^2$ in norm, and the last term of (8) has norm at most $z_0|\mathcal T|/n=o(t^{-10})$. This proves (9).

Each $\mathcal E_x(y)$ forces $s_x<s_0<u$, hence $x\in\mathcal T$. For $y\to\infty$ with $y=o(t)$ and fixed $\epsilon>0$, the two differences $z(y+\epsilon)-z(y)$ and $z(y)-z(y-\epsilon)$ dominate $t^{-5}$. By $\partial_z H_x\le-1$, (8)–(9), and min–max, with high probability
$$
 \sum_x\mathbf1_{\mathcal E_x(y-\epsilon)}
 \ \le\ \#\{j\ge2:\lambda_j<z(y)\}
 \ \le\ \#\{j\ge2:\lambda_j\le z(y)\}
 \ \le\ \sum_x\mathbf1_{\mathcal E_x(y+\epsilon)} .
 \tag{10}
$$
Indeed the earlier events give a coordinate subspace with strictly negative form, and the failure of each later event gives a strictly positive diagonal margin on the complementary coordinate subspace. The argument controls the full count, not only a single selected eigenvalue.

## 4. Radial probabilities and the slope of the mean count

Condition only on $B_x$, which is independent of the incident weights. The unconditional one-edge density is
$$
 e^{-t}(t+\beta)e^{-(t+\beta)w} I_0(2\sqrt{Tw}),\qquad
 I_0(v)=\sum_{j\ge0}\frac{(v^2/4)^j}{(j!)^2}.
$$
This follows by summing the conditional gamma densities over the Poisson law. In the $d$ arm variables write $w_i=sp_i$, with $p$ on the simplex $\Delta=\{p_i\ge0,\ \sum p_i=1\}$, and put $v=2\sqrt{dTs}$. The Jacobian in $s,p_1,\ldots,p_{d-1}$ is $s^{d-1}$. Therefore
$$
 n\mathbb P(\mathcal E_x(y)\mid B_x)
   =\frac{2\kappa^{-d}}{(4d)^d}
       \int_\Delta \mathcal I_t(Y_x(y,p),p)\,dp ,
 \tag{11}
$$
where $dp=dp_1\cdots dp_{d-1}$ and
$$
 \begin{split}
 Y_x(y,p)&=2\sqrt{dT r_x(z(y),p)},\\
 \mathcal I_t(Y,p)&=\int_0^Y g_t(v,p)\,dv,\\
 g_t(v,p)&=v^{2d-1}e^{-v^2/(4dt)}
                   \prod_{i=1}^d I_0(v\sqrt{p_i/d}).
 \end{split}
$$
By (5), uniformly in $B_x,p$, for $y\to\infty$, $y=o(t)$,
$$
 Y_x(y,p)=y(1+O(y^2/T)),\qquad
 \partial_y Y_x(y,p)=1+O(y^2/T).
 \tag{12}
$$

Let $A(p)=\sum_i\sqrt{p_i/d}$, which lies in $[1/\sqrt d,1]$ and equals one only at $p_*=(1/d,\ldots,1/d)$. We record two uniform endpoint estimates as $Y\to\infty$, $Y=o(t)$:
$$
 \frac{\mathcal I_t(Y,p)}{g_t(Y,p)}=\frac1{A(p)}+o(1),\qquad
 \frac{\mathcal I_t(Y+b,p)}{\mathcal I_t(Y,p)}
           =\exp(b A(p))+o(1)\quad (|b|\le C).
 \tag{13}
$$
Indeed $I_0'(v)/I_0(v)\to1$, and this ratio is in $[0,1]$ for $v\ge0$. This follows from the integral for $I_0$, the average of $e^{v\cos\theta}$ on $[0,\pi]$, by differentiating and concentrating at $\theta=0$; nonnegativity follows also from the series. Thus
$$
 \partial_v\log g_t(v,p)
 =\frac{2d-1}{v}-\frac{v}{2dt}
   +\sum_i\sqrt{p_i/d}\,
      \frac{I_0'(v\sqrt{p_i/d})}{I_0(v\sqrt{p_i/d})}
 =A(p)+o(1)
$$
uniformly for $v\to\infty$, $v=o(t)$. For uniformity in $p$, arguments below a fixed large constant have prefactors $O(1/v)$, while the ratio on the remaining arguments is arbitrarily close to one. In particular for a fixed sufficiently large $v_0$ and all large $n$ the derivative is at least $1/(2\sqrt d)$ on $[v_0,Y+C]$. The integral on $[0,v_0]$ divided by $g_t(Y,p)$ tends uniformly to zero. Writing $v=Y-w$ in the rest gives the endpoint ratio $e^{-wA(p)}+o(1)$ on every bounded $w$-interval and a uniform integrable bound $e^{-w/(2\sqrt d)}$. This proves the first estimate, and integrating the derivative over bounded displacements gives the second.

The same derivative argument gives $\log \mathcal I_t(Y,p)=Y A(p)+o(Y)$ uniformly; for example integrate from a sufficiently large fixed $v_0$, where the logarithm of $g_t$ is bounded uniformly for large $t$. By (12) the integrand in (11) has log $y A(p)+o(y)$ uniformly. Thus its normalized mass concentrates near $p_*$: off any neighborhood the maximum of $A$ is strictly below one, while a smaller neighborhood of positive volume has strictly larger minimum than that maximum. Its integral has logarithm $y+o(y)$. From (12)–(13), the ratio of the integrands at $y+b$ and $y$ is $e^{bA(p)}+o(1)$ uniformly for bounded $b$. Consequently
$$
 \log\big(n\mathbb P(\mathcal E_x(y)\mid B_x)\big)
     =-d\log\kappa+y+o(y),\qquad
 \frac{\mathbb P(\mathcal E_x(y+b)\mid B_x)}
      {\mathbb P(\mathcal E_x(y)\mid B_x)}
      =e^b+o(1).
 \tag{14}
$$
These estimates are uniform in $B_x,x$ and bounded $b$, for every sequence $y\to\infty$, $y=o(t)$. They therefore hold after removing the conditioning and, in the corresponding form, for the mean count $\mathcal M_n$.

The function $\mathcal M_n$ is continuous and strictly increasing on $0\le y\le2\sqrt{dTz_0}$ by (5), the positive density, and (11). Evaluate (14) at $y=(1\pm\epsilon)d\log\kappa$ for fixed $0<\epsilon<1$. The means tend respectively to infinity and zero. This proves the existence, uniqueness and leading equivalent $b_n\sim d\log\kappa$ in (6). In particular
$$
 \mathcal M_n(b_n+b)\longrightarrow e^b,\qquad
 \max_x\mathbb P(\mathcal E_x(b_n+b))\le n^{-1+o(1)}
 \tag{15}
$$
for fixed $b$.

## 5. The point process

The indicators in (6) are increasing in $y$. Take finitely many disjoint intervals in the transformed coordinate $y-b_n$, all bounded above, using differences of the nested indicators and allowing an interval unbounded below. By (15) the means tend to the integrals of $e^b\,db$ on the respective intervals. Compute mixed factorial moments of any fixed total order $k$. For $k$ distinct vertices at pairwise distances greater than $2\ell+4$, the events are independent since they use disjoint edge sets. The sum of the products of their probabilities has the desired product limit: excluding repetitions and close pairs from the unrestricted product-of-sums changes it by at most $O_k(n^{k-1}t^{O_k(1)})n^{-k+o(1)}=o(1)$.

For the other tuples group their vertices into components under distances at most $2\ell+4$. With $l$ components there are at most $n^l t^{O_k(1)}$ choices, by rooting each component and using the ball volume bound. Across components the edge sets are disjoint. Each singleton has probability at most $n^{-1+o(1)}$. Every nonsingleton contains two distinct stars required to satisfy upper-threshold events, which by (5) imply every one of at least $2d-1$ distinct incident edge weights is at most $C b_n^2/T=o(1)$. Each such edge has probability at most $\exp[-t+o(t)]=n^{-1/d+o(1)}$, by using the exponential upper bound at any small fixed positive cutoff and then sending the cutoff to zero. Thus the total contribution of tuples with a nonsingleton tends to zero, since $(2d-1)/d>1$ and $t=O(\log n)$. This gives all mixed factorial moments of independent Poisson counts. Tightness follows from the first moments, higher moments imply uniform integrability of each fixed moment, and the limiting Poisson vector is moment-determinate.

Finally apply (10) at each of finitely many levels $y=b_n+b$. The expected local count between $y-\epsilon$ and $y+\epsilon$ tends to $e^{b+\epsilon}-e^{b-\epsilon}$, which vanishes as $\epsilon\downarrow0$. The local and spectral counts therefore have the same joint limits at every such finite list of thresholds. This proves the asserted count convergence and (2), since interval counts determine the point process and the bounded-interval counts are tight. The half-infinite counts also give the claimed first-point survival law.

## 6. Explicit centering through the first spectral correction

Assume now $\log\kappa=O(t^{2/3})$. We first compare (6) to the raw incident-sum count
$$
 \mathcal M_n^0(y)= n\mathbb P(2\sqrt{dT s_x}\le y),
$$
independent of $x$. On multiplying $s_x$ by $t+\beta$ its conditional law is unit-rate gamma with shape $d+\mathrm{Pois}(dt)$. Summing the gamma densities and changing variables gives
$$
 \mathcal M_n^0(y)=\kappa^{-d}\int_0^y e^{-v^2/(4dt)}\,d\mathcal A(v),
 \qquad \mathcal A(v)=\left(\frac v{2d}\right)^d I_d(v).
 \tag{16}
$$
For instance, the undamped cumulative power series is
$\mathcal A(v)=\sum_{k\ge0}d^k(v^2/(4d))^{k+d}/(k!(k+d)!)$.
The usual fixed-$d$ Bessel estimate $I_d(v)\sim e^v/\sqrt{2\pi v}$ follows by Laplace's method on $\pi^{-1}\int_0^\pi e^{v\cos\theta}\cos(d\theta)\,d\theta$ as in SMALL-GAPS.md. Consequently for $y\to\infty$, $y=o(t)$,
$$
 \mathcal M_n^0(y)=(1+o(1))\kappa^{-d}
         C_d\, y^{d-1/2}\exp(y-y^2/(4dt)).
 \tag{17}
$$
Indeed integration by parts in (16) gives endpoint $e^{-y^2/(4dt)}\mathcal A(y)$ and a nonnegative remainder at most $O(y/t)$ times the endpoint: use $\mathcal A(v)/\mathcal A(y)\le C e^{v-y}$ for $0\le v\le y$ by the asymptotic and boundedness near zero, and $(y^2-v^2)/(4dt)\le(y-v)y/(2dt)$.

For the spectral correction we need the unconditioned local statement
$$
 \left\|(B_x^{-1})_{N(x),N(x)}-\frac{1}{d-2}I_d\right\|
         \longrightarrow0\quad\text{in probability, uniformly in }x .
 \tag{18}
$$
Here $N(x)$ denotes the $d$ neighbors and $I_d$ in (18) is the identity matrix. To verify it, first delete only $x$ and give every remaining edge unit weight. The same strong-core expansion proof in §3, with exactly the incident edges at $x$ deleted, gives a gap at least $h^2/(2d)$ on the complement. The principal submatrix on $S_x$ has bottom at least $(1-|S_x|/(n-1))h^2/(2d)$. All off-star weights meeting $S_x$ tend uniformly to one in probability for each $x$, with bounds uniform in $x$, by the $t^{O(1)}$ size and the two-sided finite-cutoff bound $n^{-\rho_\eta}$ for $|W_e-1|>\eta$ at each fixed $\eta>0$. Thus the fallback has probability tending uniformly to zero, and the inverse changes by $o_{\mathbb P}(1)$ by the resolvent identity. This argument is for the distribution at each $x$ with uniform probability bounds, not a simultaneous assertion over all $n$ vertices.

For the remaining deterministic inverse, approximate the reciprocal by a fixed polynomial on a compact positive interval containing both these principal spectra and the unit infinite branches of the tree after removing one vertex. A common lower bound for the latter follows by coarea since any finite set in a branch has boundary at least $(d-2)|S|$ in that branch. The fixed polynomial at the neighbors agrees with its tree counterpart for all sufficiently large $n$ by girth and $\ell\to\infty$. In a single branch rooted at $y$ the function $(d-1)^{-\mathrm{dist}(y,v)}/(d-2)$ is square summable and solves the unit branch equation $L f=\mathbf1_y$, using the degree $d-1$ at $y$. Distinct branches are disjoint, so the inverse at the $d$ roots is the stated diagonal. This proves (18).

Consider $y\to\infty$ with $y=O(t^{2/3})$. By (5) and the resolvent identity,
$$
 r_x(z,p)=z+z^2p^*B_x^{-1}p+O(z^3),\qquad
 Y_x(y,p)-y=\frac{y^3}{8dT}p^*B_x^{-1}p+O(y^5/T^2).
 \tag{19}
$$
The last error tends to zero, and the displacement is bounded uniformly even on the fallback. The formula for $\mathcal M_n^0(y)$ in radial coordinates is (11) with upper endpoint $y$, independent of $B_x,p$. By (13), the ratio of the actual integrand to this raw one is
$$
 \exp\!\left(A(p)\frac{y^3}{8dT}p^*B_x^{-1}p\right)+o(1).
$$
The normalized raw angular measure concentrates at $p_*$ by §4. Under that measure and the independent off-star law, (18) gives $p^*B_x^{-1}p\to1/(d(d-2))$ in probability uniformly in $x$. Since the displayed ratio is bounded, averaging proves
$$
 \mathcal M_n(y)=\mathcal M_n^0(y)
    \left[\exp\!\left(\frac{y^3}{8d^2(d-2)T}\right)+o(1)\right].
 \tag{20}
$$

The left side of (3) as a function of $R$ has derivative at least $1/2$ on $(0,dt)$ and ranges from $-\infty$ to a value of order $t$ there. Thus the solution exists, is unique on this interval, and satisfies $R\sim d\log\kappa=O(t^{2/3})$. By (17), uniformly for bounded $b$, $\mathcal M_n^0(R+b)=e^b+o(1)$. Put $D_n=R^3/(8d^2(d-2)T)$, which is bounded. Equations (17) and (20) give $\mathcal M_n(R-D_n+b)=e^b+o(1)$ for each fixed $b$, since bounded shifts change the cubic term by $o(1)$. Bracketing the unique mean-one root between these levels for $b=\pm\epsilon$ proves (4).

The proof specifies a local surrogate for the centering on the entire range (1); it does not assert a universal closed form there. All probabilistic limits here average over both counts and posterior draws. The use of extremal incident sums and connected-component rare-event counting has antecedents in Flegel's work on random conductance models with Dirichlet boundary, as discussed in SMALL-GAPS.md.


[Local eigenvalue approximation and implicit local-tail centering](https://arxiv.org/pdf/1311.0395#page=8) for Gumbel extremes are already used by Biskup–König, Theorems 2.3–2.4, for Anderson vertex potentials on lattices. [Campbell–Luh–O’Rourke, Theorems 1.4–1.7](https://arxiv.org/pdf/2610.09076#page=4) obtain Gumbel and Poisson limits in a different random Laplacian setting with sub-Gaussian Wigner entries, including an application to a fixed-density Erdős–Rényi graph. The present contribution is the posterior small-gap window for deterministic fixed-degree high-girth expanders and its two model-specific centering corrections.
