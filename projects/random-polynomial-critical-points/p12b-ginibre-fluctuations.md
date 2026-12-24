# Non-Gaussian fluctuations for complex Ginibre critical points

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r044.md)

Let $A_n$ have independent standard complex Gaussian entries with $\mathbf E|A_{ij}|^2=1$. At every eigenvalue $z$ of $A_n/\sqrt n$ let $c$ denote its nearest characteristic-polynomial critical point, with any measurable tie rule. We prove weak convergence in probability
$$
 \frac1n\sum_z\delta_{\left(z,\,\sqrt n\left(\frac1{n(z-c)}-\bar z\right)\right)}
                \ \longrightarrow\ \mathcal L(U,W),
$$
where $U$ is uniform in the unit disk, $W$ is independent of it and rotation invariant, and
$$
                       \Pr(|W|>t)\sim\frac1{2t^4}.
$$
In particular the marks $|z|^2\sqrt n(n(z-c)-1/\bar z)$ have the same empirical limiting law by continuous mapping, since their limit is $-UW/\bar U$. No other deterministic positive replacement of $\sqrt n$ can give a nondegenerate Gaussian limit. Pass to a subsequence on which the ratio to $\sqrt n$ has a limit in $[0,\infty]$. A finite ratio gives a dilation or a point mass and an infinite one precludes tightness.

This addresses the numerical Gaussian prediction for characteristic polynomials in the paragraph after [Kabluchko and Seidel (2018), Conjecture 4.2, p. 9](https://arxiv.org/pdf/1807.02140v1#page=9). Their numbered Conjecture 4.2 concerns independent roots. See also the [Weyl theorem](p12a-root-pairing.md). We work with complex Ginibre throughout this note.

## 1. The field seen from a typical particle

Use unscaled eigenvalues $x=\sqrt n z$. Recall the Ginibre projection kernel on plane area measure
$$
 K_n(v,w)=\sum_{j=0}^{n-1}\phi_j(v)\overline{\phi_j(w)},\qquad
 \phi_j(v)=\frac{v^j e^{-|v|^2/2}}{\sqrt{\pi j!}} .
$$
Write $K_\infty$ for the infinite series. We use standard determinantal process facts (see Hough, Krishnapur, Peres and Virág, *Zeros of Gaussian Analytic Functions and Determinantal Point Processes*, Chapter 4 and §6.4; for Palm kernels of determinantal processes, Shirai and Takahashi, J. Funct. Anal. 205 (2003), as stated in [Osada and Shirai, Proposition 3.1](https://arxiv.org/abs/1406.3913v2)). The joint density follows from the complex Ginibre eigenvalue density by the Vandermonde determinant. The factorial intensities are the corresponding kernel determinants. Given one or two distinct tagged particles, the remaining process is determinantal with projection obtained by subtracting the projection onto the span of their kernel vectors. This reduced Palm formula follows immediately by dividing the joint intensities by the tag intensity and taking a Schur complement. These conditional laws describe uniformly chosen labels of the exchangeable points.

Let $\mathcal X^0$ be the reduced Palm process at zero for $K_\infty$. Its intensity is $(1-e^{-|v|^2})/\pi$. Choose a smooth radial cutoff $\chi$ equal to one on the unit disk and zero outside radius two, with values in $[0,1]$. Define
$$
         W=\lim_{R\to\infty}\sum_{v\in\mathcal X^0}\frac{-\chi(v/R)}{v}
                     \quad\text{in } L^2.
$$
The limit and the following approximation will be justified below. For fixed distinct $z_1,z_2$ in the open unit disk condition on one or both tags $x_i=\sqrt n z_i$. Then the fields
$$
                W_{n,i}=\sum_{y\ne x_i}\frac1{x_i-y}-\bar x_i
$$
converge jointly in law to independent copies of $W$. The sum includes the other tag if present.

For fixed cutoff radius this local convergence (for the sums with cutoff and without centering) follows from the kernels. On the fixed windows, $K_n-K_\infty$ is exponentially small by Cauchy–Schwarz and the exponential Poisson tail for parameters below $(1-\delta)n$. After translation the infinite kernel is unchanged up to unit complex factors on rows and conjugate factors on columns. Its modulus is $e^{-|v-w|^2/2}/\pi$, so different windows decouple. The same convergence holds after the finite-rank Palm subtraction by the Schur formula. The determinant intensities converge, bounded by $\pi^{-j}$ at order $j$ by Hadamard, so expansion of expectations of products $\prod(1+g(v))$ for bounded tests on the windows gives convergence. For the singularity at the center one can first exclude a disk of radius $\epsilon$, with probability cost at most $\epsilon^2$ per window.

## 2. A uniform tail estimate

Consider the remote part around $x=\sqrt n z$,
$$
             f_x(v)=\frac{1-\chi((v-x)/R)}{x-v},\qquad R\ge1 .
$$
For any projection $P$ with suitable integrability, the variance (mean squared absolute deviation) of its linear statistic is
$$
 \|(1-P)f_xP\|_{\rm HS}^2
       =\tfrac12\iint |f_x(v)-f_x(w)|^2|P(v,w)|^2\,dA(v)dA(w).
$$
Here multiplication by the displayed function is understood. This follows by the first two intensities and the projection identity. The elementary estimate
$$
 |f_x(v)-f_x(w)|\le C|v-w|((R+|v-x|)^{-2}+(R+|w-x|)^{-2})
$$
follows by differentiation when $|v-w|$ is less than half the smaller denominator length, and by the size bound otherwise. Direct integration using $v\phi_j=\sqrt{j+1}\phi_{j+1}$ gives
$$
 \int |v-w|^2 |K_n(v,w)|^2\,dA(w)=K_n(v,v)+|v|^2|\phi_{n-1}(v)|^2.
$$
The first term integrated against $(R+|v-x|)^{-4}$ costs $O(R^{-2})$. The second is $O_z(n^{-1})$ for fixed $R$, since inside $|v|\le(1+|z|)\sqrt n/2$ its mass is exponentially small by the gamma tail, and outside the weight is $O_z(n^{-2})$ and the total mass is $n$. Subtracting the tag projection of rank at most two changes the Hilbert–Schmidt norm by $O(1/R)$ by the supremum bound. Thus the remote variance is $O(R^{-2})+o_n(1)$.

For the unconditioned kernel the uncut mean $\int (x-v)^{-1}K_n(v,v)\,dA(v)$ equals the expected number inside radius $|x|$ divided by $x$, by circular averaging, hence $\bar x+o(1)$ by the bulk Poisson tail (zero at $x=0$). The local cutoff has mean $o(1)$ for fixed $R$ by the constant bulk density and angular cancellation. Removing the tag projection changes the remote mean by $O(1/R)$, and the other tagged point contributes $o(1)$. This proves the required approximation after centering.

For $K_\infty$ use the same variance estimate on differences of remote cutoffs at $R'\ge R$, which have compact support and satisfy the same difference bound. The integrated kernel identity has only the constant $1/\pi$ on its right. The Palm subtraction costs $O(1/R)$ in norm and all cutoff means vanish by symmetry. Thus the local sums are Cauchy in $L^2$ (near zero use the quadratic Palm intensity). This completes the field convergence and proves rotational invariance.

## 3. From fields to critical points

Under either tagged law take $x=\sqrt n z$, $0<|z|<1$. With probability tending to one no other particle is within $n^{-1/4}$, by the intensity bound. Moreover
$$
             \sum_{y\ne x}|x-y|^{-2}=O_P(\log n).
$$
Indeed restrict first to distances between $n^{-1/4}$ and $\sqrt n$ and integrate the intensity bound, adding the deterministic other tag if present. Larger distances cost at most one. Consequently, on $|\delta|\le C/\sqrt n$ for any fixed $C$, uniformly in probability,
$$
          \sum_{y\ne x}(x+\delta-y)^{-1}
                    =\bar x+W_{n,i}+o_P(1).
$$
There is exactly one critical point in this disk with high probability if $C>2/|z|$. In fact after removing the pole, the equation is $1+\delta\sum_{y\ne x}(x+\delta-y)^{-1}=0$. On the circle compare with $1+\delta\bar x$ by Rouché, using tightness of $W_{n,i}$. This gives the nearest critical point, and at its displacement $\delta=\sqrt n(c-z)$ we get
$$
       \sqrt n\left(1/[n(z-c)]-\bar z\right)=-1/\delta-\bar x
                                          =W_{n,i}+o_P(1).
$$

For one or two distinct uniformly chosen labels, their scaled joint location density tends pointwise in the open unit disk or bidisk off the diagonals to $1/\pi$ or $1/\pi^2$ by the same kernel computation, including the factor $n/(n-1)$ for two labels. Since these limiting densities integrate to one there is convergence in total variation (integrate the pointwise minimum). Averaging the tagged convergence yields convergence for one mark and asymptotic independence of two marked locations. This gives convergence in probability of the empirical integral of each bounded continuous test function by the second moment, and hence the asserted weak convergence by a countable determining class.

## 4. The exact tail

First the part of $W$ outside the smooth cutoff at radius one has an exponential tail. Here are details so that the passage from second moments to a fourth-power tail is explicit. For a finite-rank projection process $P$ and bounded real $f$, write $L_f=\sum f(v)$. The exponential tilt by $e^{sL_f}$ has kernel the orthogonal projection $P_s$ onto $e^{sf/2}\operatorname{ran}P$, by multiplying the two determinants of basis functions in the density and orthonormalizing. Thus
$$
 \frac{d^2}{ds^2}\log \mathbf E e^{sL_f}
 =\|(1-P_s) f P_s\|_{\rm HS}^2
 \le e^{2|s|\|f\|_\infty}\|(1-P) f P\|_{\rm HS}^2.
$$
Indeed, on the tilted range the operator on the left before taking the norm factors as
$(1-P_s)e^{sf/2}(1-P) f P e^{-sf/2}$, since multiplication commutes with $f$ and $1-P_s$ kills the image of $P$ after tilt.

Apply this to either real component, with either sign, of $-(\chi(v/R)-\chi(v))/v$, $R\ge2$, under the finite Ginibre reduced Palm process at zero. Its supremum is bounded by one, the mean is zero by symmetry and the variance is uniformly bounded by §2 (use the weighted kernel estimate at radius one, also bounding the difference by the same derivative estimate). Integrating twice gives a uniform exponential moment at $s=1$. Send the rank to infinity for fixed $R$ by local convergence, then send $R$ to infinity by the $L^2$ limit. Lower semicontinuity preserves the bound. This proves the claimed exponential tail.

Now let $r=t^{-3/4}$. For $\mathcal X^0$ the expected number $N_u$ of points of modulus below $u$ is $u^4/2+O(u^6)$ as $u\downarrow0$, by its intensity. Its second factorial moment is at most the squared mean by Hadamard, so $\Pr(N_r\ge2)=O(t^{-6})$. Also $N_2$ has a finite exponential moment since every factorial moment of order $j$ is at most $4^j$. Except with probability $o(t^{-4})$ we have at most one point inside $r$, at most $(\log t)^2$ points inside radius two and the remote contribution above has modulus at most $(\log t)^2$. The total contribution other than the possible single point inside $r$ is then at most $b_t=(1+t^{3/4})(\log t)^2=o(t)$.

Thus $\Pr(|W|>t)$ lies between the probabilities of a point inside $(t+b_t)^{-1}$ and inside $(t-b_t)^{-1}$, up to $o(t^{-4})$. Both are asymptotic to $1/(2t^4)$ by the first two factorial moments. This proves the theorem.

## Prior work and what is new

*Credits added by the verification campaign.* The limit field $W$ is, up to complex conjugation, the drift of the infinite Ginibre interacting Brownian motion at a tagged particle: [Osada (Probab. Theory Related Fields 2012), (2.13) and Lemma 7.2 (2)–(3)](https://arxiv.org/abs/1004.0301v2) shows that $\sum_{|x-y|<r}(x-y)/|x-y|^2$ converges in $L^2$ under the Ginibre Palm measure at $x$ as $r\to\infty$, and his Theorem 6.1 identifies it with the logarithmic derivative of the Ginibre field. Since $(x-y)/|x-y|^2=\overline{1/(x-y)}$, the existence of $W$ in §1–2 (with a smooth instead of a sharp cutoff) is that statement at $x=0$; §2 reproves it with a variance bound. In physics, the same quantity is the electric microfield at a test charge in the two-dimensional one-component plasma at $\Gamma=2$, whose distribution was studied by approximation schemes and Monte Carlo in [Alastuey, Iglesias, Lebowitz and Levesque, Phys. Rev. A 30 (1984) 2537](https://doi.org/10.1103/PhysRevA.30.2537) (abstract only consulted). For polynomials with independent uniform roots the analogue of the theorem has a Gaussian limit at scale $\sqrt{n/\log n}$ ([O'Rourke and Williams](https://arxiv.org/abs/1810.06781v3); see the [companion note](supporting/weyl/char.md)). What this note adds: the identification of the nearest-critical-point marks of complex Ginibre characteristic polynomials at bulk eigenvalues with this Palm field at scale $\sqrt n$, the empirical limit law, the exact tail $\Pr(|W|>t)\sim 1/(2t^4)$, and hence that no normalization gives the Gaussian limit suggested after Kabluchko–Seidel's Conjecture 4.2 for this model. The campaign found no earlier statement of the fluctuation law or of the tail.

[Dennis and Hannay (2002)](https://arxiv.org/abs/nlin/0209056) use an electrostatic approximation to study surplus saddle intensity. That density difference and the displacement fluctuation tail above are different statistics. The Ginibre field and Palm process are classical. We propose the empirical fluctuation law and its exact tail here. Additional searches of both repositories, DataCite, zbMATH, GitHub README results and Zenodo using Ginibre, electric field, logarithmic derivative, pairing, critical points and Palm turned up no matching law. These searches are incomplete.

The [functional comparison proof](supporting/weyl/universal.md) extends the fluctuation law to independent entries matching the first four complex Gaussian moments in real coordinates under explicit tail and independence conditions.

## Reproducibility

The proof is analytic and uses no computation (status ⬜). The verification campaign checked the integrated kernel identity of §2 numerically (exact coefficient expansion and quadrature, $n=5,20,60$); that check is not bundled and the proof does not depend on it.
