# A microscopic entire-function limit and a four-moment fluctuation law

Let $A_n$ have independent entries with independent real and imaginary parts, matching a standard complex Gaussian through degree four in the two real coordinates. Assume $\Pr(|A_{ij}|>t)\le C\exp(-t^c)$ uniformly, for some $C,c>0$. The laws can vary among entries. For example, each real coordinate may independently take $0$ with probability $2/3$ and each of $\pm\sqrt{3/2}$ with probability $1/6$.

Write $p_n(x)=\det(xI-A_n)$. For any fixed distinct $u_1,\ldots,u_k$ in the open unit disk, put $x_j=\sqrt n u_j$. Then the random entire functions
$$
 g_{n,j}(w)=e^{-\bar x_j w}\frac{p_n(x_j+w)}{p_n(x_j)}
$$
converge jointly in distribution, locally uniformly, to independent copies of
$$
     G(w)=\lim_{R\to\infty}\prod_{v\in\mathcal X,\ |v|\le R}(1-w/v),
$$
where $\mathcal X$ is the infinite Ginibre process on the plane. The limit here is in probability for locally uniform convergence. Assign the function $1$ in the exceptional case of a zero denominator.

It follows that the [Ginibre fluctuation theorem](../../p12b-ginibre-fluctuations.md), including the exact tail $1/(2t^4)$ of the limiting law, holds throughout this four-moment class. The comparison input is [Tao and Vu, Theorems 23 and 25, v7](https://arxiv.org/abs/1206.1893v7). The essential point for using log **absolute** determinants is that tight analytic functions fixed to be one at the origin are determined in law by their joint moduli.

## Gaussian case and radial products

Use the projection kernels and variance calculation of [§§1–2](../../p12b-ginibre-fluctuations.md). Fix one center $x=\sqrt n u$, and $|w|\le L$, with $R>4L+4$. For the unscaled Gaussian matrix eigenvalues consider
$$
 D_{n,R}(w)=\sum_{|y-x|>R}\frac1{x+w-y}-\bar x.
$$
This is analytic in the disk of radius $R$. Uniformly for $|w|\le L$ its expectation tends to zero for fixed $R$. Indeed, the full sum has mean $\bar x+\bar w+o(1)$ by circular integration, and the removed disk contributes $\bar w+o(1)$ by exponential bulk convergence of the density to $1/\pi$.

Its variance is $O(1/R)+o_n(1)$. For pairs $y,v$ outside the disk, use
$$
 \left|\frac1{x+w-y}-\frac1{x+w-v}\right|
 \le C|y-v|(|y-x|^{-2}+|v-x|^{-2})
$$
in the projection variance formula. By the integrated kernel identity in §2 this part costs $O(R^{-2})+o_n(1)$. Pairs straddling the boundary cost at most
$$
 \frac C{R^2}\int_{|v-x|\le R}
           \int_{|y-x|>R}|K_n(v,y)|^2\,dA(y)\,dA(v).
$$
For fixed $R$ and large $n$ the inner integral is bounded by $C/(1+(R-|v-x|)^2)$ by the projection identity and the same integrated second moment at the interior endpoint, where the edge term is exponentially small. This gives $O(1/R)$ as claimed.

The disk mean-value inequality on a slightly larger compact implies that the supremum of $|D_{n,R}|$ on each fixed compact tends to zero in probability as $n\to\infty$ followed by $R\to\infty$. The ratio of $g_{n,j}$ to its local product over $|y-x|\le R$, using $v=y-x$, is exactly $\exp(\int_0^w D_{n,R}(\zeta)\,d\zeta)$ on this compact after cancellation.

For $\mathcal X$ the analogous sum on $R<|v|\le S$ has mean zero by angular integration. The same variance proof gives $O(1/R)$ uniformly for $S>R$, with two boundary costs $O(1/R)$ and $O(1/S)$ and no edge term. For the outer boundary use the interior endpoint of the pair and bound the squared jump by $C/S^2$ when that endpoint has modulus at least $S/2$. For smaller modulus the integral over the other endpoint is exponentially small in $S^2$ by the Gaussian kernel. In fact the sums are Cauchy in mean square in the supremum norm on each fixed disk as the outer radius grows with the inner radius fixed outside that disk. Integrating their analytic limit and exponentiating proves convergence of the products, with precisely the simple zeros $\mathcal X$.

For fixed $R$ the local finite products converge jointly to the corresponding independent infinite-process products truncated at $R$. This follows from kernel convergence as in §1 of the Ginibre proof, here without Palm conditioning, since the windows almost surely have no zero at the center or on the boundary. The limiting truncated products are tight as $R$ grows by their convergence just proved. The remote ratio estimate now yields the claimed Gaussian functional convergence.

## Passing from moduli to analytic functions

The Tao–Vu hypotheses hold by the entry assumptions. For any finite list of arguments, Theorem 23 applied to smooth bounded tests with bounded derivatives of the log moduli gives the same limiting laws as for Ginibre. Each log modulus is a difference of two log absolute determinants minus a deterministic linear term. Thus the derivative bounds for the comparison are uniform. The convention for zero determinants costs $o(1)$ by Theorem 25, and $G$ is almost surely nonzero at each fixed argument.

To prove tightness fix one center and one disk $|w|\le L$. In the Gaussian case
$$
     \sup_{|w|\le L}\mathbf E\big|\log |g_{n,j}(w)|\big|=O_{u,L}(1)
$$
for large $n$. Indeed the remote log modulus is the real part of the integral of $D_{n,R}$ for fixed large $R$, with bounded first moment by the variance and mean estimates. For the local product integrate $|\log|w-v||+|\log|v||$ on the disk of radius $R$ against the bounded intensity.

Let $c_0$ be the constant of Theorem 23, take $0<b<c_0$ and use a smooth nonnegative majorant of $\min(s_+,n^b)$ bounded by $\min(s_+,n^b)+2$, with uniformly bounded derivatives of orders one through five (smooth by convolution on scale one and add one). Comparison gives a uniform expectation bound for the clipped positive log modulus. At a zero numerator take the clipped value zero.

By Theorem 25 at both arguments the probability that $\log^+|g_{n,j}(w)|>n^b$ is $O(n^{-10})$ uniformly. Indeed the deterministic center difference after removing the gauge is $|w|^2/2$. Integrating shows that with high probability the exceptional area is at most $n^{-5}$. Also with high probability the supremum of the positive log modulus on this disk is at most $n^2$, by the entry tail bound, Hadamard's inequality and Theorem 25 at the denominator. The unclipped positive log modulus therefore has tight area integral by Markov's inequality. Subharmonicity bounds its supremum on smaller disks, and Montel's theorem gives joint tightness.

Every subsequential limit has the required joint law of moduli on a countable dense set. The map taking entire functions normalized to one at zero to this sequence of moduli is a continuous injection. Indeed equality of moduli extends to the plane by continuity and the ratio is constant near zero by the open mapping theorem. Its inverse on the image is measurable by the Lusin–Souslin theorem. This identifies the law and proves convergence.

## Critical points

For the polynomial $p_n(\sqrt n z)$ at each root $z$ take a nearest critical point $c$ as in the [Weyl theorem](../../p12a-root-pairing.md). At each nonzero bulk center the exact argument of its local marks section applies with $g_{n,j}$ in place of $f_{n,u}$, since the exponential gauge is the same. In the microscopic unit disk the limiting zeros are simple with none on the boundary. The limiting marks at $w$ are
$$
     \sqrt n\big(1/[n(z-c)]-\bar z\big)\ \Longrightarrow\
                 G''(w)/(2G'(w))-\bar w
$$
under the matching of nearby zeros. Assign arbitrary marks at multiple roots. Now apply the two-window averaging argument there, using the intensity $1/\pi$ and the independence of the limiting functions at distinct centers. It gives the same deterministic empirical limit throughout the class. In the Gaussian member this is already identified by the [Palm calculation](../../p12b-ginibre-fluctuations.md), completing the proof.

For a single center at the origin in the Gaussian case, analytic convergence already follows from [Krishnapur and Virág, Theorem 1 and Corollary 2](https://arxiv.org/abs/1112.2457v1) by dividing by the value at zero. Their limiting zero process almost surely avoids the origin. The input on log determinants is classical. Our proposed extension concerns the normalized analytic functions in the bulk and the paired marks. Searches in DataCite and zbMATH on Ginibre, entire function, canonical product, Weierstrass and microscopic characteristic polynomial gave no matching four-moment fluctuation theorem. These checks are incomplete.
