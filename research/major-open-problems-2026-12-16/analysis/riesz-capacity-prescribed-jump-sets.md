# Every countable set of Riesz-exponent jumps is possible

17 December 2026. Research draft, independently proof-checked.

**Theorem.** For every positive integer \(n\) and every countable set \(S\subset[0,n)\), there is a compact set \(K\subset\mathbb R^n\) with nonempty interior for which the right-discontinuity set of the length-normalized Riesz capacity \(p\mapsto C_p(K)\) is exactly \(S\). In particular the jumps can occur at arbitrary prescribed exponents while all capacities at exponents less than \(n\) stay positive, or they can form a dense countable set in a specified interval. Conversely every such discontinuity set is countable by monotonicity, and no exponent outside \([0,n)\) can be a discontinuity (strictly negative exponents are continuous, and all capacities at \(p\ge n\) vanish, with left continuity at \(n\)). The exact existence statement uses the [sibling local-thickness continuity theorem](riesz-capacity-exponent-continuity-thick-sets.md). We use the normalization \(C_p(K)=(\inf_\mu I_p(\mu))^{-1/p}\), \(I_p(\mu)=\iint |x-y|^{-p}d\mu d\mu\) for \(p>0\), and \(C_0(K)=\exp(-\inf_\mu I_0(\mu))\), with \(I_0\) logarithmic energy.

## 1. One critical component at every exponent

For each \(s\in[0,n)\) construct a compact \(E(s)\subset\mathbb R^n\) with positive \(s\)-capacity, zero \(p\)-capacity for \(p>s\), and uniform local \(q\)-capacity thickness for each \(0<q<s\): \(C_q(E(s)\cap\overline B(x,r))\ge c_qr\) at all \(x\in E(s)\) and all small r. (The last claim is vacuous at \(s=0\).)

Write \(s=m+\theta\), \(m=\lfloor s\rfloor\), \(0\le\theta<1\). Form \(E(s)=[0,1]^m\times F_\theta\) embedded in \(\mathbb R^n\), and put natural product probability on it; the zero-dimensional cube means a single point. Construct \(F_\theta\) by keeping the two endpoint subintervals of equal length at each step of a binary Cantor scheme, with lengths \(\ell_k\) at level k, \(k\ge0\). If \(\theta>0\), take
\[
 \ell_k=2^{-k/\theta}\big((k+b)/b\big)^{a/\theta},\qquad a>1,
\]
where b is large enough that all ratios \(\ell_{k+1}/\ell_k\) lie in \([\lambda_-,\lambda_+]\subset(0,1/2)\), with \(\lambda_-=2^{-1/\theta}\). If \(\theta=0\), use \(\ell_k=\exp(-b\,2^{k/a})\) with b large enough that all ratios are at most 1/4. Give each level k interval natural mass \(2^{-k}\).

Adjacent distinct level k intervals are separated by at least \(g\ell_k\), uniformly in k for each construction: their first split is at some level \(j\le k\) with gap \(\ell_{j-1}-2\ell_j\ge(1-2\lambda_+)\ell_{j-1}\). At a scale \(\ell_{k+1}\le r<\ell_k\) a ball of radius r therefore meets \(O(1)\) level k intervals. If \(\theta>0\) then \(r\ge\lambda_-\ell_k\) and \(\log(e/r)\asymp k+1\), so
\(2^{-k}\lesssim r^\theta/\log^a(e/r)\).
If \(\theta=0\) then \(\log(e/r)\le 1+b2^{(k+1)/a}\), with the same bound for \(\theta=0\). Consequently the product law satisfies
\[
 \mu(B(x,r))\lesssim r^{s}[\log(e/r)]^{-a}.
\]
For \(s>0\) the layer-cake formula for \(r^{-s}\) gives finite critical energy, and the same integral \(dr/(r\log^a(e/r))\) for the logarithmic kernel gives finite energy at \(s=0\). At level k there are \(O(2^k\ell_k^{-m})\) sets of diameter \(O(\ell_k)\) covering \(E(s)\), by partitioning its cube into side-\(\ell_k\) boxes. For any \(p>s\) their count times \(\ell_k^p\) tends to zero by the displayed lengths. Partition every probability by this cover. Cauchy–Schwarz gives mass of near pairs at least the reciprocal cover count, proving that \(I_p\) is infinite.

For uniform thickness when \(\theta>0\), at each x and small r choose a horizontal m-box in the cube at distance \(O(r)\) from x with all side lengths comparable to r, and a vertical Cantor cylinder through the vertical coordinate whose length is comparable to r, so the entire product sits in \(B(x,r)\). Precisely, take each horizontal interval of length \(r/(4\sqrt{m+1})\) inside the cube containing the corresponding coordinate, and take the first cylinder of length at most \(r/4\), whose length is at least \(\lambda_-r/4\). Its normalized vertical tail measure has a uniform ball bound \(C(t/r)^\theta\) for \(0<t\le r\). Indeed at relative depths h the normalized cylinder lengths are bounded below by \(\lambda_-^h\), the gaps are a fixed fraction of lengths, and a ball with scaled radius between the consecutive relative lengths at h+1 and h meets \(O(1)\) subcylinders of mass \(2^{-h}\le 2(t/\ell_k)^\theta\) at depth h. The box times tail probability then has mass bound \(C(t/r)^s\), giving \(I_q\lesssim r^{-q}\) for each \(q<s\) by layer cake. If \(\theta=0,m>0\), take instead the horizontal m-box at the fixed vertical coordinate, with the same mass bound of exponent m. This proves all the claims about \(E(s)\).

## 2. A universal interaction bound that keeps every component visible

The empty jump set is realized by a ball. Otherwise enumerate \(S\) without repetitions as \(\{s_j:j\ge1\}\) (or a finite initial list). Place mutually distinct centers \(z_0,z_1,\ldots\) along a short line segment, with at most one accumulation point \(z_*\) outside the list. For an infinite list take a sequence of distinct points converging geometrically to one end of the segment, and \(z_0\) at the other end. For each center let \(\delta_i>0\) be its distance to the other centers and the designated accumulation point (if any). Take \(E_0\) to be a closed ball centered at \(z_0\) with small positive radius \(r_0\). For \(j\ge1\) let \(E_j\) be a translated scaled copy of \(E(s_j)\) inside \(\overline B(z_j,r_j)\). Choose each \(r_i<\delta_i/8\), and all radii and locations so total diameter is at most 1/2. Then distance between \(E_i,E_j\), for \(i\ne j\), is at least \(\delta_i/2\). Let K be the union plus \(z_*\) if needed; it is compact because \(r_j\to0\) in the infinite case. Each \(E_j\) is relatively open and closed in K, with positive distance from its complement.

For a distance \(0<a\le1/2\) write the continuous-in-exponent normalized kernel
\[
 k_p(a)=\begin{cases}(a^{-p}-1)/p,&p>0,\\ \log(1/a),&p=0.\end{cases}
\]
For all \(0\le p<n\), \(k_p(a)\ge\log(1/a)\ge\log2\). Put \(H_i=\sup_{0\le p\le n} k_p(\delta_i/2)<\infty\) (the finite endpoint here is a scalar kernel, not an equilibrium energy). Shrink each \(r_i\) independently so
\[
 \frac{H_i}{\sqrt{(\log2)\log(1/(2r_i))}}\le 2^{-i-2}. \tag{*}
\]
These choices do not affect the scale-invariant properties of \(E(s_i)\). A probability \(\mu\) on \(K\setminus E_j\) of finite \(k_p\)-energy \(W\) cannot charge the accumulation singleton and obeys
\(\mu(E_i)\le\sqrt{W/\log(1/(2r_i))}\), by its nonnegative self-interaction on \(E_i\). Its potential at every point of \(E_j\) is therefore at most
\[
 \sum_{i\ne j}H_i\mu(E_i)
 \le W\sum_{i\ge0}2^{-i-2}\le W/2
\]
by \(W\ge\log2\) and (*). This is a uniform estimate including \(p=0\), arbitrary \(p\) close to n, and all sites j simultaneously.

Fix \(p=s_j\), and let \(\mu\) minimize \(k_p\)-energy on the compact \(K\setminus E_j\). Such a finite minimum exists because \(E_0\) is available and \(p<n\). Take any finite \(k_p\)-energy probability \(\nu\) on \(E_j\), from §1. The derivative at \(t=0\) of the energy of \((1-t)\mu+t\nu\) equals \(2(I_{k_p}(\mu,\nu)-W)\le-W<0\). Hence the minimum on K is strictly smaller and \(C_p(K)>C_p(K\setminus E_j)\). For every \(q>p\) the vanished capacity of \(E_j\) makes \(C_q(K)=C_q(K\setminus E_j)\): any finite q-energy measure gives it zero mass, since a positive restriction could be normalized to a finite-energy probability there. This already gives a strict right jump, and the next paragraph identifies its exact right limit.

If \(p\in[0,n)\setminus S\), any finite p-energy probability on K is carried by the ball and components whose critical exponent exceeds p. Indeed all components of lower critical exponent are p-polar (ignore the absent equal case) and the singleton is also polar. At each point in the remaining components (and the ball) §1 gives local thickness at some exponent strictly between p and the component's dimension. Thus the right-continuity theorem in our sibling manuscript applies to the p-equilibrium probability. The same argument at \(p=s_j\) applies to \(K\setminus E_j\) since the equal component has been removed and all other \(s_i\) are distinct. This identifies \(\lim_{q\downarrow s_j} C_q(K)=C_{s_j}(K\setminus E_j)\), and proves there are no extra jumps.

## 3. Scope / priority

Clark–Laugesen, [Riesz capacity: monotonicity, continuity, diameter and volume](https://arxiv.org/pdf/2406.10781#page=5), p.5, explicitly gives an isolated right-jump example at zero, following Carleson: a dimension-zero compact set can have positive logarithmic capacity and zero higher capacities. Its existence is classical, and the layer-cake capacity/Frostman mechanism in §1 is standard. The new point is to prescribe *any* countable set of critical exponents, without extra jumps and while preserving a full-dimensional interior and positive capacities at all \(p<n\). Their later [Riesz Energy Deformation Through Insulated Strips](https://doi.org/10.1007/s00365-026-09798-9), §2, recalls that right jumps are possible; it does not supply this prescription. Exact-phrase and combined kernel-exponent/continuity searches found no earlier prescription theorem. The construction is part of the same exponent-continuity research package, not a Pólya–Szegő or capacity-ratio result.
