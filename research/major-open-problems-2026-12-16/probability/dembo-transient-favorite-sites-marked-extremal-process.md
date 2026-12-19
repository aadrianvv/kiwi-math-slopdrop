# The temporal, spatial and excursion marks of transient favourite sites

**Research draft, 19 December 2026.** [Dembo's 2005 Saint-Flour lectures, Open Problems 6–7, printed p. 11](https://doi.org/10.1007/11429579_1) and [ICM 2006, Open Problem 2.1, second and third bullets, printed p. 538](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2006.3/ICM2006.3.ocr.pdf#page=548) ask for the evolution of the favourite sites and for the dimension dependence of the time span between their first and last visits. We give deterministic-time birth and excursion-duration marks for the exact lattice-phase extremal process, jointly with the full rescaled trajectory, and derive the finite-dimensional law of the whole favourite-site set at deterministic macroscopic times. No assertion here covers dimensions one or two or the separate all-time question about the maximum number of ties.

**Priority and scope.** [Jego, *Thick points of random walk and the Gaussian free field*, EJP 25 (2020), no. 32, Theorems 1.2.1–1.2.3 and Remark 1.2.1, PDF pp. 5–6](https://arxiv.org/pdf/1809.04369#page=5), DOI [10.1214/20-EJP433](https://doi.org/10.1214/20-EJP433), already proves the spatial extremal Poisson process with Brownian occupation intensity and the centred maximum **up to box exit**, explicitly explaining the geometric, lattice-phase version in discrete time. Its §4 already uses high-site localization. The deterministic-time unmarked law below is an analogue of that result, not a first Poisson or Gumbel law for higher-dimensional favourite sites. The contributions here are the temporal birth process and exact return-span laws, the joint path and multiple deterministic-horizon marks, and their short-block derivation. Jego's statement does not give the birth times or excursion marks, and his Remark 1.1.1 about deterministic horizons applies to his planar first-order theorems instead. [Erdős–Taylor, Theorem 13](https://combinatorica.hu/~p_erdos/1960-17.pdf) already gives the a.s. leading order of the maximum. [Csáki–Földes–Révész–Rosen–Shi 2005, Eq. (4.1)](https://www.renyi.hu/~csaki/pdf/frequently.pdf) gives the two-site geometric estimate used below, and [Hao–Li–Okada–Zheng, arXiv:2409.00995, §3](https://arxiv.org/pdf/2409.00995#page=10) also use its strict two-site exponent for all-time counts of tied favourites in transient dimensions, a different question.

## 1. Statement

Let $S$ be nearest-neighbour symmetric simple random walk on $\mathbb Z^d$, $d\ge3$, from 0, and let $\tau$ be its first strictly positive return time to 0. Put $r=\Pr(\tau<\infty)\in(0,1)$, $\gamma=1-r$, and $b_n=1+\lfloor\log_{1/r} n\rfloor$. Define $L_n(x)=\sum_{j=0}^n{\bf1}_{S_j=x}$ and, for visited sites, let $I_n(x)$ and $J_n(x)$ be their first and last visit times up to $n$. Write $D_n(x)=J_n(x)-I_n(x)$. Set
\[
 a_d(k)=
 \begin{cases}
 k^2,&d=3,\\
 k\log k,&d=4,\\
 k,&d\ge5,
 \end{cases}
 \qquad
 C_d=\frac{(d/(2\pi))^{d/2}}{d/2-1}.
\]
Define a probability law $\nu_d$ as follows:
\[
 \begin{array}{ll}
 d=3: & \int e^{-\lambda v}\nu_3(dv)
       =\exp[-\gamma^2 C_3\sqrt{\pi}\sqrt\lambda/r],\\
 d=4: & \nu_4=\delta_{\gamma^2 C_4/r},\\
 d\ge5: & \nu_d=\delta_{\gamma^2\sum_{j\ge0}j\,\Pr(S_j=0)/r}.
 \end{array}                                                     \tag{1}
\]
Along any subsequence with $n r^{b_n-1}\to\vartheta\in[1,1/r]$, the point process of
\[
 \left(\frac{I_n(x)}n,\ L_n(x)-b_n,\ \frac{D_n(x)}{a_d(b_n)}\right)
                                                               \tag{2}
\]
over visited sites converges, on every fixed lower-bounded height range, to a Poisson random measure $\Pi$ with intensity
\[
               du\ \otimes\left(\sum_{j\in\mathbb Z}
                   \gamma^2\vartheta r^j\delta_j\right)\otimes\nu_d(dv),
                 \qquad 0\le u\le1.                             \tag{3}
\]
It converges jointly with the interpolated walk $S_{\lfloor n\cdot\rfloor}/\sqrt n$ to an independent Brownian motion $B$ of covariance $I_d/d$ and $\Pi$. Thus a spatial mark $x/\sqrt n$ can be appended to (2); its limiting value is $B(u)$.

For any finite set of deterministic times $0<t\le1$, the complete favourite-site sets, their centred heights, birth times and duration marks at horizons $\lfloor tn\rfloor$ converge jointly: retain the atoms of $\Pi$ with $u\le t$ and take precisely those at the highest height, with the same spatial marks $B(u)$. In particular the centred maximum at horizon $\lfloor tn\rfloor$ has limiting distribution function at integer $j$
\[
                         \exp(-t\gamma\vartheta r^{j+1}).          \tag{4}
\]
All duration marks of the favourites, conditional on their limiting number and height/time information, have independent law (1). For a favourite chosen uniformly among the tied sites, its limiting birth time is uniform on $[0,t]$, independent of the height and the span mark. This gives first-to-last spans of typical order $(\log n)^2$, $\log n\log\log n$, and $\log n$, respectively (with the exact constants and random law obtained by using $a_d(b_n)$). Counting visit times from 1 rather than 0 only changes the origin, which has finite total local time almost surely.

## 2. Return law and the two-site gap

From a first visit to any site, the eventual number $M$ of visits including that first one has
\[
              \Pr(M=m)=\gamma r^{m-1},\qquad m\ge1.
\]
Given $M=m$, the span of all its visits is a sum of $m-1$ independent copies of $Q$, the law of $\tau$ conditional on $\tau<\infty$. Both statements are exact by the strong Markov property. Fix any $q\in(0,1/2)$. The bound $\Pr(\tau=j)\le\Pr(S_j=0)\le C(1+j)^{-d/2}$ gives $\mathbb E Q^q<\infty$. Subadditivity of the $q$-th power and the geometric residual number of visits yield
\[
    \Pr(\text{eventual span}>u\mid M\ge k)
                      \le C(k+1)u^{-q}.                         \tag{5}
\]

Here are the sharper mark laws. If $R$ is the last visit time to the origin for the walk from zero, its law is $\Pr(R=j)=\gamma\Pr(S_j=0)$, including $j=0$. The parity local central limit theorem gives $\Pr(R>t)\sim\gamma C_d t^{1-d/2}$ (the factor two in the return probability cancels the even-time mesh). Writing $\phi_R,\phi_Q$ for the Laplace transforms, geometric summation shows
\[
                  1-\phi_Q(s)=\frac{\gamma}{r}
                                     \big(\phi_R(s)^{-1}-1\big).
\]
Using $1-\phi_R(s)=s\int_0^\infty e^{-st}\Pr(R>t)\,dt$, the small-$s$ equivalent is $\gamma C_3\sqrt\pi\,\sqrt s$ in dimension 3 for $1-\phi_R(s)$, and $\gamma C_4 s\log(1/s)$ in dimension 4. In higher dimensions it is $s\,\mathbb ER$. This yields (1) by taking the $(b_n+j-1)$-st power of $\phi_Q(\lambda/a_d(b_n))$ for each fixed integer $j$ (or the law of large numbers in the finite-mean case).

For a distinct site $y$ put $r_y=\Pr_0(T_y<\infty)\le r$: by reflection it equals the hit probability of 0 from $y$, and a walk from $y\ne0$ must first reach a neighbour of 0, all of which have hit probability $r$. The total visits to $\{0,y\}$ from 0, over infinite time including time zero, are geometric: the return probability to that two-point set is the same at its two points by reflection. Its expectation is $G(0)+G(y)=(1+r_y)/\gamma$. Hence the chance of at least $2k$ visits is at most $r_*^{2k-1}$, where
\[
                  r_*=1-\frac{\gamma}{1+r}
                       =\frac{2r}{1+r},
                \qquad r_*^2<r.                                \tag{6}
\]
This is the standard two-site formula, included to fix the counting convention.

## 3. Coupling to independent short blocks

Fix a lower height $j_0$, take $k=b_n+j_0$, and choose $h=\lfloor n^\eta\rfloor$ with small fixed $\eta>0$. Use full blocks of $h$ consecutive observation times, and trim a final incomplete block. The observations of each block relative to the starting position use disjoint increments; a new site's mark in this model records its first visit in its block, its number of visits there and its first-to-last span there. Start times of subsequent blocks differ by their full block displacements, including the final step to the next start.

Write $u_n=\lfloor\sqrt h\rfloor$. For a genuine first visit at a time $i\le n$, conditional on the past, the chance of eventual total at least $k$ is $r^{k-1}=O(1/n)$. By (5), the expected number of these eventual high sites with span $>u_n$ is bounded by $(n+1)r^{k-1} C(k+1)u_n^{-q}=o(1)$. Likewise the expected number born within the last $u_n+1$ observations of a full block or in the incomplete block is $O((nu_n/h+h)/n)=o(1)$. With probability tending to one every eventual high site born up to $n$ therefore makes all its visits in its birth block. This not only places every high site at horizon $n$ in a single block; it excludes artificial high sites that would have had an earlier visit in a different block. Such sites have eventual global height at least $k$, so obey the same all-visits-in-birth-block conclusion. Thus the original high process and the union of the block high processes agree up to an event of probability $o(1)$.

For one block, the first-visit condition at internal time $i$ has probability $\Pr(\tau>i)$ by reversing its past increments. It is independent of the future increments. Compare the block height and span with the eventual height and span from this visit, using an independent extension in distribution if needed. For $i$ at least $u_n$ from the right boundary, (5) makes the probability of discrepancy at heights at least $k$ equal to $o(r^{k-1})$. At any of the omitted right-boundary indices the same high probability is at most $r^{k-1}$. On omitting the first $u_n$ indices as well, $\Pr(\tau>i)=\gamma+o(1)$ uniformly. Consequently the expected number of marks at height $b_n+j$ with rescaled span in a fixed continuity set $A$ of $\nu_d$ is
\[
        h\gamma^2 r^{b_n+j-1}\big(\nu_d(A)+o(1)\big),
                        \qquad j\ge j_0\text{ fixed}.             \tag{7}
\]
The same computation with bounded continuous span tests holds. Its error can be taken additive $o(h/n)$ even for zero limiting mass. The expected number at any height at least $b_n+J$ is at most $h r^{b_n+J-1}$. Thus the estimate also applies to tests involving all heights above $j_0$ by first discarding a uniformly small upper tail.

## 4. Rare pairs, Brownian marks and the record process

Let $N_{\rm block}$ count sites of height at least $k$ in a block. For each distinct pair, order its two first visits in that block. Starting at the earlier time $i$, all visits of these two sites in the block occur after or at $i$, and their total is at least $2k$. The other site is within graph distance $h$ of $S_i$. Sum over the at most $h$ choices of $i$ and $(2h+1)^d$ choices of the other site's displacement, invoking (6) on the future after $i$, even allowing infinite future. This bounds the expected number of unordered pairs:
\[
          {\mathbb E}\binom{N_{\rm block}}2
                                  \le C h^{d+1}r_*^{2k-1}.       \tag{8}
\]
There is no need to sum the second discovery time: its site is fixed by the displacement and each site has one discovery. Put $\delta=2\log(1/r_*)/\log(1/r)-1>0$. With $\eta d<\delta$, summing (8) over all full blocks gives $O(n^{\eta d-\delta})=o(1)$.

The block point processes are independent. Replace each recorded birth time by its deterministic left-block time divided by $n$, at error at most $h/n$. On any fixed set of heights and for a nonnegative continuous mark test, the contribution of the block to $1-{\mathbb E}e^{-\langle f,\Pi_{\rm block}\rangle}$ differs from its test integral of $1-e^{-f}$ in expectation by at most ${\mathbb E}\binom{N_{\rm block}}2$ (the elementary product/union bounds). Use (7), sum over blocks as a Riemann sum, and use that each block has high-mark probability $O(h/n)$. The product of block transforms tends to the Poisson Laplace functional with intensity (3). Tight upper heights follow from the geometric bound after (7); tight spans at the finitely many remaining heights follow from (1) and (7). The original process then has the same limit by §3.

For the Brownian joint statement it suffices to factor the Laplace functional jointly with characteristic functions of finitely many rescaled walk positions. Retain the full-block increments in these positions; the omitted pieces at finitely many time boundaries are $o_P(\sqrt n)$ by the second moment. Each block gives a factor $U=e^{i\langle \theta,\Delta S\rangle/\sqrt n}$ and a factor $0\le V\le1$ from the marked process, with ${\mathbb E}(1-V)=O(h/n)$. Hoeffding bounds the probability $|\Delta S|>\sqrt h\log n$ by $C e^{-c\log^2 n}$, and on its complement $|U-1|=o(1)$ uniformly. Therefore
\[
 |{\mathbb E}(UV)-{\mathbb E}U\,{\mathbb E}V|
 \le {\mathbb E}\big[|U-1|(1-V)\big]
     +{\mathbb E}|U-1|\,{\mathbb E}(1-V)=o(h/n).
\]
Independence of full blocks allows these errors to be summed. Donsker tightness and convergence now yield joint Brownian independence. Evaluation of a continuous limiting path at the limiting birth marks is a continuous operation on each finite height range, giving the spatial assertion.

Finally fix any finite set of positive observation horizons $t$. The probability that the block containing $\lfloor nt\rfloor$ has any high site is $O(h/n)$, by the first moment (or by the global coupling already obtained). At the fixed lower height $j_0$, the maxima at those horizons can therefore be obtained from the complete blocks before them, with no incomplete occupation marks. The limiting birth intensity has no atom at any fixed $t$. With probability tending to one as $j_0\to-\infty$, every specified horizon has at least one mark above $j_0$, by (3). Removing the height cutoff thus gives the entire finite-dimensional favourite process, and summing (3) above an integer height proves (4). Conditional on which height is maximal and how many atoms attain it by a fixed $t$, their birth times are independent uniforms and their span marks are independent with law $\nu_d$. This proves all statements.
