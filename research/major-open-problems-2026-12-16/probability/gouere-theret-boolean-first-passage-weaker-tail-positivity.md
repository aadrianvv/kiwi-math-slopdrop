# Positive Boolean first-passage speed under a strictly weaker tail hypothesis

For a Poisson–Boolean union in \(\mathbb R^d\), \(d\ge2\), driven by a finite radius measure \(\nu\), use the metric \(T_\nu\) that charges only Euclidean length outside the union, and let \(m(\nu)\) be its time constant. Set
\[
  \beta=\frac{2}{d+1},\qquad \alpha=\frac{d+1}{2d},\qquad
  J_d(\nu)=\int_0^\infty \big[\nu([x,\infty))\big]^\beta
                         x^{(d-1)/(d+1)}\,dx .
\]
Then, if \(J_d(\nu)<\infty\),
\[
 m(\nu)>0
 \quad\Longleftrightarrow\quad
 \mathbb P\{S(0,r)\text{ is connected to }S(0,2r)\text{ in the Boolean union}\}
                         \longrightarrow0 .                         \tag{1}
\]
This extends [Gouéré–Théret (2017), Theorem 2](https://arxiv.org/pdf/1610.05901#page=5), which makes the same assertion under the strictly stronger \(\int_0^\infty\nu([x,\infty))^{1/d}dx<\infty\). For instance, tails of order \(x^{-d}(\log x)^{-p}\) with \((d+1)/2<p\le d\) satisfy the new criterion but not the old one. The converse in (1), positive time constant implying vanishing annular crossing probabilities, is from that paper and needs no greedy-tail assumption. The new step is the other direction under \(J_d<\infty\). In general finite \(d\)-th moment alone does not suffice, by [the separate lacunary-layer construction](gouere-marchand-boolean-first-passage-zero-subcritical.md). We do not assert necessity of \(J_d<\infty\) for positivity.

The greedy input is the finite-scale Poisson-route estimate of [Baslingker–Spivak–Virág (2026), §2 and Remark 2](https://arxiv.org/html/2611.24341v1#S2), not a new greedy-animals theorem. Its finite-size additive largest-mark term prevents directly inserting the expectation estimate into Gouéré–Théret's supremum over all path lengths. The point here is to stop the disturbance charge at a deterministic budget, and separately rule out marks macroscopic on that budget. That permits the improvement without positing a uniform greedy-path supremum estimate.

## 1. The finite greedy input

Write \(a_j=\nu([2^j,2^{j+1}))\), \(j\in\mathbb Z\). Discretizing \(x\) on dyadic intervals gives
\[
                   J_d(\nu)\asymp_d\sum_j (2^{dj}a_j)^\beta.           \tag{2}
\]
Indeed the discretized integral is comparable to \(\sum_j (2^{dj}\nu([2^j,\infty)))^\beta\); its shell lower bound is immediate, and its upper bound follows from \((\sum b_i)^\beta\le\sum b_i^\beta\) applied to \(2^{dj}\nu([2^j,\infty))=\sum_{i\ge j}2^{-d(i-j)}2^{di} a_i\). This implies finite \(d\)-th moment (sum the first powers of shell activities, using \(\beta<1\)). It also gives the strict comparison with the old hypothesis: the old one is equivalent to summability of the same shell activities to power \(1/d<\beta\).

For a marked Poisson process with finitely many weights \(w_1>\cdots>w_q>0\), \(w_{i+1}\le w_i/2\), mark intensities \(b_i\), and rooted closed Euclidean routes of length at most \(L\) collecting each mark once, denote the maximal reward by \(N(L)\). The finite greedy estimate is
\[
 \mathbb E N(L)\le C_d L\left(\sum_i(b_iw_i^d)^\beta\right)^\alpha
                           +C_d w_1 .                               \tag{3}
\]
For clarity, here are the relevant details of the cited estimate, including the dimensional extension. Let \(e=(y-x)/|y-x|\), or any unit vector if \(x=y\). The tilt
\(K(z)=\exp[-\theta(|z|-(1-\gamma)e\cdot z)]\) has \(\|K\|_\infty=1\) and \(\|K\|_1\le C_d\theta^{-d}\gamma^{-(d+1)/2}\) for \(0<\gamma\le1\). Polar radial integration reduces the latter to \(\theta^{-d}\) times an angular integral, bounded by \(C_d\int_0^\pi u^{d-2}(\gamma+u^2)^{-d}du\). The factorial Poisson integral for inserting \(l\) distinct new marks of weight \(w\) and intensity \(b\) into an old segment of length \(R\) is at most \(e^{\theta\gamma R}(b e^{\theta w}\|K\|_1)^l\) when the exponential reward is \(\exp[\theta(wl-\text{extra length})]\): the endpoint convolution \(K^{*(l+1)}\) is at most \(\|K\|_1^l\). Choosing \(\gamma=(2C_d b e^{\theta w}\theta^{-d})^\beta\le1\) makes the sum over \(l\) at most \(2e^{\theta\gamma R}\). On an old route with \(h\) marked vertices the factorial integral for all refinements factors over edges after summing the counts on the \(h+1\) edges; global distinctness is enforced by the factorial formula before integration. The bound is \(2^{h+1}e^{\theta\gamma\ell}\) for old length \(\ell\).

For successive layers define \(c_i=(\log2)\sum_{j>i}w_j\), \(\theta_i=1/w_i\), and \(Z_i=\sum_\sigma\exp[\theta_i(\text{weight}(\sigma)+c_i h(\sigma)-\ell(\sigma))]\) over the routes of length at most \(L\) with marks from layers \(1,\ldots,i\); the empty route is included. Deleting the \(i\)-th layer cannot increase length, and the factor \(2^h\) is absorbed by \(c_{i-1}-c_i=w_i\log2\). Also \(c_i\le w_i\log2\). Conditional on old marks, the segment estimate above with new weight \(w_i+c_i\) gives
\[
 \mathbb E[Z_i\mid{\cal F}_{i-1}]
       \le 2 e^{\theta_i\gamma_i L}Z_{i-1}^{\theta_i/\theta_{i-1}},
 \qquad
 \gamma_i\le C'_d (b_i w_i^d)^\beta,
\]
using \(\sum x^p\le(\sum x)^p\) for \(p\ge1\); at the initial empty layer the last factor is one. Rescale all weights by a common factor so \(\sum_i C'_d(b_i w_i^d)^\beta=1\), ensuring every \(\gamma_i\le1\). Conditional Jensen and the recursion give \(\mathbb E[\theta_q^{-1}\log Z_q]\le L+(\log2)\sum_iw_i\le L+2(\log2)w_1\) at the normalized weights. Since \(c_q=0\), each route reward is bounded by \(L+\theta_q^{-1}\log Z_q\). Undo weight scaling to get (3). The all-zero intensity case is trivial. Applying it to marks restricted to \([\rho,\delta r]\), rounded up to dyadic upper endpoints, shows
\[
 \mathbb E N_{\rho,\delta r}(L)
 \le C_d L\left(\sum_{j:\,2^{j+1}\ge\rho}(2^{dj}a_j)^\beta\right)^\alpha
                          +C_d'\delta r .                            \tag{4}
\]
The possible dyadic endpoint atom is included in its corresponding half-open bin. The maximum rescaled size bound uses an original rounded mark at most \(2\delta r\).

## 2. Stopping disturbance charge at a deterministic path budget

Assume the annular probabilities in (1) tend to zero. Fix a large mesoscopic radius \(\rho\) later. Use [Gouéré–Théret §§3.3–3.8, Lemmas 6–10](https://arxiv.org/pdf/1610.05901#page=10). For precision the needed geometry and probability are as follows. There is a geodesic \(\pi\) from \(0\) to \(S(0,r)\) confined in \(B(0,r)\) up to its endpoint, with visits to each ball of radius \(s\) taking place in an arclength interval of length at most \(3s\) (Lemma 6; finite \(d\)-th moment guarantees a finite collection of balls hitting \(B(0,r)\)). It has a skeleton \(p_0,\ldots,p_k\), \(k=\lceil r/(20\rho)\rceil\), in chronological order, consecutive distances at most \(10\rho\) and all mutual distances at least \(10\rho\) (Lemma 7). The path portions in the disjoint balls \(B(p_j,3\rho)\), \(0\le j<k\), cross from their centers to their boundaries. A large mark is a ball of radius \(s\ge\rho\) touching such a portion. A given ball can disturb at most \(2s/\rho\) portions: points of contact in different portions are at least \(4\rho\) apart, so arclength contact times are \(4\rho\)-separated in the interval of length at most \(3s\) (Lemma 8).

Discard balls of radius at least \(\rho\) to define the local good-site tests. Approximate each \(p_j\) by a lattice point \(q_j\) within \(\rho\) on a sufficiently fine lattice scaled by \(\rho\). A site \(q_j\) is good if the truncated passage time between its spheres of radii \(\rho,2\rho\) is at least \(a>0\). Such a passage can be restricted to the annulus and uses only centers within \(3\rho\). The full-model annular time is strictly positive in the absence of an occupied crossing almost surely, by the finite-ball minimum and absence of tangencies; see the footnote to their (11). By first choosing \(\rho\) large and then \(a>0\) small, the good-site probability is at least \(1-\varepsilon\), with \(\varepsilon\) arbitrarily small. For a fixed admissible discretized skeleton, the good-site tests are independent since the \(q_j\) are at least \(8\rho\) apart. There are at most \(C_d^k\) admissible sequences starting at zero, with steps at most \(12\rho\). A union bound using \(2^k\varepsilon^{k/2}\) for a fixed sequence then gives that every skeleton has at least \(k/2\) good sites with probability \(1-o(1)\). A good site ensures charge at least \(a\) in its portion of the path unless a large ball disturbs it. Indeed the path from \(p_j\) to its \(3\rho\)-sphere traverses the annulus at \(q_j\), and the actual and truncated charges agree there if undisturbed.

The chance that any ball of radius \(>\delta r\) intersects \(B(0,r)\) is at most
\[
 C_d(1+1/\delta)^d\int_{\delta r}^\infty s^d\nu(ds)=o(1)
\]
for each fixed \(\delta>0\). On its complement, if total radii of distinct disturbing balls reach \(k\rho/8\), take a subcollection by stopping its running sum when reaching \(k\rho/8\). The retained total \(M\) lies in \([k\rho/8,k\rho/8+\delta r]\). Assign each retained ball to one of the skeleton portions it disturbs. A route along the skeleton, detouring to each retained center from its assigned \(p_j\), and returning to zero, has length at most \(20 k\rho+8M\): each detour goes a distance at most \(s+3\rho\le4s\) each way. Shortcut all unmarked waypoints while retaining the ordered distinct centers and zero endpoints. For all sufficiently large \(r\), this length is at most \(4r\) when \(\delta\le1/40\); the reward is at least \(k\rho/8\ge r/160\). Hence such a disturbance charge implies \(N_{\rho,\delta r}(4r)\ge r/160\).

Use (4) and Markov. First choose \(\delta>0\) small enough to make its largest-mark contribution divided by \(r/160\) less than \(1/8\). Then choose the fixed \(\rho\) large enough for a contribution below \(1/8\) from the dyadic tail in (4), and for the good-site tests. The probability of a large disturbance charge is at most \(1/4+o(1)\). On the complementary event, at most \(2M_{\rm all}/\rho<k/4\) skeleton portions are disturbed, whereas at least \(k/2\) are good with probability \(1-o(1)\). Thus \(T_\nu(0,S(0,r))\ge ak/4\ge(a/(80\rho))r\) with probability bounded away from zero. The deterministic shape limit of Gouéré–Théret Theorem 1 forces \(m(\nu)>0\).