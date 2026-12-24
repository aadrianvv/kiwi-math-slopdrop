# Aldous's fixed-city area dynamics converge, but can have exponentially many limiting states

Let \(Q=[0,1]^2\), let \(x_i\) be finitely many distinct interior sites, and let \(z_i\) be positive shares with \(\sum_i z_i=1\). A site wins \(y\in Q\) when its score \(z_i^\alpha |y-x_i|^{-\beta}\) is maximal. Write \(A_i(z)\) for the area it wins, and consider
\[
 \dot z_i=A_i(z)-z_i. \tag{1}
\]
This is [Aldous's fixed-city system, technical notes dated 25 April 2007, §6.4, p. 40](https://www.stat.berkeley.edu/~aldous/Research/OP/cities-notes.pdf#page=40). In the balanced regime \(0<\alpha<1,\ \beta>2\alpha\), Conjecture 32(b) asserts convergence to a positive limit *independent of the initial shares*. This concerns fixed sites with no founding, not the separate stochastic process of Aldous–Huang.

**Theorem.** Whenever \(\beta>2\alpha>0\), every solution of (1) starting at positive shares converges to a positive equilibrium. For every \(k\ge1\) and positive integers \(m_1,\ldots,m_k\) with \(\sum_j m_j\ge2\), there is a nonempty open set of configurations of \(\sum_jm_j\) distinct sites with at least \(\prod_jm_j\) distinct positive equilibria. Moreover there are \(\prod_jm_j\) nonempty open sets of initial shares whose resulting limits belong to pairwise disjoint compact sets. In particular \(2k\) cities can yield \(2^k\) separated classes of limits, robust under site perturbations. Thus convergence and positivity in Conjecture 32(b) hold, but independence is false for every parameter pair in its range.

**Prior scope.** The protected-neighborhood mechanism occurs in [Aldous's notes](https://www.stat.berkeley.edu/~aldous/Research/OP/cities-notes.pdf#page=9), and [Kriebel, 15 October 2026](https://aleckriebel.com/research/fixed-city-quantitative-persistence/) proves global well-posedness and a quantitative persistence bound for the fixed-city model in this regime. Kriebel explicitly leaves convergence and initial-state independence unresolved. [Ferudun, 14 October 2026, §8](https://eulersolve.org/papers/amr-096-0023/paper.pdf?v=319a8f49e0c4#page=13) refutes the different stochastic Conjecture 1(b),(c) in an unbalanced parameter range, and treats fixed-city Conjecture 32(a) there. Neither is claimed here. Searches for Conjecture 32(b), the potential, and multiple limiting equilibria did not locate a matching result.

## 1. A potential and positive persistence

Put \(p=\alpha/\beta\in(0,1/2)\). For any site list \(x=(x_i)\), including temporary coincidences, define the continuous function on the closed simplex
\[
 F_x(z)=\int_Q \max_i\{\log z_i-p^{-1}\log|y-x_i|\}\,dy. \tag{2}
\]
A zero share contributes \(-\infty\); the finitely many site positions can be ignored under the integral. The integrand is pointwise continuous in \(z\) for \(y\) outside that set. At least one share is at least \(1/n\) for \(n\) sites, furnishing a uniform finite lower bound; the positive parts of finitely many log-distance singularities give an integrable upper bound. This proves the claimed continuity.

If all shares and all intersite distances are positive, pairwise ties occur on circles or lines, hence have zero area. Extending (2) to the positive orthant and differentiating its pointwise maximum then gives
\[
 \partial_i F_x(z)=A_i(z)/z_i. \tag{3}
\]
On any compact positive box, the parameter variation of each logarithm is uniformly Lipschitz and the winning indicators converge almost everywhere when the shares converge. Dominated convergence justifies the differentiation and continuity of the derivatives. Formula (1) now yields
\[
 \frac{d}{dt}F_x(z(t))=\sum_i\frac{(A_i(z)-z_i)^2}{z_i}\ge0. \tag{4}
\]

For clarity, local Lipschitz regularity of \(A_i\) follows from the comparison functions \(h_{ij}(y)=\log|y-x_i|-\log|y-x_j|\). On a compact positive share range, their relevant thresholds \(p\log(z_i/z_j)\) lie in a bounded interval. The corresponding level bands stay a positive distance from the two sites, and \(|\nabla h_{ij}|=|x_i-x_j|/(|y-x_i||y-x_j|)>0\) there. Finitely many local submersion charts bound the area of a threshold band by a constant times its width. The change in any winning set is contained in a union of these bands. The equation preserves mass one, because \(\sum_i A_i=1\); also \(\dot z_i\ge-z_i\), so no finite-time boundary approach is possible and the solution is unique and global. On a disk about \(x_i\) of radius \(c_i z_i^p\), with \(c_i\) sufficiently small depending on the distance to the boundary and the other sites, site \(i\) beats every site \(j\): \(|y-x_i|\le z_i^p|y-x_j|\le (z_i/z_j)^p |y-x_j|\). Thus \(A_i(z)\ge a_i z_i^{2p}\) for some \(a_i>0\). For \(2p<1\), the scalar inequality \(\dot z_i\ge a_i z_i^{2p}-z_i\) gives a fixed positive floor along each trajectory. This is the persistence mechanism credited above.

## 2. Every positive trajectory converges

Here are the inputs for applying [Cluckers–Miller, Theorem 1.3](https://arxiv.org/pdf/0911.4373#page=3) and [Kurdyka, Theorem 2](https://www.numdam.org/article/AIF_1998__48_3_769_0.pdf#page=10). On any bounded positive share box with closure away from zero, the functions \(z_i^p\) are restrictions of real-analytic functions (also for irrational \(p\)). Each winning cell in the joint variables \(z,y\), with a fixed lowest-index convention for ties, is globally subanalytic: compare \(|y-x_i|^2 z_j^{2p}\) with \(|y-x_j|^2 z_i^{2p}\). Formula (2) is the integral over \(y\) of a constructible function in the sense of Cluckers–Miller, namely the sum of cell indicators times \(\log z_i-p^{-1}\log|y-x_i|\), zero outside \(Q\). The distances can be assigned the value 1 at their single zero for the logarithms, without changing the integral. The logarithms are of positive globally subanalytic functions, and the integrals are finite. Their theorem makes \(F_x\) constructible on this box, hence definable in the o-minimal structure \(\mathbb R_{\mathrm{an},\exp}\).

Set \(u_i=2\sqrt{z_i}\) and extend the potential radially by
\[
 G_x(u)=F_x\big((u_i^2/\|u\|^2)_i\big).
\]
By the positive floor one may restrict \(u\) to a bounded definable open neighborhood of the entire trajectory where the normalized shares stay in a box as above and remain positive. The function \(G_x\) is \(C^1\) and definable there. Along \(\|u\|=2\), equations (1) and (3) give
\[
 (\nabla G_x(u))_i=\frac{u_i}{2}\big(A_i(z)/z_i-1\big)=\frac{\dot z_i}{\sqrt{z_i}}=\dot u_i.
\]
Thus it is an ordinary Euclidean gradient trajectory for \(G_x\), or a negative gradient trajectory for \(-G_x\), on that bounded definable open set. Kurdyka's theorem gives finite length. It converges to a point with all shares positive, and continuity of the autonomous vector field forces the limit to be an equilibrium: otherwise a fixed component of the velocity would be bounded away from zero eventually.

## 3. Choosing which city survives at each hub before separating the sites

Two facts about (2) hold without using definability. First, if no positive share is present at some site \(a\) whose location differs from all positive-share sites, such a state is not a local maximum. Give an unused label at \(a\) share \(\epsilon\), scaling all old shares by \(1-\epsilon\). The old log-maximum changes by \(\log(1-\epsilon)\). On a disk about \(a\) of radius \(c\epsilon^p\), the old log-maximum is bounded above independently of \(\epsilon\) as the other positive-share sites stay a fixed distance away. The new site's log-score is at least \(-p^{-1}\log c\), exceeding that upper bound by 1 if \(c>0\) is small. Thus the potential change is at least \(\log(1-\epsilon)+c'\epsilon^{2p}>0\) for all sufficiently small \(\epsilon>0\).

Second, if a list \(x_i'\) approaches \(x_i\), then uniformly over all shares (including zero shares),
\[
 \left|F_{x'}(z)-F_x(z)\right|\le p^{-1}\sum_i
 \big\|\log|\cdot-x_i'|-\log|\cdot-x_i|\big\|_{L^1(Q)}\longrightarrow0. \tag{5}
\]
This follows by bounding the difference of maxima over the positive-share labels by a maximum of the individual differences; translation is continuous in \(L^1\) for the locally integrable logarithm restricted to a large fixed disk.

Now choose \(k\) distinct interior hubs, and initially coincide \(m_j\) labeled sites at hub \(j\). Every global maximizer has positive total share at every hub by the first fact. It has only one positive label at each hub: combining two positive shares at one label of maximal share increases that hub's previous largest share, leaves all other hubs unchanged, and strictly raises the integrand on a disk of positive area where the hub already won. Each choice of one label per hub occurs among global maximizers, since permutations within a hub preserve (2). Their hub-share vectors are exactly the maximizing vectors of the \(k\)-site potential obtained by aggregating shares at the hubs. This compact maximizing set is wholly in the positive simplex, again by the first fact, so one common positive lower bound on its hub shares works for every choice.

For each choice \(\sigma\), take a relatively open neighborhood \(U_\sigma\) of its compact maximizing set in the simplex, with all closures pairwise disjoint. For example choose a sufficiently small \(\delta>0\) and require that each chosen share exceed \(2\delta\) and every other share be less than \(\delta\). If \(M\) is the common global maximum, compactness gives a gap \(\eta>0\) between \(M\) and the maximum outside \(\bigcup_\sigma U_\sigma\). Separate all sites by distinct sufficiently small interior perturbations. By (5) the new potential lies within \(\eta/4\) of the old one uniformly on the simplex, so the level \(a=M-\eta/2\) lies above all values outside the neighborhoods and below some values in each neighborhood. This remains true on a nonempty open set of distinct placements.

For each \(\sigma\), the compact set \(\overline U_\sigma\cap\{F_{x'}\ge a\}\) is contained in \(U_\sigma\). It contains positive-share initial points of value \(>a\) by continuity and density of positive shares. By (4) their trajectories never leave this compact set; in particular the limit from §2 lies there. This gives pairwise separated accumulation sets already without §2, and pairwise separated actual limits with it. Maximizing \(F_{x'}\) on \(\overline U_\sigma\) also gives a positive interior equilibrium: the maximum is attained inside \(U_\sigma\); it cannot have zero coordinates since all sites are now distinct and the first fact applies. Its constrained stationarity in (3) forces \(A_i=z_i\). Thus every pattern contributes its own equilibrium and an open set of initial states with separated eventual behavior, proving the theorem.
