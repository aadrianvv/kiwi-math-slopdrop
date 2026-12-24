# Local sign defects on a transient torus: a beta magnetization law and the Aldous–Fill covariance constant

**Source and scope.** Aldous and Fill, *Reversible Markov Chains and Random Walks on Graphs*, [§14.4, Example 14.28](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch14.S4.html), [book p.480 figure](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=480), switch the two parallel sides of one square in an even torus to its two diagonals. They state that far-defect adjacent stationary covariance tends to \(-1\) in \(d=2\) and to an unspecified \(\beta(d)>-1\) in \(d\ge3\), without details. Here the exact transient-dimensional constant and a full beta limit for the staggered magnetization are obtained, for arbitrary fixed finite signed defects in \(d\ge3\). The planar adjacent limit stated by Aldous–Fill has the elementary local proof below; no planar magnetization claim is made in this manuscript. This is the sparse switch of Example 14.28, not the dense two-cycle construction of Example 14.27, whose separate magnetization analysis is already in the project.

**Theorem.** On \(\mathbb Z^d\), \(d\ge3\), start with rate-one nearest-neighbour walk with edge rates \(q^0_{xy}=1/(2d)\) and positive edge signs. Change a fixed finite collection of symmetric nonnegative rates and signs, with both endpoints of every changed bond in a fixed finite set \(D\). Assume the resulting graph of positive rates is connected and has a positive-rate cycle of sign product \(-1\). Apply exactly these changes on \((\mathbb Z/m)^d\), for all sufficiently large \(m\). A signed voter update at \(x\) uses \(y\) at rate \(q_{xy}\) and replaces \(\eta(x)\in\{\pm1\}\) by \(\sigma_{xy}\eta(y)\). Let \(M_m=m^{-d}\sum_x\eta(x)\) under any stationary distribution. Define, on the infinite *modified* underlying rate graph,
\[
h(v)=\mathbb E_v\!\left[\prod_{\text{all traversed bonds}}\sigma\right],
\qquad \lambda=2\sum_v q_v^-h(v),\qquad
q_v^-=\sum_{y:\sigma_{vy}=-1}q_{vy}.
\]
The product has finitely many negative factors almost surely. Set \(G_d(x)=\sum_{j\ge0}P_0(S_j=x)\) for ordinary discrete-time nearest-neighbour walk on \(\mathbb Z^d\), and \(\gamma_d=1/G_d(0)\). Then \(\lambda>0\), and
\[
  M_m\ \Rightarrow\ 2B-1,\qquad
  B\sim{\rm Beta}\bigl(\lambda/(2\gamma_d),\,\lambda/(2\gamma_d)\bigr).       \tag{1}
\]
For every sequence of ordinary nearest-neighbour edges \((x_m,y_m)\) with torus distance to \(D\) tending to infinity, the stationary signed covariance tends to \(1-\gamma_d\lambda/(\gamma_d+\lambda)\).

In the original antivoter example, put \(D=\{0,e_1,e_2,e_1+e_2\}\), remove the two \(e_2\)-parallel sides and add the two diagonals. Gauge by \(\eta(x)=(-1)^{\sum_i x_i}\xi(x)\), where \(\xi\) is the original antivoter spin, so only the two diagonals have negative sign. Put
\[
 C_d=G_d(0)+2G_d(e_1)+G_d(e_1+e_2).
\]
Then \(\lambda=4/(d+C_d)\). In particular the beta parameter in (1) is \(2G_d(0)/(d+C_d)\), and the original **ungauged** adjacent covariance limit is
\[
                      \boxed{\beta(d)=-1+\frac{4}{d+C_d+4G_d(0)}} .        \tag{2}
\]
The magnetization in (1) for the antivoter is the staggered one, not the raw sum of its spins. A single overall clock rescaling (the book also uses rate one across all sites together) has no effect on stationary laws.

## 1. Mixing and early events

Write \(N=m^d\) and \(t_m=m^2(\log m)^2=o(N)\). Both the modified and ordinary torus underlying chains converge to uniform in total variation at time \(t_m-R\), uniformly over all starts for each fixed \(R\). Indeed, each changed/deleted ordinary edge can be replaced by a fixed positive-rate path in the infinite modified graph, which embeds for large \(m\). Squaring differences along paths compares counting-measure Dirichlet forms, \(\mathcal E^0\le C\mathcal E\), and the ordinary Fourier gap is \(\asymp m^{-2}\). The TV estimate is at most \(\sqrt N e^{-c(t_m-R)/m^2}/2\). It also applies to every fixed number of independent walkers by the product bound.

For an ordinary rate-one or rate-two walk on the torus, the Fourier kernel gives \(\sup_{x,y}p_s(x,y)\le C((1+s)^{-d/2}+N^{-1})\). Indeed the eigenvalues at the symmetric representatives of \(2\pi z/m\) are bounded below by \(c|z|^2/m^2\), and summing the exponential with the zero mode separated gives the estimate. The probability of hitting a fixed finite set during \([R,t_m]\) is bounded by the expected occupation in \([R,t_m+1]\) times a fixed constant: condition at the first hit and count the subsequent holding interval truncated at length one. Thus it is \(O((1+R)^{1-d/2}+t_m/N)\). From a start with torus distance to \(D\) tending to infinity the probability of hitting \(D\) before \(t_m\) tends to zero: split at fixed \(R\), use the fixed-time Poisson jump tail before \(R\), then let \(R\to\infty\). The same estimates hold up to the first entrance for the modified walk, since outside \(D\) the rates agree.

The infinite modified walk is transient: outside a sufficiently large box the chance to ever hit \(D\) tends to zero by the analogous infinite-lattice Fourier and Poisson estimates. From every visit to \(D\) a fixed path can reach a point with this hit probability less than \(1/2\), with a uniformly positive probability over the finite \(D\); applying the Markov property to the resulting successive trials gives only finitely many visits. For a fixed starting \(v\in D\), the sign on the modified torus after time \(R\) differs from its sign up to \(t_m\) with probability tending to zero in the order \(m\to\infty\), \(R\to\infty\). To see this, stop at first exit from a fixed box of radius \(L\) about \(D\). Its probability of taking longer than \(R\) tends to zero as \(R\to\infty\), since the killed chain is a fixed finite chain and exits almost surely, identical for large \(m\). After exit, a return to \(D\) before \(t_m\) has probability uniformly tending to zero as \(L\to\infty\), by the preceding hit estimate (choose the fixed short cutoff first and then \(L\)). Finite-time paths from fixed \(v\) also couple with the infinite ones with error tending to zero for fixed time.

For independent underlying walkers with at least one of a pair initially uniform, the probability of any equality before \(t_m\) is \(O((1+t_m)/N)\). At time zero use probability \(1/N\). Count jumps into equality afterwards, using symmetry and the bounded total rate: at a jump of either coordinate the intensity integrated under the independent marginals is at most \(C/N\) when the other coordinate, or the jumping coordinate, is uniform. A walker initially uniform similarly traverses a negative bond with probability \(O(t_m/N)\).

## 2. Two local inputs for the exact stationary moment equation

Let \(f_k(x_1,\ldots,x_k)=\mathbb E_{\rm stat}\prod_i\eta(x_i)\), including repeats, and let \(a_{k,m}=N^{-k}\sum f_k=\mathbb E M_m^k\), with \(a_{0,m}=1\). On distinct positions \(L^\sigma_k f_k=0\), where \(L^\sigma_k=\sum_i L_i^\sigma\) and \(L^\sigma f(x)=\sum_y q_{xy}(\sigma_{xy} f(y)-f(x))\). On equal coordinates the two copies cancel. Equivalently, on any time interval one can evaluate \(f_k\) by launching independent ghost walks, deleting two walkers on collision, and multiplying by the signs of traversals of all walkers before their deletion. This follows either from the signed voter graphical construction and cancellation of equal spin factors, or from the displayed generator relation and the bounded martingale given by current signed \(f_{\#\text{ alive}}\). If initial coordinates repeat, cancel in pairs at time zero. Surviving walkers always use their own independent ghost paths.

First, if \(U_2,\ldots,U_k\) are independent uniform vertices and \(v\) is fixed in \(D\), then
\[
           \mathbb E f_k(v,U_2,\ldots,U_k)=h(v)a_{k,m}+o(1).               \tag{3}
\]
Evaluate at \(t_m\); with probability \(1-o(1)\) no collision occurs and the uniform walkers have no negative traversals, by §1. Keep only the first walk's sign up to fixed \(R\) at the cost just established in the ordered limits. Conditional on the entire history up to \(R\), the unconditioned independent ghost continuation mixes to uniform product at \(t_m\). Its expectation of \(f_k\) is \(a_{k,m}+o(1)\) uniformly over that history. Let \(m\to\infty\) followed by \(R\to\infty\).

Second, if \((x_m,y_m)\) is an ordinary adjacent pair escaping \(D\), then
\[
 \mathbb E f_k(x_m,y_m,U_3,\ldots,U_k)
 =(1-\gamma_d)a_{k-2,m}+\gamma_d a_{k,m}+o(1).                            \tag{4}
\]
The \(k-2\) independent uniform walkers produce no other collisions or signs up to \(t_m\) with probability \(1-o(1)\). The pair sees only ordinary rates/signs up to \(t_m\) except with probability \(o(1)\). Its difference is then a rate-two nearest-neighbour walk; the probability of meeting in \([R,t_m]\) is \(O((1+R)^{1-d/2}+t_m/N)\) by the occupation estimate. Classify just by whether the two ghosts meet by \(R\) (delete both if so), then mix the remaining unconditioned ghost walks from \(R\) to \(t_m\), as above. The infinite probability of not meeting is \(\gamma_d\): from a neighbour it equals the escape probability after the first step from zero, hence the reciprocal Green value. For the average of (4) over adjacent directed edges the error is still \(o(1)\), by selecting a growing excluded distance to a fixed finite \(D\) with \(o(N)\) nearby sites. All arguments bound errors independently of the choice of stationary law. In \(d=2\), for the adjacent *limiting* covariance alone, use the same local coupling up to a fixed \(R\); the ordinary walks meet eventually by recurrence, so for any escaping adjacent pair \(f_2\to1\), without a macroscopic mixing statement.

## 3. Flux balance over all tuples

Summation with counting measure in all coordinates, normalized by \(N^k\), gives by the symmetry of rates and signs the identity
\[
 N\,\mathbb E_{\rm unif} L_k^\sigma f_k
  =-2k\sum_v q_v^-\,\mathbb E f_k(v,U_2,\ldots,U_k).
\]
For \(k\ge2\) the summand vanishes off the coincidence diagonals. Tuples on two or more distinct pair-equality events have uniform probability \(O_k(N^{-2})\); since the summand is bounded by a fixed \(k\)-dependent constant their scaled contribution is \(o(1)\). On a diagonal with just one pair equal at \(x\), all other coordinates sum to \(L_{k-2}^\sigma f_{k-2}=0\) (and the same cancellation remains true even if one of those coordinates jumps into \(x\)). The two equal coordinates contribute
\[
    2\sum_y q_{xy}\left[\sigma_{xy} f_k(x,y,\mathbf z)-f_{k-2}(\mathbf z)\right].
\]
Under the uniform law conditioned only on the indicated pair equality, \(x,\mathbf z\) are iid uniforms; all additional ties just excluded change this expectation by \(O_k(1/N)\). The finitely many exceptional directed edges also contribute only \(O_k(1/N)\). Using (3) and (4) and the probability \(1/N\) of each pair equality yields
\[
        -k\lambda a_{k,m}
       =k(k-1)\gamma_d(a_{k,m}-a_{k-2,m})+o(1).                           \tag{5}
\]
The stationary one-point function is exactly zero: \(L^\sigma f_1=0\), its nonnegative signed energy vanishes, and a negative cycle forces \(f_1=0\) at every vertex by connectedness. Thus the limits of all odd moments are zero. With \(a_{0,m}=1\), (5) gives the even-moment ratio \((k-1)/(k-1+\lambda/\gamma_d)\). This is the ratio for density proportional to \((1-z^2)^{\lambda/(2\gamma_d)-1}\) on \((-1,1)\), by the beta integral. Compact moment determinacy proves (1); (4) with \(k=2\) gives the covariance.

## 4. Positive defect coefficient and its explicit square-switch value

On the infinite modified rate graph, stop at first exit from a growing box, with \(h_L(x)\) the expected stopped sign and \(h_L=1\) outside. It is signed harmonic inside the box. Transience and finitely many negative crossings give \(h_L\to h\) pointwise, and \(h\to1\) at spatial infinity by the hit estimate. In counting measure, the signed Dirichlet form is
\[
 \mathcal E^\sigma(f,g)=\sum_{\{x,y\}}q_{xy}(f(x)-\sigma_{xy}f(y))(g(x)-\sigma_{xy}g(y)).
\]
Since \(h_L-1\) is supported inside the box and \(\mathcal E^\sigma(h_L,h_L-1)=0\), one has \(\mathcal E^\sigma(h_L,h_L)=\mathcal E^\sigma(h_L,1)=2\sum_v q_v^-h_L(v)\). Choose a fixed vertex far enough that \(h(x)>1/2\) and a fixed closed walk based there with sign \(-1\), obtained by going to a negative cycle, around it, and back. Telescoping differences with the running signs, then Cauchy–Schwarz, bounds \(4h_L(x)^2\) by a finite constant times \(\mathcal E^\sigma(h_L,h_L)\), also accounting for repeated bonds by their finite multiplicity. Therefore \(\lambda>0\).

For the square switch, the two coordinate reflections in the centre of \(D\) preserve the whole signed graph and act transitively on its four corners. Write \(h_*\) for the common value. The ordinary rate-one modified Laplacian satisfies \(Lh=(h_*/d)\mathbf 1_D\). In fact \(Lh=L^0 h\), since all switched bonds have both endpoints in \(D\), where \(h\) is constant. The bare full Green potential \(G^0\mathbf 1_D\) tends to zero, and \(h\to1\). Hence \(1-h=(h_*/d)G^0\mathbf 1_D\) by the maximum principle for a harmonic function tending to zero. This continuous-time rate-one Green equals the discrete Green by unit mean holds. At a corner it has value \(C_d\), so \(h_*=d/(d+C_d)\), and \(\lambda=4h_*/d=4/(d+C_d)\). The original picture has a negative cycle, since one added diagonal plus an ordinary detour avoiding the two removed sides has sign \(-1\). Finally the two original ungauged spins at a far ordinary edge have opposite gauge multipliers. This proves (2).

**Related primary work.** [Cox, 1989](https://www.stat.berkeley.edu/~aldous/260-FMIE/Papers/cox_1989.pdf) and [Cox–Greven, 1990](https://doi.org/10.1007/BF01277982) give coalescing-time and Wright–Fisher finite-size results for the *unperturbed* voter model. [Gantert–Löwe–Steif, 2005](https://www.numdam.org/article/AIHPB_2005__41_4_767_0.pdf), especially Corollary 1.1 and §§3–6, give the signed-path duality and nonergodicity for an *infinite* transient graph with finitely many negative bonds. [Maillard–Mountford, 2013](https://www.numdam.org/article/AIHPB_2013__49_1_13_0.pdf) primarily concerns infinite-graph signed-voter ergodicity and proves a general characterization. The present finite-volume stationary limits, with a fixed local defect and its microscopic sign-clustering correction \(\lambda\), are different. Targeted searches for finite torus sparse signed defects, stationary magnetization and this specific Aldous–Fill example found no exact prior for (1) or (2).
