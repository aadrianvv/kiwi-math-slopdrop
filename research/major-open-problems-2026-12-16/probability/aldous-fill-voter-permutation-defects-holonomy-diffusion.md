# Finite-label voter tori with a local permutation defect: holonomy and Wright–Fisher dynamics

**Scope.** This is the multitype companion to the signed-defect dynamics motivated by [Aldous–Fill, Example 14.28](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch14.S4.html). Standard unsigned finite-system diffusion results include [Chen–Choi–Cox](https://doi.org/10.1214/14-AIHP639) and, for independent mutation, [Chen–Cox](https://arxiv.org/abs/1608.05736). This is not independent mutation: an edge copy deterministically permutes the inherited type, and microscopic circuits can multiply noncommuting permutations. [Gantert–Löwe–Steif](https://www.numdam.org/article/AIHPB_2005__41_4_767_0.pdf) give the binary signed graphical model and infinite-graph ergodic results. Targeted searches for finite permutation-copy defects and their Wright–Fisher limit located no same result. The ordinary and transposition specializations are not new independent claims.

**Setting and theorem.** On \(\mathbb Z^d\), \(d\ge2\), start with ordinary nearest-neighbour edge rates \(1/(2d)\) and identity edge transports. Change finitely many symmetric nonnegative rates and attach permutations \(g_{xy}\in S_q\) of labels \(\{1,\ldots,q\}\) to oriented positive-rate bonds, with \(g_{yx}=g_{xy}^{-1}\), identity off a finite set. Assume the positive-rate graph is connected. The voter at \(x\) uses \(y\) at rate \(q_{xy}\), taking label \(g_{xy}\eta(y)\). Embed the changes in the side-\(m\) torus with \(N=m^d\). Let \(H\le S_q\) be the group of products along based closed walks, based at a fixed exterior vertex where all exterior paths can use identity transports. Put \(\Pi=|H|^{-1}\sum_{h\in H}R(h)\), where the column permutation matrix acts by \(R(h)e_i=e_{h i}\). Thus \(\Pi\) averages over each \(H\)-orbit.

Write \(X_m\) for the empirical column vector of label frequencies. From any initial laws with \(X_m(0)\Rightarrow\nu\), the paths \(X_m(b_m t)\) converge in Skorokhod \(J_1\) to the continuous diffusion on the label simplex with initial law \(\nu\) and generator
\[
  \mathcal L f(x)=\beta\sum_{i,j}x_i(\delta_{ij}-x_j)\partial_{ij} f(x)
                         +(Qx)\cdot\nabla f(x),                          \tag{1}
\]
where \(b_m=N\) in \(d\ge3\), \(b_m=N\log m\) in \(d=2\), and
\[
 \begin{array}{c|c|c}
       & \beta & Q\\ \hline
 d=2 & \pi/2 &(\pi/2)(\Pi-I)\\
 d\ge3 &1/G_d(0)&-\displaystyle\sum_v D_v H_\infty(v)
 \end{array}
 \qquad D_v=\sum_x q_{xv}(I-R(g_{xv})).                                   \tag{2}
\]
In the transient row \(H_\infty(v)\) is the infinite-walk expectation of the **ordered** matrix product of traversals from \(v\) on the modified unsigned graph; only finitely many factors differ from identity almost surely. The transient \(Q\) is symmetric with nonnegative off-diagonals and column sums zero; its irreducible classes are exactly the \(H\)-orbits.

In any dimension, stationary empirical limits are mixtures supported on the simplex faces of single orbits, with arbitrary mixing weights achievable. In \(d=2\) the individual orbit law for \(q_0\) labels is \({\rm Dirichlet}(1/q_0,\ldots,1/q_0)\), with a point mass for \(q_0=1\). In \(d\ge3\) the limit on each orbit is the unique invariant law of (1) with that matrix \(Q\); no Dirichlet claim is made for general transient \(Q\) and no Gaussian limit is asserted. For \(H=\{1\}\) the diffusion is the ordinary neutral one; the stationary mixtures are supported on individual labels.

## 1. Exterior gauge and the finite-boundary current

For each \(v\) choose a path from the exterior base to \(v\), and multiply the label at \(v\) by that path's ordered permutation \(p_v\). Use exterior paths throughout the connected exterior of a large box, so \(p_v=1\) there. The new edge transport is \(p_x g_{xy}p_y^{-1}\in H\), a based circuit product. This gauge changes only finitely many vertices and hence changes empirical paths by \(O(1/N)\) uniformly over all times. From now on use it, enlarging the fixed defect set \(D\) to contain all endpoints of nontrivial transports and the exterior base if needed. The formula (2) is in this gauge; equivalently the boundary-current definition below is invariant under any such interior relabeling.

Let \(B_R=[-R,R]^d\cap\mathbb Z^d\), \(\tau\) its first exit for the modified unsigned walk, and \(H_R(v)\) the expected ordered matrix at exit, extended by \(I\) outside. Write \(R_{xy}=R(g_{xy})\). The matrix is harmonic for \(\sum_yq_{xy}(R_{xy}F(y)-F(x))\) inside. Define \(K_R=\sum_v D_v H_R(v)\), where the column deficits \(D_v\) are supported in the fixed set. To see the current interpretation, use the transport energy
\[
 \mathcal E_g(f,h)=
  \sum_{\{x,y\}}q_{xy}(f(x)-R_{xy}f(y))^\top(h(x)-R_{xy}h(y)).
\]
It is well-defined independently of edge orientation. For constant boundary columns \(a,b\), the function \(H_R a-a\) is supported inside and the other column \(H_R b\) is harmonic there. Therefore
\[
       \mathcal E_g(H_R a,H_R b)=\mathcal E_g(a,H_R b)=a^\top K_R b .
\]
The last equality expands each edge into \((I-R_{yx})H_R(x)+(I-R_{xy})H_R(y)\), weighted by its rate.

Equivalently this is the ordinary network on label sheets, with conductance \(q_{xy}\) from \((x,i)\) to \((y,g_{xy}^{-1}i)\), and a wired outer electrode for each label. The matrix \(K_R\) is the electrode current matrix. It is symmetric, annihilates constants, and has nonpositive off-diagonals: raise voltage on only electrode \(j\) and take the current into the network at a distinct zero-voltage electrode \(i\); by the maximum principle this current is nonpositive. There is no current across different \(H\)-orbits. In \(d\ge3\), transience and the vanishing probability of ever meeting the defect from far away give \(H_R(v)\to H_\infty(v)\) and \(H_\infty(v)\to I\) at infinity. If \(a_i\ne a_j\) on labels in one orbit, choose a fixed sufficiently remote vertex \(v\), so the two entries of \(H_\infty(v)a\) remain different. A fixed lifted path from \((v,i)\) to \((v,j)\) exists by a based circuit and exterior access. Cauchy–Schwarz along this path bounds that squared voltage difference for \(H_Ra\) by a constant times \(a^\top K_R a\). Passing to the limit proves that the kernel of \(K_\infty\) consists exactly of orbit-constant vectors, and hence \(-K_\infty\) has irreducible classes exactly these orbits.

## 2. Planar joint time/site Haar cancellation and exact current

Let \(\mathcal H_R^{(v)}\) be the matrix-valued signed expectation of the ordered transport, jointly with the physical exit time and site. For \(d=2\) and fixed \(v\in D\),
\[
 \mathcal H_R^{(v)}
    =\Pi\,\mathcal L_v(\tau,X_\tau)+\mathcal R_R^{(v)},\qquad
           \|\mathcal R_R^{(v)}\|_{{\rm TV},\mathrm{op}}=O(1/\log R).      \tag{3}
\]
The norm is total variation of a finite matrix measure with operator norm; time convolution with ordered matrix multiplication is submultiplicative by Fubini. Each transport is orthogonal and commutes with \(\Pi\), whose invariant contribution is exactly the first term.

On the orthogonal complement of the orbit-constant subspace, fix the base \(v_0\). For each \(h\in H\) choose a fixed based walk with that product. Append identity backtracks to make them all end at the same strictly positive number \(r\) of returns to \(v_0\) (the returns here are returns of the embedded jump chain). The finitely many paths stay in \(B_R\) for all large \(R\); paths of distinct products are disjoint events. Each fixed path's return duration has an everywhere-positive density on \((0,\infty)\), a weighted convolution of fixed exponential holding times. Choose a fixed strictly positive common density mass on \([1,2]\) for all these paths. The matrix density of the common part is proportional to \(\sum_{h\in H}R(h)=|H|\Pi\), zero on the complement. Thus the complement-valued return-through-\(r\) measure before exit has norm at most \(1-\varepsilon\) for fixed \(\varepsilon>0\). Exit before the \(r\)-th return has probability at most \(r\) times the exit-before-first-return probability, which is \(O(1/\log R)\) by the killed Green bound in the binary planar note. Renewal by ordered time convolution yields (3) at \(v_0\). From another fixed \(v\), stop at first entrance to \(v_0\) or exit; the probability of exit first is \(O(1/\log R)\) by prepending a fixed path from \(v_0\) to \(v\) without returning to the base. This proves (3) at \(v\). In particular noncommutativity introduces no exchange of multiplication order: each first return product multiplies all later products on the left.

Consequently \(H_R(v)=\Pi+O(1/\log R)\) at each fixed \(v\in D\). If \(L,L^0\) are modified and bare unsigned walk generators, then inside the box
\[
 L^0 H_R(x)=r_R(x):=\sum_yq_{xy}(I-R_{xy})H_R(y)-(L-L^0)H_R(x).
\]
The right side is supported in \(D\), has norm \(O(1/\log R)\) there because \((I-R)\Pi=0\), and sums to \(K_R\) by the zero column sums of \(L-L^0\). The bare killed planar Green between any two fixed sites in \(D\) equals \((2/\pi)\log R+O(1)\), by the potential kernel (as detailed in the binary planar note). At any such fixed site the identity \(I-H_R=G^0_{B_R} r_R\) gives \(\log R\,K_R\to(\pi/2)(I-\Pi)\), the planar value in (2).

## 3. Multitype moments at a deterministic terminal time

Put \(F_I(\eta)=\prod_{a=1}^k X_{m,i_a}(\eta)\) for a list \(I=(i_1,\ldots,i_k)\). Write \(F_{I\setminus b}\) for the shorter list deleting entry \(b\). Let \(B_{I,ab}\) denote the expectation of the same product of indicator spins sampled at independent uniform vertices except that coordinates \(a,b\) are a uniform adjacent ordinary pair. In particular no labels are assumed distinct in \(I\). With \(A_m\) the spin generator and \(c_m=b_m/N\), the exact all-tuple algebra gives, uniformly,
\[
 b_m A_m F_I=c_m\left\{-\sum_a\sum_v
         [D_v e_{\eta(v)}]_{i_a}\prod_{b\ne a}X_{m,i_b}
       +2\sum_{a<b}[\delta_{i_a i_b}F_{I\setminus b}-B_{I,ab}]\right\}
                                  +O_k(c_m/N).                           \tag{4}
\]
Summing coordinate actions alone cancels all ordinary column entries and leaves the first sum. On a single repeated-coordinate diagonal, the product of those two label indicators is \(\delta_{i_a i_b}\) times their common single indicator. Thus the two coordinate actions there must be subtracted, and produce the displayed second sum after averaging (ordinary-neighbour symmetry makes the two terms equal). All other coordinate actions are already the true spin action. Multiple pair coincidences have uniform mass \(O_k(N^{-2})\); using ordinary rather than the finitely many altered directed edges in the residual pair averages costs \(O_k(1/N)\) after scaling by \(N\).

Use \(P_s=e^{sA_m}\), with \(s_m=m^2(\log m)^2\) in transient dimensions and \(s_m=N\sqrt{\log m}\) in dimension two. The random-walk rare-event and TV mixing estimates are exactly those of the binary notes, since the base paths are unchanged and any transport requires visiting \(D\). The all-uniform dual gives \(\|P_{s_m}F_I-F_I\|_\infty=o(1)\). We claim the analogues of the two finer approximations in the binary dynamic manuscript:
\[
\begin{split}
 P_{s_m}\!\left([D_v e_{\eta(v)}]_{i_a}\prod_{b\ne a}X_{m,i_b}\right)
   &= [D_v H(v)X_m]_{i_a}\prod_{b\ne a}X_{m,i_b}+o(1/c_m),\\
 P_{s_m}B_{I,ab}
   &= (1-\Gamma_m)\delta_{i_a i_b}P_{s_m}F_{I\setminus b}
                      +\Gamma_m F_I+o(1/c_m),                            \tag{5}
\end{split}
\]
where \((H,\Gamma_m)=(H_\infty,\gamma_d)\) in \(d\ge3\) and \((H_R,\gamma_R)\) in \(d=2\), \(R=\lfloor m/(\log m)^3\rfloor\). All errors are in uniform norm.

For the first line, keep the ordered transport up to a fixed early time in \(d\ge3\), and use that later visits to \(D\) vanish in the ordered limits, while the independent terminal positions mix. In \(d=2\), stop the distinguished walker on exiting \(B_R\) at \(\tau\); before \(u_m=N/(\log m)^2\) all unintended early interactions have probability \(o(1/\log m)\), and \(\tau>u_m\) has that same small probability by the killed-box exit tail. At this independent time the other ghost positions are iid uniform. From the remote exit point all residual paths at deterministic time \(s_m-\tau\) see no transports or meetings except with \(o(1)\) probability and then mix uniformly. Integrate the uniform residual error against \(D_v\mathcal H_R^{(v)}\), where \(D_v\Pi=0\) and (3) bounds the remaining signed measure by \(O(1/\log m)\). The cutoff error remains \(o(1/\log m)\).

For the second line, first test the distinguished ordinary pair up to early collision or escape (fixed early time followed by its large-time limit in \(d\ge3\); exit of its difference from \(B_R\) in \(d=2\)). Neglect early transports or interactions with other walkers exactly as in the binary proof. When it meets, distinct test labels make the product identically zero; equal labels retain **one** tester at the meeting site. Conditional on the ordinary increments, the meeting decision, and its time \(\tau\), that site is uniform because the initial common translation is independent and uniform. The other positions at \(\tau\) are separately iid uniform by their independent ghosts. The collision-branch continuation is therefore \(\delta_{i_ai_b}P_{s_m-\tau} F_{I\setminus b}\) after averaging those starts. On \(0\le\tau\le u_m\) it can be replaced by \(\delta_{i_ai_b}P_{s_m}F_{I\setminus b}\) in uniform norm \(O((1+u_m)/N)\): the all-uniform dual up to \(\tau\) has a transport or meeting with at most this probability (short-window counting), then use semigroup contractivity. This is \(o(1/\log m)\) in the planar case, and \(o(1)\) for any fixed early cutoff in higher dimensions. For the escaping planar pair the translated absolute marginals are uniform after averaging the same independent translation, and the difference is remote. The residual interaction error is \(o(1)\), multiplied by \(\gamma_R=O(1/\log m)\); mixing gives \(F_I\). The transient residual late collision probability tends to zero as in the binary proof. These comparisons use independent ghosts and bound the probabilities of discarded histories; they do not condition the remaining ghosts on a good collision-free event. This proves (5).

With \(G_{I,m}=P_{s_m}F_I\), generator commutation and (4)–(5) give
\(\|b_m A_m G_{I,m}-(\mathcal L \prod_a x_{i_a})(X_m)\|_\infty=o(1)\).
Indeed the shortened moment in (5) cancels the exact \(P_{s_m}F_{I\setminus b}\) in (4), leaving \(c_m\Gamma_m\) times its difference from \(F_I\). The constants \(c_m\Gamma_m\) converge to \(\beta\) by the binary walk calculation. Together with the current limits this is precisely (1).

## 4. Path limits and invariant laws

Use the corrected coordinate and coordinate-square observables just as for the binary model. Dynkin's formula between a bounded stopping time and a subsequent deterministic interval \(\delta\) bounds conditional squared increments of each empirical coordinate by \(C\delta+o(1)\), by combining its first two moments. Coordinate jumps vanish and the simplex is compact. This proves \(J_1\) tightness with continuous limits. The corrected-observable martingales identify (1) on every polynomial. Polynomials of bounded degree form invariant finite-dimensional spaces under (1), so the time-dependent backward polynomial system determines all conditional moments and hence the path law. This establishes convergence from arbitrary initial empirical-law convergence.

Orbit masses have neutral Wright–Fisher dynamics because permutation currents stay within their orbit. The second moment of any orbit mass \(y\) in stationarity gives \(0=2\beta\mathbb E[y(1-y)]\), so stationary laws are supported on faces with only one nonzero orbit. The same property holds already in finite volume after the gauge, because the orbit process is an ordinary finite connected voter model and absorbs at consensus. In dimension two, on a single orbit \(Qx=\beta(q_0^{-1}\mathbf1-x)\); the Dirichlet law with all \(q_0\) parameters \(1/q_0\) satisfies the stationary polynomial recurrence of (1). In transient dimensions, on a single orbit the stationary first moments are fixed by irreducibility of \(Q\). At degree \(k\ge2\), the top-degree homogeneous moment operator is \(\sum_{a=1}^k Q^{(a)}-\beta k(k-1)I\) on the moment tensor, which is strictly negative definite since \(Q\) is symmetric negative semidefinite. Thus each subsequent stationary moment is forced by lower ones, proving uniqueness on each orbit. Existence follows, for example, by choosing finite stationary laws inside that orbit and passing to subsequential empirical path limits. Arbitrary mixtures follow by the same finite choice of mixing weights; any sequence of stationary laws has these limits along convergent weights.
