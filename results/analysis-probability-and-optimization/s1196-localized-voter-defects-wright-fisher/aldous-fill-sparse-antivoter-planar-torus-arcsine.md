# A universal arcsine law for planar voter tori with a finite frustrated sign defect

**Scope.** This is the recurrent-dimensional companion to the transient-dimensional beta law in [the companion for dimensions at least three](aldous-fill-sparse-antivoter-torus-beta-and-covariance.md). It applies in particular to the plaquette switch in [Aldous–Fill, Example 14.28](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch14.S4.html), [figure](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=480). Their qualitative far-defect adjacent covariance limit \(-1\) in the planar example is prior; the new statements here are the full stationary staggered arcsine law, uniform across fixed frustrated defects, and the explicit logarithmic covariance correction at distances at least \(m/(\log m)^b\). Ordinary voter coalescence and diffusion on the unmodified torus are classical [Cox, 1989](https://www.stat.berkeley.edu/~aldous/260-FMIE/Papers/cox_1989.pdf). [Gantert–Löwe–Steif, 2005](https://www.numdam.org/article/AIHPB_2005__41_4_767_0.pdf) and [Maillard–Mountford, 2013](https://doi.org/10.1214/12-AIHP511) concern signed-voter duality/ergodicity, primarily on infinite graphs, and do not give this finite-volume limiting stationary law. Targeted searches for localized finite sign defects and stationary arcsine or beta magnetization on two-dimensional tori found no same statement.

**Theorem.** On \(\mathbb Z^2\) take the usual positive nearest-neighbour edge rates \(1/4\). Make any fixed finite change of symmetric nonnegative rates and edge signs, with both endpoints of changed bonds in a fixed finite set \(D\). Assume the positive-rate graph is connected and has a positive-rate cycle of sign \(-1\). Place this change on the side-\(m\) torus for all sufficiently large \(m\). A signed voter update across \(xy\) at rate \(q_{xy}\) sets the spin at \(x\) to \(\sigma_{xy}\eta(y)\). Under any stationary law,
\[
   m^{-2}\sum_{x\in(\mathbb Z/m)^2}\eta(x)
       \ \Rightarrow\ 2B-1,\qquad B\sim{\rm Beta}(1/2,1/2).                \tag{1}
\]
For each fixed \(b\ge0\) and \(c>0\), uniformly over ordinary adjacent pairs with torus distance to \(D\) at least \(c\,m/(\log m)^b\),
\[
             \operatorname{Cov}(\eta(x),\eta(y))
                =1-\frac{\pi}{4\log m}+o(1/\log m).                       \tag{2}
\]
In the original antivoter on its even torus, gauge by \((-1)^{x_1+x_2}\); (1) is for the staggered magnetization, and (2) changes sign at an ordinary adjacent edge. The qualitative limit at every sequence of ordinary edges whose distance from \(D\) tends to infinity, without the distance rate in (2), already appears in Aldous–Fill and follows by the fixed-time coalescence argument in the companion.

The negative cycle is essential. If the infinite signed graph is balanced, choosing a gauge along paths gives constant gauge on the connected exterior of a large box, since all exterior signs are positive. Take that constant to be \(+1\). It descends to every sufficiently large torus and turns the dynamics into the ordinary voter model, whose only invariant laws are mixtures of its two consensus configurations. For example, on any finite connected underlying graph a fixed finite succession of copying updates along an oriented spanning tree carries every configuration to consensus with a uniform positive probability. Hence in the balanced case the only possible magnetization limits are mixtures at \(-1,1\), in both \(d=2\) and \(d\ge3\), not a beta of parameter zero.

## 1. Mixing and rare macroscopic windows

Write \(N=m^2\) and \(t_m=N\sqrt{\log m}\). The underlying modified walk has uniform reversible measure. With counting measure its form is comparable in both directions to the ordinary one, by fixed detours for changed/deleted bonds in either graph. As usual the detours project for large \(m\); the same comparisons work for functions extended by zero off a box. The gap is therefore at least \(c/N\). Also
\[
           \sup_x p_N(x,x)\le C/N,\qquad
           \inf_x \int_0^N p_s(x,x)\,ds\ge c\log m.                       \tag{3}
\]
For the first bound, the bare Fourier heat bound and \(1-e^{-u\lambda}\le u\lambda\) give, for \(1\le u\le N\),
\(\|g\|_2^2\le C(u^{-1}+N^{-1})\|g\|_1^2+C u\,\mathcal E(g,g)\).
For \(g=P_s\mathbf1_{\{x\}}\), put \(y(s)=\|g\|_2^2=p_{2s}(x,x)\). While \(y\ge A/N\), choose \(u=A/y\) for sufficiently large fixed \(A\). Since \(\|g\|_1=1\), this gives \(y'=-2\mathcal E(g,g)\le-cy^2\), proving the claim. For the other bound, \(\mathcal E\le C\mathcal E^0\) compares the \(1/N\)-resolvent diagonal from below with the bare one; this follows immediately by maximizing \(2g(x)-N^{-1}\|g\|_2^2-\mathcal E(g,g)\). The latter diagonal is at least \(c\log m\) by the Fourier sum over frequencies \(1\le|z|\le m/10\). The portion of the exponentially discounted integral beyond \(N\) is \(O(1)\), since the diagonal decreases in \(s\) and \(p_N(x,x)\le C/N\). These same estimates give \(\int_0^N p_{2s}(x,x)\,ds\ge c'\log m\). The gap after the time \(N/2\) on-diagonal estimate proves uniform TV mixing at \(t_m\), since the density then has bounded \(L^2\) norm at \(N/2\). The product TV conclusion holds for every fixed \(k\).

There are three rare-event bounds in the interval of length \(t_m\).

* An independent pair with one initially uniform meets with probability \(o(1)\), uniformly over the start of the other. The expected equality occupation up to \(t_m+N\) is \((t_m+N)/N\). At the first equality at \(z\), the next \(N\) units contribute expected occupation \(\int_0^N p_{2s}(z,z)ds\ge c\log m\), by symmetry. Thus the probability bound is \(O((1+t_m/N)/\log m)=o(1)\).
* An initially uniform walk hits \(D\) with probability \(o(1)\), by the same occupation argument with each fixed target and (3).
* Put \(R=\lfloor m/(\log m)^K\rfloor\) for any fixed \(K>0\). A fixed start at torus distance at least \(R-O(1)\) from \(D\) has probability \(o(1)\) of hitting \(D\) in this window; use the bare chain until entrance. Likewise an ordinary pair starting at separation at least \(R-O(1)\) meets with probability \(o(1)\), since its difference is rate-two ordinary walk. In either case the occupation numerator is \(O(1+\log(N/R^2)+t_m/N)=o(\log m)\). To check it, the bare Fourier bound is \(C/(1+s)\) for \(s\le N\), \(C/N\) above. When the start and target are at distance \(r\), split the convolution at \(s/2\): one half-path must travel at least \(r/2\), so use the uniform half-kernel bound on the other half and Chebyshev on the unwrapped displacement. This gives \(C(1+s)^{-1}\min(1,Cs/r^2)\) for \(s\le N\). Integrate then use the same return-occupation argument at the first hit for the denominator.

For a much shorter deterministic window of length \(u\) one may instead count jumps into equality or to \(D\). With one independent uniform coordinate in a pair, or a single uniform walker, these bounds are \(O((1+u)/N)\). At a jump the rate bound is \(C/N\) by symmetry of rates and independence; time-zero coincidences/hits give \(O(1/N)\). These statements also hold for ordinary walkers. They will be used before mesoscopic stopping, where the short bound is needed in absolute precision \(o(1/\log m)\), not just \(o(1)\).

## 2. Cancellation of a signed exit distribution

Let \(B_R=[-R,R]^2\cap\mathbb Z^2\), \(\tau\) its first exit for a distinguished modified walker, and \(\nu_R^{(v)}\) the signed exit measure from fixed \(v\in D\), weighted by its product of traversed signs. Write \(h_R(v)=\nu_R^{(v)}(\partial^+B_R)\) and extend \(h_R=1\) outside. Then
\[
 \|\nu_R^{(v)}\|_{\rm TV}=O(1/\log R)\quad(v\in D),\qquad
 \lambda_R:=2\sum_v q_v^- h_R(v)\sim \frac{\pi}{2\log R}.                  \tag{4}
\]
For the norm, choose a fixed \(v_0\) on a simple negative cycle. In the embedded jump chain, the signed expectation \(a_R\) of returning to \(v_0\) before exit, weighted by the sign up to that first positive return, satisfies \(a_R\le1-2p\), because the specific negative cycle gives a negative first-return path with fixed probability \(p>0\). The signed exit measure renews at that return with coefficient \(a_R\). Its single-trial contribution has norm at most \(\mathbb P_{v_0}(\tau<T_{v_0}^+)=O(1/\log R)\): the inverse escape probability is the killed diagonal Green for the jump chain, equal to the continuous-time diagonal times the fixed total rate at \(v_0\). The killed continuous-time diagonal is at least \(c\log R\) by the form comparison with the bare walk. From any other fixed \(v\in D\), use the first hit of \(v_0\) or exit; the probability of exit first is also \(O(1/\log R)\), by prepending a fixed positive-probability path from \(v_0\) to \(v\) with no return to \(v_0\). This proves the norm bound without assuming that exit location and sign are independent.

For the exact net signed flux use \(L^\sigma h_R=0\) inside \(B_R\), so \(L^0h_R=r\) there with
\[
             r(x)=2\sum_{y:\sigma_{xy}=-1}q_{xy}h_R(y)
                         -[(L-L^0)h_R] (x).
\]
Here \(L\) is the unsigned modified generator, \(L^0\) the bare one. The support of \(r\) is in \(D\), every entry is \(O(1/\log R)\), and \(\sum r=\lambda_R\) because \(L-L^0\) has zero column sums. The bare killed Green identity gives \(1-h_R=G^0_{B_R}r\). For all fixed \(x,y\in D\),
\[
 G^0_{B_R}(x,y)=\mathbb E_x a(S_{\tau}-y)-a(x-y)
                  =\tfrac{2}{\pi}\log R+O(1),
\]
where \(a\) is the ordinary planar potential kernel with \(L^0 a=\mathbf1_{\{0\}}\), \(a(0)=0\), \(a(e_1)=1\) and \(a(z)=(2/\pi)\log|z|+O(1)\); the killed identity is optional stopping, and the normalization is [Lawler–Limic, §4.4, Theorem 4.4.4](https://www.cambridge.org/core/books/random-walk-a-modern-introduction/7DA2A372B5FE450BB47C5DBD43D460D2). At any \(x\in D\), \(1-h_R(x)=1+O(1/\log R)\), yielding (4).

The ordinary analogue for two starts differing by a neighbour is the probability \(\gamma_R\) that their difference exits \(B_R\) before hitting zero. Optional stopping of the same potential kernel (a rate rescaling does not alter the embedded walk) gives
\[
                    \gamma_R\sim \frac{\pi}{2\log R}.                     \tag{5}
\]
All boxes used up to their exit embed in the torus, since \(R/m\to0\).

## 3. Stationary equations to relative logarithmic precision

Use the notation of the transient note: \(f_k(\mathbf x)=\mathbb E_{\rm stat}\prod_i\eta(x_i)\), \(a_{k,m}=N^{-k}\sum f_k\), \(a_{0,m}=1\); \(U_i\) are iid uniforms. On distinct tuples \(L^\sigma_k f_k=0\), and equal spin factors cancel. Thus evaluate \(f_k\) at any bounded or almost surely finite stopping time by independent ghosts until annihilation in pairs at collisions, with accumulated signs on alive traversals. The corresponding signed moment along the process is a bounded martingale, so optional stopping applies also if ghosts already deleted are allowed to determine the stopping time. Its filtration uses all past ghosts, which have independent continuations.

Take \(K=3\) and \(u_m=N/(\log m)^2\) in the following estimates. Exit from \(B_R\) for the modified distinguished walk, or for ordinary difference, lies before \(u_m\) with exceptional probability \(o(1/\log m)\). The killed gap is \(\ge c/R^2\) by the bare Dirichlet box Poincaré inequality and form comparison, so the survival bound is \(C R e^{-c u_m/R^2}\), uniformly in the initial point. Stopping the difference earlier on a hit of zero can only help.

**One defect coordinate.** For \(F_{k,m}(v)=\mathbb E f_k(v,U_2,\ldots,U_k)\), stop the distinguished ghost at its first exit from \(B_R\). The probability of any early collision or negative traversal of a uniform coordinate, other than the allowed distinguished sign, is \(o(1/\log m)\): cut off at \(u_m\), and apply the short-window bounds in §1. Ignore this error without conditioning on it. Conditional on the entire distinguished path up to exit, the other ghosts at the independent stopping time are still iid uniform. Therefore \(F_{k,m}(v)=\int F_{k,m}(z)\nu_R^{(v)}(dz)+o(1/\log m)\). From any exit \(z\), \(F_{k,m}(z)=a_{k,m}+o(1)\) uniformly, by evolving for \(t_m\), neglecting all signs and meetings using §1, and mixing the independent continuations. Thanks to the signed measure norm in (4), the product error is \(o(1/\log m)\). Thus
\[
                     F_{k,m}(v)=h_R(v)a_{k,m}+o(1/\log m).                \tag{6}
\]

**Two adjacent coordinates.** Take an initially uniform \(x\), ordinary displacement \(e\) a nearest neighbour, and then \(k-2\) iid uniform other starts. For the distinguished pair use ghosts of the ordinary walk until their difference hits zero or exits \(B_R\), whichever is first. Couple to the actual underlying walks until entrance to \(D\). Each ordinary ghost is marginally stationary, even though their two starting positions are coupled. The early probability of any encounter with \(D\) or any interaction or sign of the other walkers is \(o(1/\log m)\), just as above, including the exit-time tail. If the pair meets first, their factors cancel and the other positions at the stopping time are iid uniform, independent of the two ghosts and the decision. If the pair exits first, this has probability \(\gamma_R\); conditional on the relative ghost paths, the exit time and this decision, the common initial uniform translation is still independent, so each absolute endpoint is uniform, and the other ghost endpoints are still iid uniform and independent of the pair. For the next \(t_m\), an encounter with \(D\) by either distinguished walker has conditional probability \(o(1)\) after averaging over that translation, by the uniform-start bound in §1. Their ordinary difference starts at separation at least \(R\), so it meets with probability \(o(1)\) uniformly over the relative exit endpoint. All the other pair meetings and signs have probability \(o(1)\) by the independent-uniform bounds. Thus on the exit branch the expected continued moment is \(a_{k,m}+o(1)\) by uniform mixing, with absolute error multiplied by \(\gamma_R\). These are estimates for the unconditioned ghost histories in each branch, not for histories conditioned not to have defects. Averaging over the four ordinary \(e\), we have
\[
 \frac14\sum_{|e|_1=1}\mathbb E f_k(x,x+e,U_3,\ldots,U_k)
           =a_{k-2,m}+\gamma_R(a_{k,m}-a_{k-2,m})+o(1/\log m).             \tag{7}
\]

Sum \(L^\sigma_k f_k\) over all tuples, normalized by \(N^k\) then multiplied by \(N\), just as in the transient identity. By symmetry of the signed generator the sum is \(-2k\sum_v q_v^-F_{k,m}(v)\). On the other hand it is supported on pair diagonals; counting multiple pair equalities and the finitely many modified directed edges in the uniformly averaged diagonal contributes \(O_k(1/N)=o(1/\log m)\) after multiplying by \(N\). A single pair diagonal contributes twice its ordinary neighbour average minus twice \(a_{k-2,m}\): the \(k-2\) other coordinate terms vanish by their own distinct-tuple stationarity. Consequently (6) and (7) give
\[
          -k\lambda_R a_{k,m}
             = k(k-1)\gamma_R(a_{k,m}-a_{k-2,m})+o(1/\log m)
                     \qquad(k\ge2).                                     \tag{8}
\]
The mean is identically zero by signed energy and the negative cycle. Since \(\log R\sim\log m\), (4) and (5) give identical leading coefficients in (8). Induction identifies all odd limits as zero and the even moment ratio as \((k-1)/k\), exactly the arcsine law on \([-1,1]\). Compact moment determinacy proves (1).

## 4. Planar adjacent correction at mesoscopically remote edges

For a fixed \(b\ge0\), take \(R=\lfloor m/(\log m)^K\rfloor\) and \(u_m=N/(\log m)^B\) with \(B>2b+1\) and \(2K>B\). Run the pair analysis of §3 with \(k=2\) but now a fixed starting pair at distance at least a fixed positive multiple of \(m/(\log m)^b\) from \(D\). Except with probability \(o(1/\log m)\), until the local pair stop both ordinary ghosts stay within half that distance from their starts: bound the exit-time tail at \(u_m\) as above, then apply the quadratic maximal inequality to the unwrapped planar walks (expected squared norm \(O(u_m)\)). In particular there is no early encounter with \(D\), and on the exit branch both starts of the next \(t_m\) window are remote by at least \(R-O(1)\) except on that same negligible event. The far-start hitting bounds replace the averaging over a uniform translation in the proof of (7); the ordinary separation bound is unchanged. Therefore \(f_2(x,y)=1+\gamma_R(a_{2,m}-1)+o(1/\log m)\) uniformly on these pairs. Since \(a_{2,m}\to1/2\), (5) gives (2).