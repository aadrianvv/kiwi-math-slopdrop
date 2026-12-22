# Sharp \(n^{1/3}\) phase boundary for Pemantle's critical exponential-growth tree environment

*Research draft. Independently checked; no external peer review.*

**Theorem.** Let \(T\) be an arbitrary infinite locally finite rooted tree and give its edges independent copies of a nonconstant real increment \(X\). Write \(S(v)\) for the path sum and put conductance \(e^{S(v)}\) on the edge into \(v\). Suppose
\[
  \beta=-\log\min_{0\le s\le1} E e^{sX}>0,\qquad
  \lambda\in(0,1)\ \text{is its minimizer},\qquad E e^{sX}<\infty\ \text{for some }s>\lambda .
\]
Under \(Q(dx)=e^{\lambda x+\beta}P(X\in dx)\), the variable \(-\lambda X\) is centered with variance \(\sigma^2=\lambda^2 E_Q[X^2]\) in \((0,\infty)\). Set
\[
 C=\frac{\pi^2\sigma^2}{2},\qquad
 c_*=\inf_{b>0}\left(b+\frac{3C}{b^2}\right)
     =\frac32(3\pi^2\sigma^2)^{1/3}.
\]
1. If \(\limsup_n n^{-1/3}(\log |T_n|-\beta n)<c_*\), the network is recurrent almost surely.
2. If for some \(c>c_*\) the boundary has positive capacity for kernel
\[
                   K_c(\xi,\zeta)=\exp(\beta|\xi\wedge\zeta|+c|\xi\wedge\zeta|^{1/3}),
\]
the network is transient almost surely. In fact there is positive probability of an infinite path with \(S(v_n)\ge d n^{1/3}\) eventually, for a fixed \(d>0\).

On any spherically symmetric tree, part 2 applies if \(\liminf_n n^{-1/3}(\log |T_n|-\beta n)>c_*\). Thus when the coefficient exists and is not \(c_*\), its comparison with \(c_*\) decides the phase. The theorem does not give a criterion at equality, or match the growth and capacity criteria on arbitrary nonsymmetric trees. No density or lattice assumption is needed.

**Exact question and prior.** [Pemantle, *Critical random walk in random environment on trees of exponential growth* (1993), pp. 221–239](https://doi.org/10.1007/978-1-4612-0339-1_11), [author version, Introduction and Theorem 1](https://arxiv.org/pdf/math/0404049#page=2), calls the gap a “critical-within-critical case”: the recurrence condition has an unspecified smaller coefficient \(c_1(X)\) in the bound on level sizes, and the transience condition an unspecified larger \(c_2(X)\) in the capacity gauge. The present theorem identifies the same sharp dividing coefficient in both sides of that comparison, for strict inequalities; it also removes the original lattice/density alternative. The constant and collapse ODE are those of [Jaffuel (2012), Theorem 1.2 and §3](https://arxiv.org/pdf/0911.2227#page=3) for a *hard absorbing barrier* in a homogeneous branching random walk. The [Lv–Hong time-randomized extension](https://arxiv.org/abs/2202.13173) likewise concerns hard absorption. Neither hard-barrier extinction nor a failure to find a finite-resistance ray implies recurrence of a network. The new upper mechanism here is an electrical cut at a running drawdown, not at a fixed absolute barrier. The lower uses separately normalized dyadic tube blocks on a fixed, potentially nonsymmetric tree.

## 1. Tilt and a deterministic electrical cut inequality

On one path write \(W_i=-\lambda S_i\), and use \(Q\) for the product tilted law on that path. The identity
\[
                    \frac{dP}{dQ}\bigg|_{i}=e^{W_i-\beta i}                 \tag{1}
\]
follows directly by multiplication. Finiteness of the transform on an open interval about \(\lambda\) follows from the assumed right moment and convexity on the left. Differentiating at its interior minimum gives the centered, finite and nonzero tilted variance stated above.

Put \(B(v)=1+\sum_{o\ne w\preceq v}e^{-S(w)}\), where \(o\) is the root, and \(M_i=\max(0,W_1,\ldots,W_i)\). Then along a path \(B(v_i)\ge e^{M_i/\lambda}\). If \(\Pi\) is any finite cut of pairwise incomparable vertices meeting every infinite ray, Thomson's principle gives, pathwise,
\[
                 (1+R_\omega)^{-1}
                  \ \le\ \sum_{v\in\Pi}B(v)^{-1}
                  \ \le\ \sum_{v_i\in\Pi} e^{-M_i/\lambda}.                \tag{2}
\]
Indeed, for any nonnegative unit flow to infinity let \(x_v\) be its mass through \(v\in\Pi\), whose sum is one. On an ancestral edge the square of the sum of its descendant cut masses dominates the sum of their squares. Adding a unit edge before the root, the flow energy is therefore at least \(\sum_v B(v)x_v^2\ge(\sum_v B(v)^{-1})^{-1}\). Take the infimum. This works also for an environment-dependent cut. Equivalently one can use boundary probability measures for the nonnegative unit flows, obtained by weak limits of wired flow minimizers if the limiting energy is finite.

The source prescribes i.i.d. ratios only at depths at least two. Any finite change of increments, in particular prescribing the first-level conductances, changes every resistance by factors uniformly bounded above and below for the given pair of environments. Thus transience is unaffected, covers that source convention, and is a tail event under the independent labels.

## 2. Small deviations, including a running maximum

We use the following elementary uniform form of the small-deviation estimates. For a centered walk of finite variance \(\sigma^2\), let \(D=N^{1/3}\), and take continuous walls \(l<u\) on a fixed compact time interval, with width \(w=u-l\) bounded away from zero. The probability of staying between \(D l(i/N)\) and \(D u(i/N)\) for a subinterval of integer times \([j,k]\) is at most
\[
 \exp\left[-D\int_{j/N}^{k/N}\frac{C}{w(t)^2}\,dt+o(D)\right] .            \tag{3}
\]
The bound is uniform over \(j,k\) and starting heights. For a fixed time interval of positive length, there is a matching lower bound with \(o(D)\) in the exponent if the starting point ranges in a fixed scaled compact interior interval and the terminal point is required to lie in a fixed scaled interval of positive length strictly inside the end walls. The starting or end intervals can be narrow but are fixed as \(N\to\infty\). One may equivalently use any continuously moving compact subinterval of positive width separated from both walls, including prescribed endpoint intervals. We use only upper bounds when \(k-j=o(N)\).

Here are details, also giving the needed uniformity. On blocks of \(\lfloor L D^2\rfloor\) steps for fixed \(L\), the walls move by \(o(D)\), uniformly. Enlarge the frozen interval by an arbitrarily small fixed scaled buffer for upper bounds, and shrink for lower bounds. The interpolated walk on this time scale converges to Brownian motion of variance rate \(\sigma^2\). Starting points in scaled compact intervals and durations in \([L,2L]\) can be treated uniformly by the subsequence criterion: take convergent starts/durations and use the Brownian closed-path event for the upper estimate, and the open event staying in a slightly narrower interval and ending strictly inside the prescribed interval for the lower. The same compactness applies to the moving bounded walls. The killed Brownian heat kernel on an interval of width \(w\) has first exponent \(\pi^2\sigma^2/(2w^2)\). Its spectral expansion gives the upper bound \(A e^{-C L/w^2}\) uniformly over all starts, and the lower bound \(A^{-1}e^{-C L/w^2}\) between interior compact starting and ending intervals of lengths/margins bounded below. These estimates are uniform for widths in a fixed compact subset of \((0,\infty)\), for all large \(L\), with \(A\) independent of \(L\). For the walk, after \(L\) is fixed and \(N\) is large, the estimates hold with an extra fixed factor, using the buffers above. Multiply by the Markov property. In the lower bound choose intermediate endpoints in interior intervals of uniformly positive scaled width; the last incomplete block can be joined to the preceding one so its duration is in \([L,2L]+o(1)\). For the upper bound discard the last incomplete block. Logarithms give Riemann sums and a total per-block error at most \(O(D/L)\); take \(L\to\infty\) and then let the buffers shrink. This proves (3) and its lower counterpart. In particular these estimates do not require a fixed-mesh local limit law. This is the usual homogeneous Mogulskii argument, using the full interval width in the Brownian eigenvalue.

For a positive continuous width \(g\) on \([0,T_0]\) and \(r>0\), we also have, uniformly for \(0\le k\le NT_0\),
\[
 E_Q\left[e^{-r M_k};\
             M_i-W_i\le Dg(i/N)\ (0\le i\le k)\right]
       \ \le\ \exp\left[-D\int_0^{k/N}\frac{C}{g(t)^2}\,dt+o(D)\right].    \tag{4}
\]
To prove this, fix \(H\) so large that \(rH>\int_0^{T_0}C/g^2+1\). The portion \(M_k\ge HD\) costs at most \(e^{-rHD}\). In the other portion bin the nondecreasing running maximum in bins of width \(\epsilon D\). There are at most \(\lceil H/\epsilon\rceil+1\) bins; the number of schedules of bin changes is polynomial in \(N\), with exponent depending only on \(H,\epsilon\). For a specified schedule, if the bin index is \(j_i\), the walk must satisfy
\[
                 D(\epsilon j_i-g(i/N))\le W_i\le D\epsilon(j_i+1).
\]
Use the upper proof of (3) on the same blocks but discard the blocks touching any change of bin, at most twice the fixed number of possible changes, as well as an incomplete block. A constant translation of the frozen interval leaves the Brownian estimate unchanged, and the retained width is \(g+\epsilon+o(1)\). For fixed \(L,H,\epsilon\), dropping these blocks omits only \(O(L(1+H/\epsilon))=o(D)\) from the sum of log costs; the polynomial enumeration contributes \(o(D)\). Taking the same limits in \(L\), the buffer, and \(\epsilon\), gives (4), uniformly in \(k\). This allows the maximum itself to grow and is not a substitution of a constant wall for a random wall.

## 3. Recurrence: cut at a large drawdown

Choose \(0<c<c_*\) with \(|T_j|\le A\exp(\beta j+c j^{1/3})\) for all \(j\). Consider, while positive, the solution
\[
            g(t)=1+c t^{1/3}-\int_0^t C/g(s)^2\,ds .
\]
Local existence at zero follows by contraction in the continuous functions between \(1/2\) and \(3/2\), on a sufficiently short interval. It must reach \(1/2\) in finite time \(T_0>0\): if not, one could continue it forever, and for \(t>0\), \(z=g(t)t^{-1/3}\) solves
\[
                  \frac{dz}{d\log t}=\frac13(c-z-3C/z^2)
                              \le -(c_*-c)/3 .
\]
This contradicts \(z>0\). Stop at its first hit of \(1/2\), so \(g\ge1/2\) on the fixed compact interval used below. Write \(I(t)=\int_0^t C/g^2\).

At scale \(D=N^{1/3}\), set \(n=\lfloor NT_0\rfloor\). Cut each path at its first \(j\le n\) with \(M_j-W_j>Dg(j/N)\), or at \(n\) if there is no such crossing. These first vertices form a finite antichain meeting every ray (finite branches can be ignored). Use (2) and (1), with \(r=\lambda^{-1}-1>0\). For a first cut at \(j\),
\[
             e^{W_j-M_j/\lambda}\le e^{-Dg(j/N)} e^{-rM_{j-1}} .
\]
The pre-cut history obeys (4) through \(j-1\). Discarding all further restrictions on the last increment, we obtain an upper bound on the expected total score of the cut vertices of depth \(j\):
\[
 A\exp\{D[c(j/N)^{1/3}-g(j/N)-I(j/N)+o(1)]\}
                         =A\exp\{-D[1-o(1)]\}.
\]
Continuity makes replacing \((j-1)/N\) by \(j/N\) harmless, uniformly. For the uncut endpoints at \(n\), \(e^{W_n-M_n/\lambda}\le e^{-rM_n}\); (4) now gives
\[
 A\exp\{D[c(n/N)^{1/3}-I(n/N)+o(1)]\}
                           =A\exp\{-D[1/2-o(1)]\}.
\]
Summing over \(O(N)\) candidate depths makes the annealed right side of (2) tend to zero. Therefore \(R_\omega=\infty\) almost surely. In particular, this argument controls electrical weight even if paths make excursions that would be killed by a hard absorbing barrier.

## 4. Transience: a product of local normalizations

Let \(\mu\) be a probability on \(\partial T\) of finite \(K_c\)-energy for a fixed \(c>c_*\). Choose \(b,\delta>0\) so that \(b+\delta+q<c\), where \(q=3C/b^2\). For time \(t\) require the potential \(W_t\) to lie in the corridor
\[
      [-(b+\delta)t^{1/3},-\delta t^{1/3}],
\]
and at dyadic checkpoints in the smaller band
\[
       J_t=[-(\delta+2\epsilon)t^{1/3},-(\delta+\epsilon)t^{1/3}],
         \qquad 0<2\epsilon<b .
\]
The positive \(\epsilon\) will be chosen small. Let \(p_{k,n}(x)\) be the original-law probability from height \(x\) at time \(k\) of following the corridor through time \(n\) and finishing in \(J_n\), without intermediate checkpoints. Write \(p_{k,n}^{\rm sup}\) for its supremum over the time-\(k\) corridor, including \(k=n\), and \(p_{m,n}^{\rm inf}\) for its infimum over \(J_m\).

On a dyadic block \(n=2m\), (1) and (3), rescaled by \(m^{1/3}\) on \([1,2]\), give for all large \(m\), uniformly in \(m\le k\le n\),
\[
\begin{split}
 \log p_{k,n}^{\rm sup}
 &\le -\beta(n-k)-(\delta+q)n^{1/3}
                     +(b+\delta+q)k^{1/3}+\epsilon n^{1/3},\\
 \log p_{m,n}^{\rm inf}
 &\ge -\beta(n-m)-(\delta+q)(n^{1/3}-m^{1/3})-3\epsilon n^{1/3}.           \tag{5}
\end{split}
\]
For the upper, \(e^{W_n-x}\le e^{-\delta n^{1/3}+(b+\delta)k^{1/3}}\), and the tilted corridor cost is \(q(n^{1/3}-k^{1/3})\) because its width is \(bt^{1/3}\). For the lower, \(e^{W_n-x}\ge e^{-\delta(n^{1/3}-m^{1/3})-2\epsilon n^{1/3}}\) for \(x\in J_m,W_n\in J_n\), and these windows are compactly interior after scaling. The remaining \(\epsilon n^{1/3}\) budgets absorb the uniform small-deviation errors. This proves in particular that every permitted dyadic block start has positive success probability.

Fix a sufficiently large integer \(m_0\) and checkpoints \(m_j=2^j m_0\). It is possible with positive probability to put the potentials of **all** vertices of \(T_{m_0}\) in \(J_{m_0}\). To see this, choose one positive and one negative support point of the law of \(W_1\) (both exist by the centered nondegenerate tilt). Repeat the two values in suitably chosen counts of levels to put their sum within a constant of the band's midpoint. Such counts exist because the desired sum has order \(m_0^{1/3}\) and the two extreme sums are linear in \(m_0\). Require each edge in a level to lie in a sufficiently small neighborhood of its designated value. The band size grows, all finitely many requirements have positive probability, and we need not constrain levels before \(m_0\). Condition on any resulting initial edge configuration. Subsequent labels retain their product law.

For a ray \(\xi\), to level \(m_J\) give its prefix the random weight
\[
 L_J(\xi)=\prod_{j<J}
  \frac{\mathbf 1\{\text{corridor success on }[m_j,m_{j+1}]
                       \text{ with end in }J_{m_{j+1}}\}}
       {p_{m_j,m_{j+1}}(W_{m_j}(\xi))},
\]
with value zero from the first failed block; denominators are needed only at successful checkpoint states. At each successful checkpoint the next weight factor has conditional mean one. Thus \(Z_J=\int L_J\,d\mu\) has conditional mean one under the fixed prefix configuration.

For two rays splitting at depth \(k\in[m,n)\), a checkpoint block \(m=m_j,n=m_{j+1}\) before the final level, full common blocks before \(m\) contribute at most \(\prod_{i<j}(p_{m_i,m_{i+1}}^{\rm inf})^{-1}\) to the second moment: condition successively backwards, using the conditional second moment \(1/p\) of each factor. In the split block, from shared state \(x\) at \(m\), the joint success probability is at most \(p_{m,n}(x)p_{k,n}^{\rm sup}\): reveal the shared segment through \(k\) and use conditional independence and the uniform bound on the second suffix. Dividing by \(p_{m,n}(x)^2\) gives the bound \(p_{k,n}^{\rm sup}/p_{m,n}^{\rm inf}\). All full blocks strictly after that block have conditional product mean one since the rays have separated. Therefore the conditional pair expectation is at most
\[
        \prod_{i<j}(p_{m_i,m_{i+1}}^{\rm inf})^{-1}
                         \frac{p_{k,n}^{\rm sup}}{p_{m,n}^{\rm inf}} .
\]
In (5), the costs of full common blocks telescope in \(m^{1/3}\) and in \(m\); their error terms sum to \(O(\epsilon m^{1/3})\) because the times are dyadic. Combining with the split block and \(n^{1/3}\le2^{1/3} k^{1/3}\), the last display is bounded by
\[
                A_0\exp[\beta k+(b+\delta+q+C_0\epsilon)k^{1/3}],         \tag{6}
\]
where \(A_0,C_0\) are independent of \(J,k\) and of the conditioned starting states. If the rays split before \(m_0\), the pair expectation is one by independence after the deterministic conditioning. If they share the entire observed prefix, use the product of the full common factors only, giving (6) at \(k=m_J\) with a smaller coefficient. This also handles the diagonal with the infinite-kernel convention.

Choose \(\epsilon>0\) once, so small that \(b+\delta+q+C_0\epsilon<c\); choose \(m_0\) afterwards. Integrating (6) gives \(E Z_J^2\le A_0 I_c(\mu)\) uniformly over \(J\). By Cauchy–Schwarz, conditionally on the fixed initial configuration, the probability of a surviving prefix to \(m_J\) is at least \(1/(A_0 I_c(\mu))\). These prefix-existence events decrease, so local finiteness and König's lemma produce an infinite corridor ray with positive probability. Its original path sum is at least \(\delta n^{1/3}/\lambda\) eventually, hence \(\sum_{n\ge1}e^{-S(v_n)}<\infty\). Transience then holds almost surely by the tail argument in §1.

Finally, on a spherically symmetric tree the uniform boundary measure has cylinder masses \(|T_n|^{-1}\) at each depth. Its energy equals
\[
  1+\sum_{n\ge1}\frac{K_c(n)-K_c(n-1)}{|T_n|}.
\]
The series converges under the stated strict liminf by choosing \(c>c_*\) below that liminf. Both sides of the claimed phase are realizable by bounded-degree spherical trees: choose an integer \(D_0\) with \(\log D_0>\beta\) and, beyond a finite prefix, use cumulative branching counts \(\lfloor(\beta n+a n^{1/3})/\log D_0\rfloor\), whose successive increments are zero or one. Give a level offspring number \(1\) or \(D_0\) accordingly. This gives \(\log |T_n|=\beta n+a n^{1/3}+O(1)\) for any specified coefficient \(a\), including arbitrary strict coefficients on either side of \(c_*\).

