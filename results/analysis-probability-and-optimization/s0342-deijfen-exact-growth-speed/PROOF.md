# The exact integrability criterion for finite Deijfen growth speed

[Gouéré–Marchand, *Continuous first-passage percolation and continuous greedy paths model: linear growth* (2008), introduction and Theorem 1.1](https://arxiv.org/pdf/0707.1395#page=3) gave sufficient and necessary radius-tail conditions for linear growth in Deijfen's original model. They agree in \(d=1\), but left a gap for every \(d\ge2\). [Gouéré's habilitation, printed p. 51, Theorem 17 and following discussion](https://www.idpoisson.fr/gouere/hdr.pdf#page=51) restates the open gap between (4.27) and (4.29). We close that gap: an explicit tail integral is necessary and sufficient, and its power gives two-sided dimension-only bounds for the actual radial speed. This is the original dynamic growth law, not its static fast-ball upper comparison.

For a finite nonzero outburst intensity measure \(\nu(dr)\) on positive radii, write \(\eta(dr)=r\,\nu(dr)\) and
\[
  \beta=\frac2{d+1},\qquad \alpha=\frac{d+1}{2d},\qquad
  J=J_d(\eta)=\int_0^\infty \eta([x,\infty))^{2/(d+1)}
                              x^{(d-1)/(d+1)}\,dx.
\]
In Deijfen's probability-law convention take \(\nu=F\), the common radius law. For every \(d\ge2\) there are \(0<c_d<C_d<\infty\) such that the time constant \(m(\nu)\) satisfies
\[
       c_d J^{-(d+1)/2}\ \le\ m(\nu)\ \le\ C_d J^{-(d+1)/2},           \tag{1}
\]
where \(J=\infty\) gives \(m(\nu)=0\). Thus the radial speed \(1/m(\nu)\) is finite exactly when \(J<\infty\), and then it is comparable to \(J^{(d+1)/2}\). At infinite \(J\) the covered set starting from the unit ball contains every ball \(B(0,Mt)\) for all sufficiently large \(t\), almost surely. For example, radius tails comparable to \(r^{-d-1}(\log r)^{-p}\) have finite speed exactly for \(p>(d+1)/2\); the equality example has finite \((d+1)\)-st moment but infinite asymptotic speed.

For the finite-speed bound we use the continuous Poisson-route estimate of [Baslingker–Spivak–Virág (2026), §2 and higher-dimensional Remark 2](https://arxiv.org/html/2611.24341v1#S2), with a deterministic arclength truncation that avoids needing a supremum over path lengths. The converse is not a consequence of large greedy reward: it constructs actual directed passages through multiscale outbursts and pays the delay at every selected center. The mechanism is an additive-intercept bound on expected ball-to-ball cost that survives successive layers at a **fixed** geometric separation. The fixed separation is what extends the construction from sparse or regularly varying examples to arbitrary tails.

## 1. Directed representation and dyadic radius activity

We use the exact [Deijfen–Häggström representation in Gouéré–Marchand §1.1](https://arxiv.org/pdf/0707.1395#page=2): a Poisson mark \((z,u,r)\) of intensity \(dz\,du\,\nu(dr)\) gives a directed edge of charge \(u\) from its center \(z\) to each point of \(B(z,r)\). A finite path must reach \(z\) before paying this outburst delay. The mark \(u\) is a relative delay, not an absolute-time appointment. This Poisson directed passage law is equivalent to the original growing union that, conditional on its present covered region, samples uniformly located new outbursts at total rate equal to its volume when the radius law is a probability. A finite measure of total mass \(\lambda\) merely accelerates that probability-law model by factor \(\lambda\), by deterministic multiplication of the delay coordinate. In this representation adding marks or growing their radii decreases passage times.

For sets \(A,B\), \(T_\nu(A,B)=\sup_{y\in B}\inf_{x\in A} T_\nu(x,y)\) covers all of \(B\). It obeys the set triangle inequality (Gouéré–Marchand Lemma B.2), since directed paths of nonnegative cost can be concatenated and any repeated vertices removed. Their [Lemmas B.3, B.5 and Theorem 2.5](https://arxiv.org/pdf/0707.1395#page=18) yield the deterministic unit-ball expected ball-to-ball and almost-sure point-target time constants, finite expected passage between fixed balls, and the zero-constant growth conclusion. The expected slope is the same when using any fixed radius anchor balls: compare to the unit anchor using the set triangle inequality at both ends, with two bounded expected translation-invariant cross-ball terms. Those terms are finite by Lemma B.3 and a finite covering of the larger ball by translates of the smaller. In particular any bound on this expected slope for any choice of fixed anchor radius bounds \(m(\nu)\).

Set \(r_j=2^j\) and \(\epsilon_j=r_j^{d+1}\nu([r_j,2r_j))\) for \(j\in\mathbb Z\). Then
\[
                         J\asymp_d \sum_{j\in\mathbb Z}\epsilon_j^\beta.  \tag{2}
\]
Indeed dyadic integration compares \(J\) with \(\sum_j (2^{dj}\eta([2^j,\infty)))^\beta\); the lower bound by the true shell activities and the upper bound by geometrically summing their convolutions use \((\sum_i b_i)^\beta\le\sum_i b_i^\beta\). Finally \(2^{dj}\eta([2^j,2^{j+1}))\) lies between \(\epsilon_j\) and \(2\epsilon_j\). This handles atoms by half-open shells and works with infinite values by monotone summation. If \(J<\infty\) then \(\int r^{d+1}\nu(dr)<\infty\): the activities in (2) also have summable first powers. In particular \(\eta\) is finite since \(\nu\) is finite.

## 2. Finite speed: a fixed arclength budget

Assume \(J<\infty\), and fix \(s>0\). The marks with delay \(u\le s r\) project to a spatial marked Poisson process of intensity \(dz\,s\eta(dr)\); call them fast. Each slow directed step has delay at least \(s\) times its Euclidean length. If a candidate finite path starting in the unit ball and reaching \(Re_1\) has total delay at most \(sR/4\), stop its polygonal line after arclength \(R/2\), possible for \(R>2\). The slow steps account for at most \(R/4\) of this prefix. Consequently the sum of radii of the distinct fast centers used by the prefix is at least \(R/4\), including the start of its last edge if that edge is fast. Running from the origin to the start, then along this prefix and back to the origin has length at most \(R+2\); retain only its ordered fast centers and the two origin endpoints, shortcutting between them. The resulting closed route still collects those radii and has length at most \(R+2\). Every such center lies in \(B(0,1+R/2)\).

For fixed \(\delta>0\) the probability of a fast radius exceeding \(\delta R\) with center in this ball tends to zero, since its Poisson mean is bounded by
\[
 C_d R^d(s\eta)((\delta R,\infty))
       \le C_d\delta^{-d}s\int_{\delta R}^\infty r^d\,\eta(dr)=o(1).
\]
For the remaining fast marks, round upward to dyadic upper endpoints so the largest mark is at most \(2\delta R\). By [the BSV finite dyadic Poisson-route bound, detailed in the static companion §1](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/gouere-theret-boolean-first-passage-weaker-tail-positivity.md#1-the-finite-greedy-input), the expected maximum collected mass in a closed origin-rooted route of length \(R+2\) is at most
\[
                  C_d(R+2)(s^\beta J)^\alpha+C'_d\delta R.            \tag{3}
\]
The bound is stated first for finitely many dyadic weight levels; truncate below and pass monotonically to the limit. The largest-mark bound is uniform, and (2) bounds the dyadic sum. This limiting step introduces no moment issue since the total fast measure is finite.

Take \(s=u_d J^{-1/\beta}\) and \(\delta>0\) small, with \(u_d\) dimension-only. By Markov, the chance that the greedy bound permits a reward of at least \(R/4\) in this budget is less than \(1/2\) for all sufficiently large \(R\). With the negligible largest-radius event, the probability of a candidate with delay at most \(sR/4\) stays bounded away from one. If \(T_\nu(B(0,1),Re_1)\le sR/8\), such a candidate exists by approximation of the infimum. The deterministic shape limit consequently gives \(m(\nu)\ge s/8\), the lower bound in (1). We did not assume any special geometry of optimizing paths or any comparison with a uniformly bounded infinite-path greedy supremum.

## 3. A one-layer improvement with an additive intercept

Let \(B_b\) be a fixed anchor ball of radius \(b>0\). Suppose in the old field the expected passage between its translates has the upper envelope
\[
                 \mathbb E T_{\rm old}(B_b,x+B_b)\le D|x|+A
                         \qquad(x\in\mathbb R^d)                      \tag{4}
\]
with \(D>0,A\ge0\). Add an independent monodisperse layer of radius \(R\) and space-time intensity \(\epsilon R^{-d-1}\), with \(b\le R/10\). Choose a dimension-only constant \(a_0>0\) small and keep new delays at most \(aR/\epsilon\), where
\[
             a=\min(D\epsilon/8,a_0),\qquad
             L=R a^{-\beta}\ge6R,\qquad W=\frac18\sqrt{RL}.
\]
Thus every kept delay is at most \(DR/8\), and the kept centers have spatial intensity \(aR^{-d}\). In the block from 0 to \(Le_1\) look for a kept center \(z=(x,z_\perp)\) with \(L/3\le x\le2L/3,\ |z_\perp|\le W\). Its expected count is \(v_{d-1}8^{-(d-1)}/3\), so the probability \(p_d\) of some kept mark is a positive dimension-only constant. Choose the first in lexicographic center order. The chosen delay gives a complete anchor ball at \(v=z+(R/2)e_1\) once \(z\) has been reached. The two old connector center lengths satisfy
\[
        |z|+|Le_1-v|\le L-R/2+4W^2/L\le L-7R/16.
\]
This follows from the quadratic bound for \(\sqrt{x^2+y^2}\), since both axial connector projections are at least \(L/4\). Conditional on the entire new layer, the first connector may be bounded by old full coverage of \(z+B_b\) and the second by the old time to cover \(Le_1+B_b\) starting from \(v+B_b\). Their expected costs obey (4) by independence of the new layer from the old and by stationarity; no independence between the old connectors is used. On failure use the old direct ball-to-ball bound. Accounting for the actual selected delay gives
\[
       \mathbb E T_{\rm new}(B_b,Le_1+B_b)
                     \le D L+2A-s_d DR,\qquad s_d=5p_d/16.            \tag{5}
\]
If \(A\le s_d DR/4\), put \(g_d=s_d/2\). Tile a segment of any length \(l\) by \(\lfloor l/L\rfloor\) blocks and a remainder. Use (5) on the blocks and the old (4) on the remainder; stationarity and the triangle inequality suffice even when all blocks use the same old field. Since \(\lfloor l/L\rfloor\ge l/L-1\), the new envelope is
\[
          D'=D(1-g_d a^\beta),\qquad A'=A+g_d D R .                  \tag{6}
\]
The key is the additive remainder \(g_d D R\), proportional to the saved length, not to the full block \(L\). Choose \(a_0\) so \(D'\ge D/2\). If \(A\le4D R_{\rm old}\), then \(A\le s_d DR/4\) and \(A'\le4D'R\) hold whenever \(R/R_{\rm old}\ge K_d\) for one sufficiently large fixed \(K_d\).

## 4. Arbitrary tails: keep one residue class of scales

First take finitely many nonempty shells in one congruence class modulo an integer \(k_d\) chosen with \(2^{k_d}\ge K_d\). Replace the radii in shell \(j\) by \(r_j=2^j\); this only slows the original model and gives the monodisperse layer of intensity \(\epsilon_j r_j^{-d-1}\). Layers are independent. In increasing order, start with the first nonempty layer. For a single radius \(R\) and activity \(\epsilon\), take anchor radius \(b=R/10\), and along the target direction use steps of length at most \(R/2\). A mark centered in the current anchor ball covers the entire next anchor ball, and the minimum delay among these marks has expectation \(C_d' R/\epsilon\). By the triangle inequality and at most \(2l/R+1\) steps we get (4) with
\[
                   D=C_{\rm mono}/\epsilon,\qquad A\le DR,
\]
for a fixed dimension-only \(C_{\rm mono}\). This also gives a restart if a later \(\epsilon\) is so large that \(D_{\rm old}\epsilon>H_d\), where choose \(H_d\ge 2^{1/\beta}C_{\rm mono}\). In a restart **change the fixed anchor radius** to the new \(R/10\), ignoring the old layers for this particular envelope. This does not change the time constant comparison and prevents paying for the growth of a tiny initial anchor; later steps use this new anchor until a possible future restart. The restart achieves
\[
    D_{\rm new}^{-\beta}-D_{\rm old}^{-\beta}
                       \ge \tfrac12 C_{\rm mono}^{-\beta}\epsilon^\beta .
\]

Otherwise keep the old anchor and use (6), since the ratio of successive chosen radii is at least \(K_d\) and the intercept invariant propagates. Here \(D_{\rm old}\epsilon\le H_d\), hence \(a=\min(D_{\rm old}\epsilon/8,a_0)\ge c_d D_{\rm old}\epsilon\). By \((1-u)^{-\beta}\ge 1+\beta u\), (6) gives
\[
     D_{\rm new}^{-\beta}-D_{\rm old}^{-\beta}
                     \ge \beta g_d D_{\rm old}^{-\beta}a^\beta
                     \ge c_d'\epsilon^\beta .
\]
Thus in either case the inverse power increases by at least a constant times the shell's contribution to (2), and the first layer already satisfies this lower bound. After the finite collection the dominated model has an expected slope at most \(C_d(\sum_{\rm selected}\epsilon_j^\beta)^{-1/\beta}\). The original time constant is no larger. At least one of the \(k_d\) residue classes retains at least a \(1/k_d\) fraction of the full sum (or has infinite sum when the full sum is infinite). Exhaust it by finite subsets, always starting the proof from that subset's smallest radius. This proves the upper bound in (1), including zero when \(J=\infty\).

Finally, for the log-tail example \(\eta([r,\infty))\asymp r^{-d}(\log r)^{-p}\) by integration by parts. Its integrand in \(J\) is therefore comparable to \(r^{-1}(\log r)^{-2p/(d+1)}\); the integral converges exactly for \(p>(d+1)/2\). The zero-speed-constant examples with finite \((d+1)\)-st moment have finite-time nonexplosion in the original event clock: after \(j\) attempted outbursts the covered volume is bounded by \(|B(0,1)|+v_d\sum_{i\le j}R_i^d=O(j)\) almost surely. The successive independent unit exponential waiting budgets divided by those volumes have a divergent sum (the centered harmonic-weighted exponential series converges almost surely). The superlinear conclusion is therefore a large-time shape assertion and not instantaneous explosion.