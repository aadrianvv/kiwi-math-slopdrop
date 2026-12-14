# The sharp stretched-exponential rate for polar inner products

Research draft. Proposed proof, pending independent review. This is a companion to [the main theorem](PROOF.md), [the exponential-rate formula](RATE.md) and [the quarter transition](PHASE.md), in their common 1-symmetric setting.

## 1. Result

Let \(K\subset\mathbb R^n\) range over convex bodies invariant under all coordinate sign changes and permutations. For independent uniform \(X\in K,\ Y\in K^\circ\), let \(p_K(c)\) be the probability that \(X\cdot Y\ge c\), and \(q_K(c)\) the probability that \(X\cdot Y\ge c\|X\|_K\|Y\|_{K^\circ}\).

For each bounded nonnegative nondecreasing function \(F\) on \((0,1)\) with positive mean, set
\[
         P_F(t)=\int_t^1 F,\qquad r_F(t)=\int_0^t\frac{ds}{P_F(s)} .
\]
For \(0<c<1\), put
\[
 D(c)=\inf_{F,G}\left\{\|F\|_\infty\|G\|_\infty:
          \int FG\le1,\quad \int r_F r_G\le1-c\right\},           \tag{1}
\]
with integrals on \((0,1)\), essential suprema and the convention \(\inf\varnothing=+\infty\).

**Theorem.** We have
\[
 \lim_n\frac1{\sqrt n}\log\sup_K p_K(c)
   =\lim_n\frac1{\sqrt n}\log\sup_K q_K(c)
   =-2\sqrt{c\,D(c)}.                                             \tag{2}
\]
For \(0<c<1/4\), \(D(c)\) is finite and positive. Thus in this range the optimal tail is \(\exp(-(2\sqrt{c D(c)}+o(1))\sqrt n)\). For \(c\ge1/4\), \(D(c)=+\infty\). In particular at exactly \(1/4\) the optimal negative log probability grows faster than \(\sqrt n\) but slower than \(n\), by [the quarter transition](PHASE.md). The separate [endpoint theorem](ENDPOINT.md) determines the precise order there. Formula (1) is a variational constant, not a claimed closed form.

The crucial issue for the upper bound is uniformity for bodies changing with dimension. We first approximate both bodies of the polar pair by order-statistic balls with log volume cost \(o(\sqrt n)\). Their sorted-coordinate laws are represented by exponential spacings. Bulk ranks concentrate on the faster \(n\) scale, leaving an extremal event at speed \(\sqrt n\) to be priced by just the two terminal scores.

## 2. Some properties of the score problem

For \(m=\int F\) and \(v(t)=-\log(1-t)\) we have
\[
 m(1-t)\le P_F(t)\le \min(m,(1-t)\|F\|_\infty),\qquad
 \max(t/m,v(t)/\|F\|_\infty)\le r_F(t)\le v(t)/m .                 \tag{3}
\]
Thus \(D(c)\ge2/(1-c)\). By reciprocal rescaling in (1) we may arrange \(\int F=\int G=m\), in which case \(1/\sqrt3\le m\le1\) by (3) and Chebyshev's inequality for increasing functions.

The step scores used in [PHASE.md, §4](PHASE.md) (namely \(G=1,\ F=\varepsilon+(1-\varepsilon)\varepsilon^{-1}\mathbf1_{\{t>1-\varepsilon\}}\)) give finite \(D(c)\) for \(c<1/4\). Conversely the overlap inequality [PHASE.md, (4)](PHASE.md) is **strict** for the bounded scores in (1). To see this, approximate such scores by their averages on equal rank intervals. They converge almost everywhere with unchanged means; (3) gives dominated convergence for the primitives and products. Moreover the proof of that inequality in §2 there gives, with \(A(x)=P_F(1-x), B(x)=P_G(1-x)\), the pointwise bound
\[
 \left(\int FG\right)\int_0^y x\left(\frac1{A(x)B(y)}
                             +\frac1{A(y)B(x)}\right)dx\ge 3y/2
                    \qquad(0<y<1)
\]
also for the limiting scores, by (3). The left side is at least \(\int FG/(\|F\|_\infty\|G\|_\infty)>0\) independently of \(y\), giving strictness upon integration near zero. Thus (1) is infeasible for \(c\ge1/4\).

For lower constructions we may require \(\int r_F r_G<1-c\) strictly without changing a finite infimum in (1). It suffices to consider equality. Add \(s\mathbf1_{(1-\varepsilon,1)}\) to \(F\), with \(0<s\le1\), and call the result \(\widehat F\). The increase in \(\int F G\) is at most \(s\varepsilon\|G\|_\infty\). On the other hand the decrease in \(\int r_F r_G\) is at least \(c_0 s\varepsilon\log^2(1/\varepsilon)\) for all sufficiently small \(\varepsilon\), where \(c_0>0\) depends only on the two original scores. Indeed for \(t\le1-\varepsilon\)
\[
 r_F(t)-r_{\widehat F}(t)
    =\int_0^t \frac{s\varepsilon}{P_F(u)P_{\widehat F}(u)}\,du
       \ge \frac{s\varepsilon}{\|F\|_\infty(\|F\|_\infty+1)}
                    \left(\frac1{1-t}-1\right).
\]
Multiply by \(v(t)/\|G\|_\infty\) and integrate. Dividing \(\widehat F\) by \(1+s\varepsilon\|G\|_\infty\) restores the first budget while keeping the second strict. Choose \(\varepsilon\) small, then \(s\downarrow0\).

## 3. An approximation with log loss \(o(\sqrt n)\)

As in [RATE.md, §2](RATE.md), normalize \(A=\sqrt n K,\ B=n A^\circ\) so \(A,B\subset[-\sqrt n,\sqrt n]^n\), by a preliminary scalar change to \(K\). Write \(x_i^\uparrow\) for the increasing rearrangement of magnitudes. For nonnegative nondecreasing scores \(F_i\) with positive sum let
\[
        S_i=\sum_{j=i}^n F_j,\qquad W_F=\{x:\sum_i F_i x_i^\uparrow\le n\}.
\]
Recall the construction: maximize \(\sum_i\log d_i\) in \(A\), \(d_i=m_i-m_{i-1}\), over increasing \(m\), \(m_0=0\). The maximizing increments are positive and the gradient \(F_i=1/d_i-1/d_{i+1}\) (last term \(F_n=1/d_n\)) is nonnegative and nondecreasing by the sign and permutation tests at a support point. It satisfies \(F\in B,\ A\subset W_F,\ S_i=1/d_i\). In particular the \(d_i\) are nondecreasing and lie in \([n^{-3/2},\sqrt n]\). Doing this for \(B\) gives scores \(G\in A,\ B\subset W_G\). In particular \(n^{-1}\sum_i F_iG_i\le1\).

We improve the volume estimates to
\[
               \log(|W_F|/|A|),\quad\log(|W_G|/|B|)
                                      =o(\sqrt n)                 \tag{4}
\]
uniformly. Work in the increasing positive chamber and let \(E_i\) be independent standard exponential variables, \(1\le i\le n\). It suffices to find an event of probability \(\ge\exp(-o(\sqrt n))\) where
\[
            \sum_{j=1}^k d_j(E_j-1)\le0\quad(1\le k\le n),\qquad
            \sum_j E_j\ge n-o(\sqrt n).                           \tag{5}
\]
Indeed with increments \(d_i E_i\), the first condition gives membership of the partial-sum vector in \(A\) by coordinate domination by \(m\). Its chamber volume lower bound is the event probability times \((\prod d_i)\exp(n-o(\sqrt n))\), by change of variables. The corresponding chamber volume of \(W_F\) is \((\prod d_i)n^n/n!\) by the simplex formula, proving (4) by Stirling. The identical argument works for \(B\).

Set \(\eta=n^{-1/4}\) and group the increments into consecutive blocks of ratio at most \(1+\eta\), by geometric bins. There are \(J=O(n^{1/4}\log n)\) blocks. In a block of length \(m\) put \(H=\sqrt m\log n\) and \(k=\min(m,\lceil 4\eta H\rceil)\). Require the first \(k\) exponentials of this block to be at most \(1/2\). For the remaining \(\ell=m-k>0\), require all partial sums of the centered exponentials to be in \([-H,0]\), with their final sum in \([-1,0]\). This last event has probability at least \(c_1 n^{-3/2}\) for a numerical \(c_1>0\) and large \(n\), uniformly. Indeed the sum of \(\ell\) exponentials lands in \([\ell-1,\ell]\) with probability at least a constant times \(1/\sqrt\ell\) by the gamma density and Stirling (also directly for \(\ell=1\)). Given nonpositive total centered sum, some cyclic shift has every prefix nonpositive by starting at a largest partial sum, losing a factor at most \(\ell\). The chance a centered prefix dips below \(-H\) is at most \(\ell\exp(-H^2/(2\ell))\) by a union bound and \(\mathbb E e^{-s(E_i-1)}=e^s/(1+s)\le e^{s^2/2}\) for \(s\ge0\). This is negligible. For \(\ell=0\) no further condition is needed.

The first \(k\) terms give a negative weighted surplus of at least \(k d_{\min}/2\) in magnitude, where \(d_{\min}\) is the block minimum. In the remaining portion any weighted centered prefix is at most \(\eta d_{\min} H\) by summation by parts (last weight times a nonpositive sum, plus the weight increments times numbers in \([0,H]\)). Hence all weighted centered prefixes within the block are nonpositive. The unweighted total centered sum there is at least \(-k-1\). Finally
\[
       \sum_{\rm blocks}(k+1)=O(J+\eta\sqrt{Jn}\log n)=o(\sqrt n)
\]
by Cauchy–Schwarz, and \(J\log n=o(\sqrt n)\). Independence gives (5) with the asserted cost, as required.

## 4. Ranks in the weighted balls

Identify score vectors with their step functions on equal rank intervals. For \(x\) uniform on \(W_F\), the ordered magnitudes are distributed as
\[
           x_i^\uparrow=\frac n{E_0+\sum_{j=1}^n E_j}
                                \sum_{j=1}^i\frac{E_j}{S_j},     \tag{6}
\]
where \(E_0,\ldots,E_n\) are independent standard exponentials. This follows from the change to successive increments in the ordered chamber and the uniform-simplex law of normalized exponentials. The coordinate permutation and signs are uniform and independent of the sorted magnitudes. Below, samples in \(W_F,W_G\) are independent. The ordered step function for \(x\) is denoted by \(f_x\).

Here are two uniform estimates from (6).

* If \(m_F=\int F>0\), then for every fixed \(0<\delta<1\), \(\varepsilon>0\),
\[
    \mathbb P\!\left(
       \sup_{0<t\le1-\delta}
            m_F |f_x(t)-r_F(t)|>\varepsilon\right)
                              \le e^{-c_{\delta,\varepsilon}n}    \tag{7}
\]
for all large \(n\), with \(c_{\delta,\varepsilon}>0\). Use the convention \(i=\lceil nt\rceil\). The normalization factor differs from one by more than a fixed tolerance with exponentially small probability by the exponential moment bound. For the indicated ranks \(S_j\ge m_F(n-j+1)\ge m_F\delta n\). Thus every centered sum with coefficients \(m_F/S_j\) has tails at a fixed tolerance bounded by \(2e^{-c n}\) uniformly by Chernoff: the coefficients are at most \(1/(\delta n)\), their squared sum at most \(1/(\delta^2 n)\), and \(\log\mathbb E e^{s(E_j-1)}\le 2s^2\) for \(|s|\le1/2\). Take a union bound over ranks. The sums with \(E_j=1\) are left Riemann sums for \(m_F r_F\); the error is \(O_\delta(1/n)\) by monotonicity and the bound on the integrand through these ranks (use \(1-\delta/2\) for large \(n\)). This proves (7).

* Suppose \(m_F\ge m_*>0\), and for some \(0<\delta<1\) the terminal average \(\delta^{-1}\int_{1-\delta}^1 F\) is at least \(T>0\). For each \(\varepsilon>0\), off an event of probability at most \(e^{-c' n}\), the coordinates can be jointly dominated by
\[
                    |x_i|\le L+(1+\varepsilon)U_i/T,             \tag{8}
\]
where \(U_i\) are independent standard exponentials and \(L,c'>0\) are constants depending only on the fixed parameters \(\delta,\varepsilon,m_*,T\). Indeed in (6) bound the prefactor by \(1+\varepsilon\), the contribution through rank \(\lfloor(1-\delta)n\rfloor\) by a constant as in (7), and the remaining denominators by \(S_j\ge T(n-j+1)\), up to one rounding rank. To be precise, include any rank with \(n-j+1>\delta n\) in the bounded contribution. The sums \(\sum_{j\le i}E_j/(n-j+1)\) are the order statistics of \(n\) independent standard exponentials, by their ordered density. Unscrambling by the same independent uniform permutation gives (8). Its exceptional event can be taken independent of the coordinate signs.

## 5. Upper estimate

Take a sequence of bodies in dimensions tending to infinity along which \(p_K(c)\ge e^{-C_0\sqrt n}\) for some fixed \(C_0\); any subsequence relevant to a finite upper limit can be so chosen. Work with the normalized scores from §3. In the product of the two weighted balls the event
\[
                 \mathcal E=\{x\in A,\ y\in B,\ x\cdot y\ge nc\}
\]
has probability \(p_K(c)\exp(-o(\sqrt n))\) by (4). On \(\mathcal E\) we always have \(\int f_x f_y\le1\) by polarity and signed permutations.

By reciprocal rescaling of the two bodies and the scores arrange \(\int F=\int G=m_n\). Indeed \(A\mapsto aA,\ B\mapsto B/a\) changes \(F,G\) into \(F/a,aG\), preserving (4) and the event probability; the original coordinate bounds are no longer needed. Now \(m_n\le1\) by monotonicity and \(\int FG\le1\). Also \(m_n\ge m_*>0\) for all sufficiently large \(n\): apply (7) on ranks \([1/4,1/2]\), using (3) to give \(m_n f_x,m_n f_y\ge1/8\) there off exponentially small exceptions. These ranks overlap \(\mathcal E\) in the sense that some samples in \(\mathcal E\) satisfy both bounds, forcing \(1\ge\int f_x f_y\ge1/(256m_n^2)\).

After subsequence extraction, \(m_n\to m>0\), and \(F(t)dt,\ G(t)dt\) converge weakly on \([0,1]\) to finite measures \(\mu,\nu\). We retain \(F,G\) here for the varying scores. The limits have nondecreasing densities on \([0,1)\), possibly with an additional atom at 1: on \([0,1-\delta]\) the scores are bounded by \(1/\delta\), so this follows by monotone-function selection and a diagonal subsequence. Define
\[
     P_\mu(t)=\mu([t,1]),\quad r_\mu(t)=\int_0^t\frac{ds}{P_\mu(s)},
     \quad T_\mu=\sup_{0<\delta<1}\mu([1-\delta,1])/\delta ,
\]
and similarly for \(\nu\). In particular \(r_F\to r_\mu\) on compact rank intervals below 1 by weak convergence, (3) and dominated convergence; likewise for \(G\).

**The core budget.** We claim
\[
                         \int r_\mu r_\nu\le1-c .                \tag{9}
\]
Fix \(0<\delta<1/4\). Remove from the dot product the union of the indices of the \(\lceil\delta n\rceil\) largest magnitudes in either vector. The product sum on the remaining indices exceeds \(\varepsilon n\) with probability at most \(e^{-c'' n}\) for fixed \(\varepsilon>0\). Indeed those magnitudes are bounded by a constant except with exponentially small probability by (7) and (3). Given the magnitudes, the signs are independent uniform signs, so Hoeffding's inequality applies. On \(\mathcal E\) outside these exceptions the removed terms must contribute at least \((c-\varepsilon)n\). By rearrangement their sum is at most \(n\) times the integral of \(f_x f_y\) on the top \(2\lceil\delta n\rceil\) ranks. Consequently the integral on \((0,1-3\delta)\) is at most \(1-c+\varepsilon\) for large \(n\). The event still admits samples satisfying (7) for both arrays at any fixed tolerance. Thus by taking that tolerance to zero after the limit, \(\int_0^{1-3\delta}r_\mu r_\nu\le1-c+\varepsilon\). Send \(\varepsilon,\delta\downarrow0\) to obtain (9).

**The spike cost.** Take arbitrary finite positive \(T<T_\mu,\ S<T_\nu\). For some sufficiently small fixed terminal rank fraction, both corresponding score averages exceed \(T,S\) eventually, by monotonicity and weak convergence. By (8), apart from exponentially small exceptions,
\[
       |x_i y_i|\le Z_i=(L+a U_i)(L+b V_i),\qquad
              a=(1+\varepsilon)/T,\quad b=(1+\varepsilon)/S ,
\]
where the \(U_i,V_i\) are all independent standard exponentials and \(L\) is a fixed constant. These bounds use no coordinate signs. For \(0<\eta<2\) put \(s=(2-\eta)/\sqrt{ab}\). By the arithmetic-geometric mean inequality \(\mathbb E[(1+Z_i^2)e^{s\sqrt{Z_i}}]<\infty\), since the exponent is bounded by \((1-\eta/2)(U_i+V_i)+O(1)\).

The probability of any \(Z_i>cn\) is \(O(ne^{-s\sqrt{cn}})\). On the remaining event, at \(t=s/\sqrt{cn}\), Markov's inequality and the conditional sign moment generating function give the upper bound
\[
    e^{-t cn}
       \left(\mathbb E[\cosh(t Z_1)\mathbf1_{\{Z_1\le cn\}}]\right)^n
                   \le \exp(-s\sqrt{cn}+O(1))
\]
for a dot product at least \(cn\) outside the exceptions. Here \(\cosh v\le1+v^2 e^{|v|}\) and \(tZ_1\le s\sqrt{Z_1}\) on that range. Hence (4), followed by \(\varepsilon,\eta\downarrow0\), gives
\[
                 \limsup_n n^{-1/2}\log p_K(c)\le-2\sqrt{cTS}.
\]
The assumed probability lower bound forces both \(T_\mu,T_\nu\) finite. Thus the measures have no terminal atoms, and their densities are bounded by these numbers, which equal their essential suprema. By almost-everywhere convergence of the scores on a further subsequence and Fatou, the product of the two densities has integral at most one. They are feasible in (1) by (9). Taking \(T,S\) up to the two suprema proves the upper bound in (2) for \(p_K\), applying this argument to subsequences approaching the limsup. The transfer to \(q_K\) is in §6.

## 6. Matching construction and cone tails

Take any feasible scores \(F,G\) in (1) with \(\int r_F r_G<1-c\), as permitted by §2. Write \(T=\|F\|_\infty,\ S=\|G\|_\infty\). Choose \(u,v>0\) with
\[
                   c<uv<1-\int r_F r_G ,
\]
and choose sufficiently narrow closed positive intervals \([u_-,u_+],[v_-,v_+]\) with \(u,v\) in their interiors and
\[
               u_-v_->c,\qquad u_+v_++\int r_F r_G<1 .             \tag{10}
\]
Use the vectors \(F^{(n)},G^{(n)}\) of averages on the \(n\) equal intervals. By monotonicity the average of their products is at most \(\int F G\le1\), applying Chebyshev on each interval. Their last entries tend to \(T,S\).

For \(x\) uniform on \(W_{F^{(n)}}\), take the following signed-permutation invariant set of good vectors:
\[
        x_n^\uparrow/\sqrt n\in[u_-,u_+],\qquad
              \|f_x\mathbf1_{(0,1-1/n)}-r_F\|_2\le\tau,          \tag{11}
\]
where \(\tau>0\) is any sufficiently small fixed tolerance. Its probability is at least
\(\exp(-(uT+o(1))\sqrt n)\).
Indeed in (6) require
\[
               u F_n^{(n)}\sqrt n\le E_n\le u F_n^{(n)}\sqrt n+1 .
\]
This event alone has the stated cost. Given it, the prefactor in (6) tends to one in probability by independence of the other exponentials. For the unnormalized sums through rank \(n-1\), convergence to \(r_F\) on each fixed compact rank interval below 1 follows as in (7) and by convergence of the averaged-score primitives. The squared expectation bound for the \(i\)-th such sum is
\[
      \mathbb E\left(\sum_{j\le i}\frac{E_j}{\sum_{k\ge j} F_k^{(n)}}\right)^2
                \le C_F \left(1+\log^2\frac{n}{n-i+1}\right).
\]
This follows by replacing all denominators by \((n-j+1)\int F\) from below and summing the means and variances. In particular the sum through \(n-1\) is \(o(\sqrt n)\) in probability, and the expected squared \(L^2\) contribution from ranks in \((1-\delta,1-1/n)\) vanishes as \(\delta\downarrow0\) after \(n\to\infty\), by integrability of \(1+\log^2(1-t)\). These facts and (3) give (11) with conditional probability tending to one. The construction for \(y\) in \(W_{G^{(n)}}\) is identical with \(v,S\).

Now take \(A\) to be the convex hull of the good \(x\)'s in this weighted ball together with all signed permutations of \(G^{(n)}\), and take \(B=nA^\circ\). This is a polar pair of bodies in the scaled convention: the generating sets are compact and the signed permutations of a nonzero vector span the space. All good \(y\)'s lie in \(B\), since their sorted magnitude product with any good \(x\), divided by \(n\), is at most
\[
      u_+v_++\int r_F r_G+\tau(\|r_F\|_2+\|r_G\|_2)+\tau^2<1
\]
for sufficiently small \(\tau\), and the tests against \(G^{(n)}\) hold by definition of their weighted ball. Also \(A\subset W_{F^{(n)}},\ B\subset W_{G^{(n)}}\) by construction and the score product inequality. Thus in \(A\times B\) the probability of having two good vectors is at least the product of their weighted-ball probabilities. Conditional on good vectors, their largest coordinates align with probability \(1/n\) (ties are null); the signs match there with probability \(1/2\); and independently the remaining signed sum is nonnegative with probability at least \(1/2\) by symmetry. By (10) this gives \(x\cdot y\ge cn\).

Consequently, using \(K=A/\sqrt n\),
\[
          \liminf_n n^{-1/2}\log\sup_K p_K(c)\ge -uT-vS .
\]
Let \(uv\downarrow c\) with \(uT=vS\), and optimize over the scores using §2 to give the matching bound.

Finally \(D(c)\) is left continuous on \((0,1)\) in the extended sense. It is nondecreasing. If it stays bounded up to \(c\) from below, take approximate minimizers at thresholds increasing to \(c\). Balance their two essential suprema to be equal by reciprocal rescaling, so both are bounded uniformly. The means are bounded below, since their product is at least \(1/3\) by (3) and feasibility. By selection on monotone functions pass to almost-everywhere limits of the scores; dominated convergence using (3) gives both constraints at \(c\), and their limiting essential suprema cannot exceed the limiting bounds. Thus \(D(c)\) does not jump. For \(0<c'<c\) radial integration as in [RATE.md, §5](RATE.md) gives
\[
             p_K(c)\le q_K(c)\le p_K(c')/(1-(c'/c)^{n/2})^2.
\]
Left continuity and the ordinary tail limit imply the cone limit in (2).
