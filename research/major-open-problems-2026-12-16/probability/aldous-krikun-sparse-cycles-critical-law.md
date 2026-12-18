# Exact critical-logarithmic and sublogarithmic laws for sparse Euclidean cycles

Research draft, December 18, 2026.

Let \(d\ge2\), \(Q_n=[0,n^{1/d}]^d\), and sample either a rate-one Poisson process in \(Q_n\) or \(n\) independent uniform points there. Write \(L(n,m)\) for the least Euclidean length of a cycle through exactly \(m\ge3\) distinct sampled points, and \(+\infty\) if unavailable. All logarithms are natural. Let \(c_*=c(0+)>0\) be the Aldous–Krikun constant in this dimension.

**Theorem.** There is a finite continuous convex nonincreasing function \(I_d:(0,\infty)\to[0,\infty)\), strictly decreasing from \(+\infty\) to \(0\) on \((0,c_*)\) and zero on \([c_*,\infty)\). Specifically, if \(q_m(a)\) is the probability in a whole-space rate-one Poisson process of an \(m\)-cycle of length at most \(am\) with at least one vertex in \([0,1)^d\), then
\[
 I_d(a)=\lim_{m\to\infty}-m^{-1}\log q_m(a).
 \tag{1}
\]
The anchored slab formula (4) below characterizes the same function by an infimum, without an unspecified limiting subsequence.

1. If \(m_n/\log n\to\theta\in(0,\infty)\), in both sample models
   \[
     L(n,m_n)/m_n \xrightarrow{\mathbb P} a_\theta,\qquad
     I_d(a_\theta)=1/\theta,\quad 0<a_\theta<c_* .
     \tag{2}
   \]
   For any fixed \(a\in(0,c_*)\), the largest cardinality of a cycle of mean length at most \(a\), divided by \(\log n\), converges in probability to \(1/I_d(a)\). At any fixed \(a\) off the threshold, the proof also gives the logarithmic probability exponents in §3.
2. There is a finite real constant \(\kappa_d\), characterized by the deterministic configuration integrals (9)–(11), for which \(I_d(a)=d\log(1/a)+\kappa_d+O_d(a)\) as \(a\downarrow0\). If \(m_n\to\infty\) and \(m_n=o(\log n)\), then in both sample models
   \[
      \frac{L(n,m_n)}{m_n\, n^{-1/[d(m_n-1)]}}
        \xrightarrow{\mathbb P} \exp(\kappa_d/d).
      \tag{3}
   \]
   In particular \(a_\theta\sim \exp(\kappa_d/d)\exp[-1/(d\theta)]\) as \(\theta\downarrow0\), whereas \(a_\theta\uparrow c_*\) as \(\theta\uparrow\infty\).

**Original question and existing bounds.** [Aldous–Krikun, ALEA 1 (2006), pp. 89–109, Open Problem 5, p.92](https://alea.impa.br/articles/v1/01-05.pdf#page=4) ([readable arXiv p.6](https://arxiv.org/pdf/math/0509492#page=6)) asked for convergence to \(c_*\) in the regime \(m=o(n)\), \(m\) faster than every power of \(\log n\), and a polylogarithmic upper bound for the largest subcritical Poisson cycle. The [existing logarithmic-scale theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/01da6830ccb554461423cd03c0777fb0ec030c12/research/major-open-problems-2026-12-16/probability/aldous-krikun-logarithmic-sparse-cycles.md) already improves this to the threshold \(\log n\), proves an exponential upper bound for short origin-rooted paths below \(c_*\), and gives convergence to zero below the logarithmic scale. We use that upper bound (§1 there); the new assertions are the nonconstant critical curve and the exact smaller-scale normalization, not the original order-of-magnitude result a second time. The fixed-density Poisson limit used below is Aldous–Krikun Lemma 3.3, p.94. Their [2006 simulation appendix](https://www.stat.berkeley.edu/~aldous/Papers/me110-app.pdf) concerns numerical bounds for \(c_*\), not the critical curve. Targeted title, exact problem, and sparse-cycle rate searches found no equivalent curve or uniform growing-\(m\) sublogarithmic law. Neither a closed form for \(c_*\) or \(\kappa_d\), nor the variance or strict-monotonicity questions of the original paper, is claimed.

## 1. Independent slabs and the exact anchored rate

For \(u\in\mathbb Z^d\) write \(C_u=u+[0,1)^d\). Set \(D=2\sqrt{d+3}\). For integers \(m\ge3\) and \(a>0\), let \(p_m(a)\) be the maximum over integers \(w\ge0\) and \(b\in\mathbb Z^{d-1}\) of the probability of the following event: there is an \(m\)-cycle of length at most \(am-D\), all its vertices are in the slab \([0,w+1)\times\mathbb R^{d-1}\), and it has a vertex in each of \(C_0\) and \(C_{(w,b)}\). If no qualifying type exists put \(p_m(a)=0\). A cycle of length at most \(am\) has Euclidean diameter at most \(am\), so only \(O_{d,a}((1+m)^d)\) pairs \((w,b)\) can have positive probability. Each event actually uses points in the intersection of its slab with the bounded \(am\)-neighborhood of \(C_0\), and is measurable by enumerating the finitely many points there. For each fixed \(a>0\), every sufficiently large \(m\) has \(p_m(a)>0\): use \(w=0,b=0\) and \(m\) points in a sufficiently small fixed positive-volume cube inside \(C_0\). A traversal of these points costs at most \(m\) times the cube diameter, which can be made less than \(a/2\).

For \(j,k\ge3\), take maximizing types \((w_1,b_1),(w_2,b_2)\) for budgets \(a,b'\), respectively. Place the second slab by translation \((w_1+1,b_1)\), so the two slabs are disjoint, the two events are independent, and the right anchor cube of the first and the left anchor cube of the second have the same transverse coordinates and adjoining first-coordinate intervals. Their vertices are within \(\sqrt{d+3}\) of one another. Traverse both cycles and the two connectors between these vertices; shortcut repeated visits using the triangle inequality, retaining each of the \(j+k\) distinct vertices once. The resulting cycle lies in the combined slab, meets its prescribed anchors \(0\) and \((w_1+1+w_2,b_1+b_2)\), and costs at most \(aj+b'k-D\). Consequently
\[
 p_{j+k}\!\left(\frac{aj+b'k}{j+k}\right)\ge p_j(a)p_k(b').
\]
Setting \(a=b'\) shows
\[
 I(a):=\lim_{m\to\infty}\frac{-\log p_m(a)}m
       =\inf_{m\ge3}\frac{-\log p_m(a)}m .
 \tag{4}
\]
For clarity, the eventual positivity is enough for this Fekete argument: for any fixed \(k\ge3\) with \(p_k(a)>0\), write each large \(m\) as a multiple of \(k\) plus a residue in a fixed interval of \(k\) consecutive integers beyond the eventual positivity threshold. The costs of those residues are bounded. Thus the limsup is at most \(-\log p_k(a)/k\) for every such \(k\); the reverse inequality for the liminf follows from the infimum. In particular \(I\) is finite everywhere on \((0,\infty)\). It is nonnegative and nonincreasing.

For rational \(t\in(0,1)\) use the mixed inequality at arbitrarily large \(j,k\) with \(j/(j+k)=t\) to get \(I(ta+(1-t)b')\le tI(a)+(1-t)I(b')\). For irrational \(t\), when \(a\ne b'\) approximate \(t\) by rationals whose mixed arguments approach the desired argument from below; monotonicity gives the same inequality without assuming continuity. The equal-argument and endpoint cases are immediate. Thus \(I\) is convex and, being finite on the open interval, continuous there.

Certainly \(p_m(a)\le q_m(a)\). Conversely any cycle in the event of \(q_m(a)\) has all vertices within distance \(am\) of a point of \(C_0\). Take the integer cube indices of its leftmost and rightmost vertices in the first coordinate, breaking ties if necessary. There are \(O_{d,a}((1+m)^{2d})\) ordered pairs of possible cube indices. Translating by the negative left index gives one of the slab events counted by \(p_m(a+\eta)\), for any fixed \(\eta>0\) and \(m\) with \(\eta m\ge D\): the slab covers all vertex first coordinates, and the length reserve is paid. Measurability already follows from the bounded witness property; no data-dependent translation of the process is used for probabilities, just a union over deterministic types and translation invariance for each. Hence
\[
 p_m(a)\le q_m(a)\le C_{d,a}(1+m)^{2d}p_m(a+\eta)
       \quad(\eta m\ge D).
\]
The limit (1) follows from (4) and continuity. The same limit holds with any fixed translated cube of positive side as anchor, since either cube can be covered by finitely many translates of the other.

## 2. Range, threshold and strictness of the rate

For \(a<c_*\), choose \(a<b'<c_*\). Opening the cycle at an anchor vertex gives a rooted path through \(m-1\) other vertices of length \(\le am\le b'(m-1)\) for all sufficiently large \(m\). The [Mecke formula](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf#page=38) bounds the probability of such an anchor by the expected number of qualifying anchors in \(C_0\), which is at most \(\mathbb P(T_{m-1}\le b'(m-1))\) in the original rate-one whole-space model. The previously established rooted exponential bound therefore gives \(I(a)>0\). This uses the prior bound only for positivity, not existence or identification of \(I\).

For \(a>c_*\), choose fixed \(\delta\in(0,1)\), \(\rho>0\) with \((1+\rho)c(\delta)<a\). In a Poisson cube of volume \((1+\rho)m/\delta\), with probability \(1-o(1)\) its \(\lceil\delta N\rceil\) selected vertices, where \(N\) is the Poisson count, suffice to realize a cycle of length at most \(am\) through at least \(m\) vertices. This follows from \(N\) divided by the cube volume tending to one and Aldous–Krikun's fixed-density limit. Delete excess vertices by shortcutting. This cube is covered by \(O_{d,\delta,\rho}(m)\) unit cubes, so a deterministic union bound implies \(q_m(a)\ge (1-o(1))/O_{d,\delta,\rho}(m)\). Thus \(I(a)=0\) above \(c_*\) and by continuity at \(c_*\).

For \(a>0\), count possible ordered tuples starting in \(C_0\) and omit the closing-edge requirement. The [factorial-moment formula](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf#page=42) and an exponential bound on the length indicator give
\[
 q_m(a)\le e^{\tau am}
   \left(\int_{\mathbb R^d} e^{-\tau|z|}\,dz\right)^{m-1}
       \qquad(\tau>0).
 \tag{5}
\]
The first point has integral one and successive differences are unconstrained. Taking \(\tau=1/a\) gives \(I(a)\ge d\log(1/a)-O_d(1)\). For \(0<a<b'<c_*\), convexity between \(a\) and \(c_*\) gives \(I(b')\le I(a)(c_*-b')/(c_*-a)<I(a)\). This proves the range and unique inverse in (2).

## 3. The box and the fixed-count process

Let \(E(n,m,a)\) denote existence of the required cycle in \(Q_n\). For a fixed \(a>0\) and \(m\asymp\log n\), cover \(Q_n\) by \(U=O_d(n)\) unit cubes and pack \(B=\Omega_{d,a}(n/(1+m)^d)\) disjoint cubes of side \(2am+3\) inside it. In each packed cube place one interior unit anchor so that all points within distance \(am\) of this anchor are inside the cube. The whole-space anchor event depends only on this neighborhood, so the \(B\) events are independent and each has probability \(q=q_m(a)\). In the rate-one model,
\[
 1-(1-q)^B\ \le\ \mathbb P(E(n,m,a))\ \le\ \min(1,Uq).
 \tag{6}
\]
One can also bound failure below: for each covering cube the event that no qualifying \(Q_n\)-cycle uses one of its vertices is decreasing under adding points and has probability at least \(1-q\). The [Poisson Harris–FKG inequality](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf#page=229), Theorem 20.4 with \(B=\varnothing\), applied successively, gives
\[
 (1-q)^U\ \le\ \mathbb P(E(n,m,a)^c)\ \le\ (1-q)^B .
 \tag{7}
\]
Here \(q\le1-e^{-1}\) because the anchor cell can be empty. From (1), (6), and (7), if \(m/\log n\to\theta\), then
\[
 \begin{array}{ll}
 \displaystyle \mathbb P(E(n,m,a))=n^{\,1-\theta I(a)+o(1)} ,
      &\theta I(a)>1,\\
 \displaystyle \mathbb P(E(n,m,a)^c)
        =\exp[-n^{\,1-\theta I(a)+o(1)}],
      &\theta I(a)<1.
 \end{array}
 \tag{8}
\]
Indeed, in the first case \(Bq=o(1)\), and in the second \(-\log(1-q)\) is bounded above and below by positive fixed multiples of \(q\). The number of packed cubes differs from the covering count by at most a polynomial in \(m\) at the exponent scale. Evaluating at any two costs strictly bracketing \(a_\theta\) proves (2) for Poisson sampling. To identify the maximum at fixed \(a<c_*\), take \(m/\log n\) just below \(1/I(a)\) in (6) for a lower bound. For the upper bound sum \(Uq_k(a)\) over every \(k\ge m\); given small \(\epsilon>0\), (1) gives \(q_k(a)\le\exp[-(I(a)-\epsilon)k]\) for all sufficiently large \(k\), so the geometric sum tends to zero when \(m/\log n\) is just above \(1/I(a)\). No monotonicity of the average for cycles of different sizes is required.

A rate-\(\lambda\) process in \(Q_n\) scales to rate one in a cube of volume \(\lambda n\), with cost \(a\lambda^{1/d}\), so (8) for intensity \(\lambda\) has \(I(a\lambda^{1/d})\) in place of \(I(a)\). For the fixed-count model, use an iid uniform sequence in \(Q_n\) and independent counts \(N_\pm\) with means \(\lambda_\pm n\), \(\lambda_-<1<\lambda_+\). The first \(N_\pm\) terms have the corresponding Poisson marginals; both inclusions around the first \(n\) terms hold except with probability \(O(e^{-c n})\) for fixed \(\lambda_\pm\). Both existence and maximum-cardinality events are increasing with the point set. Thus they are sandwiched by the smaller and larger Poisson processes, with this additive error. On the first line of (8) continuity permits choosing both intensities close to one so the two Poisson probabilities stay polynomial with exponents converging to the rate-one exponent. On its second line, for \(0<a<c_*\) and \(\theta I(a)<1\), both stretched-exponential failure powers can be made strictly between \(0\) and \(1\); the coupling error is negligible compared with either bound. Sending \(\lambda_\pm\to1\) proves (8) for the fixed-count sample too in these scopes. This suffices for (2) and the maximum-cardinality result; no binomial failure rate for \(a\ge c_*\) is asserted.

## 4. Configuration entropy and the smaller-scale law

Let
\[
 V_m=\frac1{m!}\int_{(\mathbb R^d)^m}
  1_{\{\text{at least one }x_i\in C_0,\ 
          \text{there is a tour of the }m\text{ points of length }\le m\}}
          \,dx_1\cdots dx_m .
 \tag{9}
\]
It is positive and finite: witness points all lie in a bounded \(m\)-neighborhood of the anchor, and placing all in a sufficiently small subcube gives positive volume. Coinciding points are a null set. Let \(q_m^\lambda(1)\) be the same anchor probability as \(q_m(1)\), at intensity \(\lambda\). The expected number of unordered qualifying \(m\)-sets is \(\lambda^m V_m\), so the anchor probability is at most this number. The following matching estimate, uniform for the simultaneous small-intensity and large-cardinality limit, provides the other direction.

For any fixed mesh size \(h\ge1\), use cubes \(h(u+[0,1)^d)\), \(u\in\mathbb Z^d\). A tour of length at most \(m\) lies in a connected animal of at most \(A_d(m/h+1)\) such cubes containing the one at index zero; adjacency includes diagonal neighbors. To see this, start the tour at an anchor point and divide it by arclength into at most \(\lceil m/h\rceil+1\) pieces. Each piece lies in a ball of radius \(h\) about its starting point, and each ball meets the closures of at most \(5^d\) mesh cubes. For any ball this collection is diagonally connected (e.g. use line segments inside the ball), and successive balls have a common point, which belongs to the closure of a cube counted in both. The first collection includes the anchor mesh cube. The claim holds also for the half-open mesh cubes used to measure configurations: every point has its assigned cube among those with intersecting closure. Finite connected vertex sets of size \(k\) containing the origin in the mesh adjacency graph number at most \((3^d-1)^{2(k-1)}\), by encoding a rooted spanning-tree traversal of \(2(k-1)\) neighbor steps. Hence there are at most \(\exp[C_d(m/h+1)]\) possible animals of the bounded size above.

Sum the integral in (9) restricted to tuples in each possible animal. This sum is at least \(V_m\) because the arclength construction covers every witness. Some deterministic animal \(A\), with volume at most \(A_d h^d(m/h+1)\), has restricted integral at least \(V_m\exp[-C_d(m/h+1)]\). The probability it contains exactly \(m\) Poisson points and that they qualify is \(e^{-\lambda|A|}\lambda^m\) times this restricted integral. It entails the anchor event regardless of points outside \(A\). Thus
\[
 \lambda^m V_m\,
     \exp[-C_d(m/h+1)(1+\lambda h^d)]
       \ \le\ q_m^\lambda(1)\ \le\ \lambda^m V_m
       \qquad(h\ge1).
 \tag{10}
\]
There is no independence assumption about overlapping candidate animals.

For every fixed \(\lambda>0\), scaling space by \(\lambda^{1/d}\) shows that \(-m^{-1}\log q_m^\lambda(1)\to I(\lambda^{1/d})\) by (1) and the fixed-anchor-size observation. Put \(J(\lambda)=I(\lambda^{1/d})+\log\lambda\). For \(0<\lambda\le1\) take \(h=\lambda^{-1/d}\) fixed as \(m\to\infty\) in (10). All lower and upper limits of \(-m^{-1}\log V_m\) lie in \([J(\lambda)-2C_d\lambda^{1/d},J(\lambda)]\). The sequence is bounded (already take \(\lambda=1\)), and the interval lengths tend to zero as \(\lambda\downarrow0\). Thus
\[
 \kappa_d:=-\lim_{m\to\infty}m^{-1}\log V_m
 \quad\text{exists, and}\quad
 0\le I(a)+d\log a-\kappa_d\le 2C_d a \qquad(0<a\le1).
 \tag{11}
\]
More generally, letting \(\lambda\to0\) and \(m\to\infty\) together, (10) first with any fixed \(h\) and then \(h\to\infty\) gives
\[
  q_m^\lambda(1)=\lambda^m\exp[-\kappa_d m+o(m)] .
 \tag{12}
\]
In particular (12) does not require making the convergence of (1) uniform as \(a\downarrow0\).

Now fix \(s\in\mathbb R\) and, for \(m=m_n\to\infty\) with \(m=o(\log n)\), test the mean length
\[
 a=e^{\kappa_d/d+s}\, n^{-1/[d(m-1)]}.
\]
Then \(a\to0\). Scaling positions by \(1/a\) yields a process of intensity \(\lambda=a^d\) in a cube of volume \(n/a^d\); the target mean length becomes one. The covering and packing in (6), now in the scaled cube, have \(U=O_d(n/a^d)\) and \(B=\Omega_d(n/[a^d(1+m)^d])\), respectively. In either case the logarithm of the count times \(q_m^\lambda(1)\), by (12), is
\[
 \log n + d(m-1)\log a -\kappa_d m +o(m)
      = d s(m-1)-\kappa_d+o(m).
\]
For the count estimate we may use the actual unit-grid cover and the maximal regular packing of side \(2m+3\), for which the logarithmic errors are \(O_d(\log(1+m))\); the scaled side is much larger than \(m\). Thus the probability of success tends to zero if \(s<0\), and to one if \(s>0\), proving (3) in the rate-one Poisson model. For intensity \(\lambda_0>0\) first transform to the rate-one cube of volume \(\lambda_0 n\) and multiply distances back by \(\lambda_0^{-1/d}\); the limit in (3) is then \(\lambda_0^{-1/d}\exp(\kappa_d/d)\), since \(\lambda_0^{-1/[d(m-1)]}\to1\). The same two-intensity coupling and then \(\lambda_\pm\to1\) prove (3) in the fixed-count model. Finally (11) in \(I(a_\theta)=1/\theta\) yields the stated small-\(\theta\) equivalent. The leading growth exponent has \(m-1\), rather than \(m\), because the candidate-site count scales with the volume \(n/a^d\); this difference cannot generally be dropped for very slowly growing \(m\).
