# One proximal test for proper Hadamard ultralimits, with slope and flow recovery

The fixed-space lower-semicontinuity statement motivating this note was already stated by Igor Stojković, [thesis Lemma 2.2.29 (PDF p. 60)](https://math.leidenuniv.nl/scripties/PhDThesisStojkovic.pdf#page=60). The displayed proof there treats restriction and convexity, without an explicit semicontinuity step; the earlier [2010 report, Definition 2.24 and Lemma 2.25](https://math.leidenuniv.nl/reports/files/2010-14.pdf#page=15) asserts restriction and convexity only. Bačák [2018 preprint Problem 3.7, PDF p. 9](https://arxiv.org/pdf/1807.01355#page=9) repeats his 2014 book Question 2.2.16 about that definition. Section 1 gives the elementary diagonal argument, not a claim of a new resolution of that fixed-space question. The statements of interest are the one-proximal-point criterion without a priori uniform estimates and the ensuing simultaneous slope and flow recovery in varying spaces. Compare the variational-convergence framework of [Kuwae–Shioya, §§ 4–5](https://arxiv.org/pdf/math/0505430#page=39) and the resolvent-to-flow theorem of [Bačák, Theorem 4.4](https://arxiv.org/pdf/1211.0414#page=17). In particular, [Bačák, Theorem 4.5 (proof, PDF pp. 19–20)](https://arxiv.org/pdf/1211.0414#page=19) obtains a uniform affine lower bound and Moreau convergence under assumed varying-space Mosco convergence. Those results assume a convergence relation to a specified limiting space/function or resolvents; here the ultraproduct itself and the lower epilimit are the targets. [Stojković, thesis Theorem 2.2.20(5) (PDF p. 56)](https://math.leidenuniv.nl/scripties/PhDThesisStojkovic.pdf#page=56) gives a closely related, stronger energy-error bound under its assumptions; (7) is included to make the uniform flow step transparent.

## 1. Metric lower epilimit and exact recovery

Let \(\omega\) be a free ultrafilter on \(\mathbb N\). For any pointed metric spaces \((X_n,d_n,o_n)\), write \(X_\omega\) for the pointed metric ultraproduct, and \([x_n]\) for the class of a bounded sequence. A sequence bounded on an \(\omega\)-large set defines the same class after replacing the other entries by \(o_n\). For arbitrary \(f_n:X_n\to[-\infty,+\infty]\) define
\[
 F(x)=\inf_{[y_n]=x}\lim_\omega f_n(y_n).
\]
For every fixed representative \(x=[x_n]\),
\[
 F(x)=\sup_{\delta>0}\lim_\omega\inf_{d_n(y,x_n)<\delta} f_n(y).                 \tag{1}
\]
Indeed every equivalent sequence eventually along \(\omega\) lies in each fixed \(\delta\)-ball. Conversely let \(L\) be the right side. If \(L\) is real, the set of indices admitting some \(y\) within \(1/j\) of \(x_n\) with \(f_n(y)<L+1/j\) is \(\omega\)-large. Intersect the first \(j\) such sets and \(\{n\ge j\}\) to form a decreasing family \(B_j\); for each \(n\), choose the \(y\) furnished by the largest \(j\) with \(n\in B_j\), or \(x_n\) if none. This is a bounded equivalent sequence with value limit at most \(L\). Use thresholds \(-j\) instead when \(L=-\infty\); when \(L=+\infty\) the first inequality suffices and the original representative attains it. Thus the infimum is always attained at the level of sequences.

If \(F(x)>a\), choose \(b>a\) and a radius \(\delta>0\) such that the ultralimit of the infima in (1) exceeds \(b\). Every representative of every \(z\) with \(d_\omega(z,x)<\delta/2\) is within \(\delta\) of \(x_n\) on an \(\omega\)-large set. Hence \(F(z)\ge b\). In particular \(F\) is lsc. Equivalently, its real-height epigraph in \(X_\omega\times\mathbb R\) is the metric ultralimit of the coordinate epigraph relations (membership on an \(\omega\)-large set suffices). To see the reverse inclusion at a finite height \(a\ge F(x)\), use an exact recovery sequence and heights \(\max(a,f_n(y_n))\) where these are bounded and real, with arbitrary heights elsewhere; if \(F(x)=-\infty\), use height \(a\) on the set where it is already admissible.

## 2. Properness and the one-point criterion

Now take arbitrary varying pointed Hadamard spaces, and let every \(f_n\) be proper geodesically convex lsc, with no uniform bound assumed. The resulting \(F\) is proper if and only if it has **one real value**, if and only if on one \(\omega\)-large set there are constants \(A,C\) and points \(p_n\) with
\[
 d_n(p_n,o_n)\le C,\quad |f_n(p_n)|\le C,\qquad
 f_n(y)\ge -A(1+d_n(o_n,y))\quad (y\in X_n).                              \tag{2}
\]
The only nontrivial implication starts with \(F(p)\) real. Use an exact recovery representative \(p_n\) from §1, and apply (1) with that representative to find a fixed \(2r>0\) and an \(\omega\)-large set on which \(f_n\ge m\) in the \(2r\)-ball about \(p_n\), while \(f_n(p_n)\le M\) there. For \(d=d_n(p_n,y)\ge r\) and finite \(f_n(y)\), convexity at distance \(r\) on the segment from \(p_n\) to \(y\) gives \(f_n(y)\ge m-(M-m)d/r\). For \(d<r\) use the local lower bound. This proves (2). The bound excludes \(-\infty\) at every bounded class. By §1 and coordinate geodesics joining exact recovery sequences at two finite points, \(F\) is then proper geodesically convex lsc on the Hadamard ultraproduct.

Let \(J_{n,\lambda}x\) minimize \(f_n(y)+d_n(x,y)^2/(2\lambda)\), and let \(f_{n,\lambda}(x)\) be that minimum. For unshifted \(f_n\), properness of \(F\) is equivalent to the following single test for some \(\lambda_0>0\):
\[
 \bigl(d_n(o_n,J_{n,\lambda_0}o_n)\bigr)_n\ \text{and}\
 \bigl(f_{n,\lambda_0}(o_n)\bigr)_n
 \quad\text{are bounded on an \(\omega\)-large set}.                           \tag{3}
\]
Equivalently, a proper lower epilimit exists **after some coordinatewise additive normalization** if and only if just the first sequence in (3) is bounded along \(\omega\). For sufficiency, put \(q_n=J_{n,\lambda_0}o_n\). The strong convexity minimizer inequality in CAT(0), followed by the triangle inequality, gives
\[
 f_n(y)-f_n(q_n)\ge
 \frac{d_n(o_n,q_n)^2+d_n(q_n,y)^2-d_n(o_n,y)^2}{2\lambda_0}
 \ge-\frac{d_n(o_n,q_n)}{\lambda_0}\,d_n(q_n,y).
\]
Subtract \(f_n(q_n)\) if normalization is allowed; if not, the second sequence in (3) makes \(f_n(q_n)\) bounded. In either case apply (2). Necessity follows by comparing the proximal objective to that at \(p_n\) from (2): a quadratic minus a common linear function is coercive on bounded-input balls, so both proximal displacement and envelope value are bounded. Normalization does not affect the resolvent. Any two proper normalizations differ in the limit by a finite additive constant: on an \(\omega\)-large set, compare the upper anchor value for each normalization to the other's lower bound on that bounded anchor.

## 3. Proximal and slope identities

Under these equivalent properness conditions, for all \(x=[x_n]\) and \(\lambda>0\),
\[
 J_{F,\lambda}x=[J_{n,\lambda}x_n],\qquad F_\lambda(x)=\lim_\omega f_{n,\lambda}(x_n).       \tag{4}
\]
In fact the coordinate minimizers \(p_{n,\lambda}\) and their values are bounded along \(\omega\), by the preceding quadratic comparison. The limiting minimum \(L\) is at least \(F([p_{n,\lambda}])+d_\omega(x,[p_{n,\lambda}])^2/(2\lambda)\) by the definition of \(F\), and at most \(F(y)+d_\omega(x,y)^2/(2\lambda)\) for every finite competitor \(y\), by its exact recovery sequence. Uniqueness of the limiting minimizer proves (4) and also \(f_n(p_{n,\lambda})\to_\omega F(J_{F,\lambda}x)\).

At every \(x\) of finite \(F\), the regularized values recover the convex descending slope **jointly with the energy**:
\[
 |\partial F|(x)=
   \min_{\substack{[y_n]=x\\ \lim_\omega f_n(y_n)=F(x)}}\lim_\omega|\partial f_n|(y_n).
                                                                            \tag{5}
\]
The extended slope at a finite point of a geodesically convex function \(g\) is \(\sup_{z\ne y}(g(y)-g(z))_+/d(y,z)\), equal to the local descending slope by convexity along geodesics. Only \(\omega\)-large finite-energy coordinates matter in (5). To get the lower bound, compare any energy recovery \(y_n\) with an exact energy recovery of each finite competitor \(z\ne x\), and then take the supremum. If the limiting slope is infinite, this already proves the assertion. Otherwise call it \(S<\infty\). For \(P_\lambda=J_{F,\lambda}x\), the same strong convexity inequality as above gives
\[
 |\partial f_n|(p_{n,\lambda})\le d_n(x_n,p_{n,\lambda})/\lambda,\qquad
 d_\omega(x,P_\lambda)/\lambda\le S.
\]
For the second inequality compare the minimum at \(P_\lambda\) to the objective at \(x\), using its strong convexity term, to obtain \(F(x)-F(P_\lambda)\ge d_\omega(x,P_\lambda)^2/\lambda\). Thus \(P_\lambda\to x\), and \(F(P_\lambda)\to F(x)\) by lower semicontinuity and \(F(P_\lambda)\le F(x)\). Choose fixed \(\lambda_j\downarrow0\) such that the last two errors are less than \(1/(2j)\). By (4), for each \(j\) the \(\omega\)-large set of good indices has \(p_{n,\lambda_j}\) within \(1/j\) of \(x_n\), value within \(1/j\) of \(F(x)\), and slope at most \(S+1/j\). Apply the same nested diagonal selection as in §1. This is the simultaneous exact recovery.

## 4. Gradient flow, and the sharp initial-set distinction

Write \(S^g_t\) for the convex EVI gradient flow of \(g\), defined on \(\overline{\mathrm{dom}\,g}\). On other starting points denote its extension by first applying \(\pi_g\), the metric projection onto that closed convex set. For \(x\in\overline{\mathrm{dom}\,F}\), any \(x=[x_n]\), and any bounded \(t_n\ge0\) with \(\lim_\omega t_n=t\),
\[
 S^F_t x=[S^{f_n}_{t_n}\pi_{f_n}x_n].                                     \tag{6}
\]
Here is a uniform finite-energy approximation proof. On one Hadamard space, let \(v_j=J_{g,h}^j v_0\) with \(v_0\) of finite energy and \(u(s)=S^g_s v_0\). The discrete EVI is the strong convex minimizing inequality
\[
 \frac{d(v_j,z)^2-d(v_{j-1},z)^2+d(v_j,v_{j-1})^2}{2h}+g(v_j)\le g(z).
\]
For \(s=(j-1+\theta)h\) differentiate \(D(s)=(1-\theta)d(u(s),v_{j-1})^2+\theta d(u(s),v_j)^2\). Apply continuous EVI with the two fixed competitors, and the displayed inequality with \(z=u(s)\) to the derivative of the weights. This gives
\[
 D'(s)\le 2(1-\theta)(g(v_{j-1})-g(v_j))-d(v_j,v_{j-1})^2/h
\]
for a.e. \(s\). Integrate each interval and sum to get
\[
 d(S^g_{mh}v_0,J_{g,h}^m v_0)^2\le h\left(g(v_0)-g(v_m)\right).            \tag{7}
\]
The continuous EVI used here is the standard convex gradient-flow theory on complete CAT(0) spaces; compare [Mayer, §§ 1–2](https://intlpress.com/site/pub/files/_fulltext/journals/cag/1998/0006/0002/CAG-1998-0006-0002-a001.pdf).

For a bounded finite-energy recovery \(v_{0,n}\) of a finite-energy point, (2) bounds the rightmost energy difference uniformly at times \(mh\le T\). To check this, take the discrete inequality against \(p_n\) from (2), and sum to the index maximizing \(R=\max_{j\le m}d_n(v_j,p_n)\). Dropping the nonnegative step terms gives \(R^2\le R_0^2+2T(C'+AR)\) with \(C'\) independent of \(n\). The same bound for the continuous orbit follows by integrating the EVI against \(p_n\) up to the maximum over \([0,T]\). Continuous EVI with comparator \(u(s)\), together with energy monotonicity and these bounds, gives \(d(u(s),u(s'))^2\le C_T |s'-s|\) on this family. For fixed \(t>0\), use (4) for \(m\) iterations with \(h=t/m\), and (7) to send \(m\to\infty\) uniformly along \(\omega\). The just-proved Hölder bound permits \(t_n\to_\omega t\), also for \(t=0\). Finally approximate any \(x\) of (6) by a finite-energy point and take its recovery. The projections and flows are nonexpansive, so for every such comparison point the ultralimit separation of the two flows at all these times is at most the initial distance. Sending the comparison point to \(x\) proves (6).

No universal extension of (6) to all \(\omega\)-classes is possible, even when every \(f_n\) is finite on a fixed Euclidean plane. Take \(f_n=n g\) with \(g(x,y)=\max\{0,x,5(x+y)\}\). Its lower epilimit is \(\iota_C\), \(C=\{x\le 0,\ x+y\le0\}\). From \(z=(1,-3/4)\) the flow of \(g\) moves with velocity \((-5,-5)\) until time \(1/180\), when it reaches \((35/36,-7/9)\) at the tie between the two nonzero affine functions. Then it moves with \((-1,0)\) until \((0,-7/9)\), where it stays. The indicated negative velocities belong to the subdifferential a.e. on each segment, so this is the unique gradient orbit. For every fixed \(t>0\), \(S_t^{f_n}z=S_{nt}^{g}z\to(0,-7/9)\), whereas \(S_t^{\iota_C}\pi_C z=(0,-3/4)\). All proximal identities (4) still hold. Thus the closure of the finite-energy domain in (6) is the best universal guarantee, not a necessity for equality at a particular outside point of a particular sequence.
