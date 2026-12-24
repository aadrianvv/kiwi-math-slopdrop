# The Kneser–Poulsen union inequality for uniform contractions in all sufficiently large dimensions

**Theorem.** There is an absolute integer $d_0$ such that, for every $d\ge d_0$, every finite $N\ge1$, and every $a,r>0$, configurations $P=(p_i)_{i=1}^N,Q=(q_i)_{i=1}^N$ in $\mathbb R^d$ satisfying
$$
 |q_i-q_j|\le a\le |p_i-p_j|\qquad(i\ne j)
$$
satisfy
$$
 \left|\bigcup_i B(q_i,r)\right|\ \le\ \left|\bigcup_i B(p_i,r)\right|.
$$
Moreover the inequality is strict if $N\ge d+2$ and $a/2<r\le a/\sqrt2$.

Here $|\cdot|$ denotes Euclidean length or Lebesgue volume. The common separating value, i.e. *uniform* contraction, is essential to this argument. The theorem does not settle general contractions or specify the least admissible dimension.

## 1. Inputs and reduction

[Bezdek–Naszódi, Theorem 1.2](https://arxiv.org/pdf/1701.05074#page=3) gave a dimension-dependent sufficient lower bound on $N$ for uniform contractions; [Bezdek, Theorem 2](https://arxiv.org/pdf/1903.03106#page=2) obtained $N\ge 2^d$ even in normed spaces. [Bezdek, Theorem 6 and Remark 7](https://arxiv.org/pdf/2602.15352#page=4) give reduced exponential thresholds in a radius-dependent range, still with a large-cardinality hypothesis. [Arman–Bondarenko–Prymak–Radchenko (ABPR), Theorems 1.1, 1.2, Corollary 3.4](https://arxiv.org/pdf/2611.41086) prove both comparisons for $N\le d+5$, the intersection-volume comparison for all uniform contractions, and the union comparison for uniform contractions when $r^2\ge a^2(N-1)/(2N)$. We use this preprint as an input only to dispense with small $N$ and large $r$; the strict middle-range result below is independent of it. One further input is the classical Kabatiansky–Levenshtein spherical code bound.

Scale to $a=1$. The source interiors are mutually disjoint if $r\le1/2$. By the above it suffices to prove the strict assertion for
$$
 N\ge d+2,\quad 1/2<r\le1/\sqrt2,\quad u_d:=1/(4r^2)\in[1/2,1).
$$
Suppose this fails along some sequence $d\to\infty$ in that range. Pass to a subsequence so that
$$
 u_d\longrightarrow u\in[1/2,1],\qquad X_d:=N^{2/d}\longrightarrow X\in[1,\infty].
$$
Radii, label counts, and both configurations can vary arbitrarily with $d$.

For a labelled family $Z$ of centers define its relative overlap loss
$$
 L(Z)=\#Z-\frac{|\bigcup_{z\in Z} B(z,r)|}{\kappa_d r^d},
 \qquad \kappa_d=|B(0,1)|.
$$
Thus the assumed failure is $L(P)\ge L(Q)$. This loss is superadditive over disjoint **label** sets. Write $\ell(t)$ for the intersection volume of two such balls at distance $t$, divided by $\kappa_d r^d$. For any family $Z$ let $S_2,S_3$ be the sums of normalized intersection volumes of unordered pairs, triples of labels respectively. Bonferroni gives
$$
 S_2-S_3\le L(Z)\le S_2.
 \tag{1}
$$

## 2. Source estimates

Put $A_t=1-u_dt^2$. The midpoint ball gives $\ell(t)\le (A_t)_+^{d/2}$. Slicing the lens into two caps and substituting $y=1-x^2$ in unit-radius coordinates gives, for $0\le t\le 2r$,
$$
 \ell(t)=\frac{\kappa_{d-1}}{\kappa_d}\int_0^{A_t}
            \frac{y^{(d-1)/2}}{\sqrt{1-y}}\,dy
 \ \ge\ \frac{A_t^{(d+1)/2}}{d+1}.
 \tag{2}
$$
Indeed $\kappa_{d-1}/\kappa_d\ge1/2$. In particular $\ell$ is nonincreasing. Scaling this integral to $[0,1]$ leaves an increasing factor after removing $A_t^{(d+1)/2}$. Consequently, for $0\le t\le1$,
$$
 \frac{\ell(t)}{\ell(1)}
 \ \ge\ \left(\frac{A_t}{1-u_d}\right)^{(d+1)/2}
 \ \ge\ 1+(1-t^2),
 \tag{3}
$$
using $u_d\ge1/2$. Thus
$$
 L(P)\le {N\choose2}\ell(1),\qquad
 \limsup (L(P)/N)^{1/d}\le\sqrt{X(1-u)}\quad (X<\infty).
 \tag{4}
$$
We also have, without any restriction on $N$,
$$
 \limsup (L(P)/N)^{1/d}\le 1.34/\sqrt2<1.
 \tag{5}
$$
Here are details. For each fixed $T\ge1$, the maximal size $M_d(T)$ of a 1-separated set in a ball of radius $T$ satisfies
$$
 \limsup M_d(T)^{1/d}\le 1.34\,T .
 \tag{6}
$$
For unit vectors in $\mathbb R^d$ with pairwise inner products at most $1/2$, the classical Kabatiansky–Levenshtein bound, e.g. [Cohn–Zhao, (2.6)](https://arxiv.org/pdf/1212.5966#page=5) at $\theta=\pi/3$, bounds the limsup of the $d$th root of their maximum count by
$$
 \exp\big((1+x)\log(1+x)-x\log x\big)<1.34,\qquad
 x=1/\sqrt3-1/2 .
$$
For instance $0<x<.08$ and the exponent is at most $1.08\cdot .08+.08\log(12.5)<.29<\log(1.34)$.

Lift the separated set to the sphere of radius $T$ in $\mathbb R^{d+1}$ by adjoining a nonnegative coordinate; separation cannot decrease. On division by $T$ the pairwise inner products are at most $c=1-1/(2T^2)$. Choose $b>\sqrt{1-T^{-2}}$, $b<1$, and then $\eta>0$ small enough that $b+\eta<1$ and
$$
 \frac{\max(0,c-b^2)}{1-(b+\eta)^2}<\tfrac12.
$$
This is possible since the strict bound holds at $\eta=0$. A random axis sees a fraction of these points in the band of axial heights $[b,b+\eta]$ whose expectation has $d$th-root liminf at least $\sqrt{1-(b+\eta)^2}$ (height density proportional to $(1-y^2)^{(d-2)/2}$ with normalizer at least $1/2$). For an axis achieving at least this expected count, orthogonally project the band to the perpendicular space and normalize the projected vectors. Their pairwise inner products are at most the displayed quotient. Apply the spherical bound and let $\eta\downarrow0$, then $b\downarrow\sqrt{1-T^{-2}}$, proving (6).

Only source pairs at distances in $[1,\sqrt2]$ need be counted. On each interval $[t,T]$ of a fixed finite mesh there are per point at most $M_d(T)$ partners, each contributing at most $(1-t^2/2)^{d/2}$. Take $d$th roots, then the limsup, then refine the mesh. The maximum of $t\sqrt{1-t^2/2}$ on this range is $1/\sqrt2$, proving (5).

## 3. Low rates: remove expensive pairs, then suppress triples

Set $X_*=\frac34+\frac1{4(1-u)}$ with $X_*=\infty$ at $u=1$. Suppose $X<X_*$. Choose a constant $\tau>X$ so close to $X$ that
$$
 \tau(1-u)<1,\qquad
 X\left(\frac43-\frac1{3\tau(1-u)}\right)_+<1,
 \tag{7}
$$
where the positive part is zero at $u=1$. Indeed the first inequality at $\tau=X$ follows from $X(1-u)<(4-3u)/4$ for $u<1$, and the second from $X<X_*$. For all sufficiently large $d$ define $0<\rho<1$ by
$$
 1-u_d\rho^2=\tau(1-u_d).
$$
By (3),
$$
 \ell(\rho)\ge\tau^{(d+1)/2}\ell(1)>4N\ell(1)
 \tag{8}
$$
eventually, since $X_d\to X<\tau$.

Greedily remove disjoint pairs of target labels at distance at most $\rho$ until none remain. Let $m$ be the number of such pairs and let $Z$ be the remaining $n=N-2m$ labels. Then
$$
 L(Q)\ge m\ell(\rho)+L(Z).
 \tag{9}
$$
The pair sum of $Z$ is an exponentially accurate lower estimate up to relative error. To see it, assign each triple in $Z$ to a shortest pair in it, of length $t$. The mean squared distance of these three centers from their centroid is at least $t^2/3$, by the variance identity. Thus the common intersection is contained in the ball about the centroid of squared radius $r^2-t^2/3$ (empty if negative), and its normalized volume is at most $(1-4u_dt^2/3)_+^{d/2}$. Positive volume implies $A_t>1/4$. Dividing by $\ell(t)$ using (2) and $A_t\le\tau(1-u_d)$, the ratio is at most
$$
 2(d+1)\left(\frac43-\frac1{3\tau(1-u_d)}\right)_+^{d/2}.
$$
Each pair receives at most $N$ triples. By (7) and (1) we conclude
$$
 L(Z)\ge(1-\varepsilon_d)S_2(Z),\qquad
 \varepsilon_d=2(d+1)
 \left[X_d\left(\frac43-\frac1{3\tau(1-u_d)}\right)_+\right]^{d/2}
 =o(d^{-2}).
 \tag{10}
$$

For $n\ge d+2$, in every $d+2$ labels of $Z$ we have
$$
 \sum_{i<j}(1-|q_i-q_j|^2)\ge\tfrac12.
$$
Indeed choose a real unit vector $w$ of affine dependence, so $\sum w_i=0,\ \sum w_i q_i=0$. Let $D$ have the displayed nonnegative deficits off diagonal and zero on diagonal. The squared-distance matrix gives
$$
 0=w^T(\mathbf1\mathbf1^T-I-D)w=-1-w^TDw .
$$
Since $|w_i|\le1$, the assertion follows. Averaging over all such subsets, then using (3), gives
$$
 S_2(Z)\ge {n\choose 2}\ell(1)\left(1+\frac1{(d+1)(d+2)}\right).
$$
This beats the error in (10). Since $\binom N2-\binom n2\le 2mN$, equations (8)–(10) give $L(Q)>\binom N2\ell(1)\ge L(P)$, a contradiction.

If $n\le d+1$ then $m\ge1$. For $m\ge N/4$ the same conclusion follows from (8)–(9) alone. For $m<N/4$ we have $N<2(d+1)$, so even one removed pair suffices by the exponential factor $\tau^{(d+1)/2}$ in (8). This completes the low-rate case, including $u=1$ when $X$ is finite.

## 4. Higher rates: force overlap in a common test ball

Now $X\ge X_*$. The targets are contained in a ball of radius $1/\sqrt2$: the center of the smallest enclosing ball lies in the convex hull of its contact points (otherwise move slightly towards them), and with convex weights $\lambda_i$ giving that center the squared radius equals $\frac12\sum_{ij}\lambda_i\lambda_j|q_i-q_j|^2\le1/2$.

Translate that center to zero and divide distances by $r$. Target balls now have radius 1 and centers of norm at most $R_d=\sqrt{2u_d}$. Choose any fixed $0\le b<1$, set
$$
 h=\sqrt{1-b^2},\qquad z_d=\sqrt{1+R_d^2-2R_db},\qquad z=\lim z_d.
$$
Sum the covered volumes with multiplicity inside $B(0,z_d)$ and subtract its total volume. For any unit vector $e$ this yields
$$
 \frac{L(Q)}N\ \ge\
 \frac{|B(R_de,1)\cap B(0,z_d)|}{\kappa_d}
 -\left(\frac{z_d}{\sqrt{X_d}}\right)^d ,
 \tag{11}
$$
since the intersection of two fixed-radius balls decreases with center separation (slice into lines parallel to the axis). At axial coordinate $R_d-b$ both cross-sections have radius $h$. On the interval of length $1/d$ immediately to the right, both squared radii are at least $h^2-6/d$, since $R_d\le\sqrt2$. Thus the first term in (11) has $d$th-root liminf at least $h$, by $\kappa_{d-1}/\kappa_d\ge1/2$. Consequently it suffices to find $b$ with
$$
 h>\frac z{\sqrt X},\qquad h>\limsup (L(P)/N)^{1/d}.
 \tag{12}
$$
Indeed then the first term dominates the sum of the subtracted term and $L(P)/N$ exponentially.

If $X>1+2u$ (including $X=\infty$), take $b=0$ and use (5). For $X=1+2u$, a small positive $b$ gives $z^2<X h^2$ since the left drops linearly and the right quadratically; again (5) suffices.

It remains that $X_*\le X<1+2u$. In particular $1/2\le u<7/8$ by the definition of $X_*$. Since $(1+2u)(1-u)\le1$, the number
$$
 b_*=\sqrt{1-X(1-u)}
$$
belongs to $(0,1)$. At $b=b_*$ we have $h^2=X(1-u)$. We claim that $Xh^2-z^2$ is strictly positive there, i.e.
$$
 g(X):=X^2(1-u)-1-2u+2\sqrt{2u(1-X(1-u))}>0.
$$
Indeed
$$
 g'(X)=(1-u)\left(2X-\frac{\sqrt{2u}}{\sqrt{1-X(1-u)}}\right)
$$
is positive at $X_*$, as $1-X_*(1-u)=3u/4$. Its derivative $g''$ decreases. Hence $g'$ can only change sign from positive to negative in this interval, so it suffices to check the endpoints (using continuity at the right endpoint):
$$
 \begin{aligned}
 16(1-u)g(X_*)&=u\big[16\sqrt6-40+(41-16\sqrt6)u\big]>0,\\
 g(1+2u)&=u\sqrt{2u-1}\big[2\sqrt2-(1+2u)\sqrt{2u-1}\big]\ge0.
 \end{aligned}
$$
The first bracket is increasing and already positive at $1/2$; the second is positive through $7/8$. The right endpoint is excluded, proving the claim. Decrease $b$ slightly from $b_*$, keeping $z^2<Xh^2$ and now obtaining $h^2>X(1-u)$. By (4), this proves (12).

All possible limiting regimes contradict the assumed failure. The resulting dimension threshold is absolute and works simultaneously for every radius and number of labels. $\square$
