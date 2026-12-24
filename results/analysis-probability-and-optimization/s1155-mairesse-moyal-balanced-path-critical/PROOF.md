# A complete critical-priority diagram for stochastic matching on a path

Proposed proof, not externally refereed. In the one-at-a-time stochastic matching model of [Mairesse–Moyal (2014 preprint, 2016 final), Proposition 2](https://arxiv.org/pdf/1404.6677#page=12), equality in a necessary independent-set inequality excludes positive recurrence but does not decide null recurrence versus transience. [Bušić (2024), HDR §3.7, printed p. 48](https://www.di.ens.fr/~busic/HDR/Memoire_HDR.pdf#page=53) explicitly raises the study of the null-recurrent case. Here the same fixed four-vertex path, with the same exactly balanced arrival input, supports null recurrence or transience depending only on the priorities. For the whole two-parameter family of fixed randomized priorities below, the chain is transient precisely when **both** cross preferences are positive; it is null recurrent on the two closed coordinate axes. This is a critical one-at-a-time example and not a claim about paired customer/server arrival models or about the FCFM order-of-arrival rule.

## 1. Exact signed Markov chain

Use the path \(\ell_1-b_1-b_2-\ell_2\). Arrivals are iid, with probability \(a>0\) for each of \(\ell_1,b_1\) and \(b>0\) for each of \(\ell_2,b_2\), where \(a+b=1/2\). An arriving item must match an available neighbor, if any. If an incoming \(b_i\) sees both its own leaf \(\ell_i\) and the other base \(b_{3-i}\), choose the base with probability \(\theta_i\in[0,1]\), using independent coins; otherwise there is at most one available class. Let \((X,Y)\) count leaf minus base within each pair. Each pair can only store one sign, and the two bases cannot coexist, so the state space is \(\{(x,y)\in\mathbb Z^2:\max(x,y)\ge0\}\). It is irreducible: a negative coordinate can be cleared by its own leaf arrivals, then remaining positive ones by base arrivals; conversely from zero build a negative coordinate first and then any required positive count of the opposite leaf, or build both nonnegative coordinates by leaf arrivals. Both leaf cuts are exactly critical, and all other independent sets satisfy the weak capacity inequalities, since the leaf–base perfect matching preserves the assigned masses.

Let \(H=(H_1,H_2)\) be the walk adding \(+e_i\) on an arriving leaf and \(-e_i\) on an arriving base. Then
\[
              (X_n,Y_n)=H_n+C_n(1,1)
\]
from zero, where \(C_n\) counts base–base matches. Thus \(X-Y=H_1-H_2\) is a simple symmetric random walk, under every choice of the priorities. It has no invariant probability, so neither does the signed chain. This reduces recurrence to null recurrence.

## 2. Both cross probabilities zero

Here a base always gives its own leaf preference. A common increment in \(C\) is used exactly when, without it, the tentative new state would have both coordinates negative; a single common increment suffices. Therefore
\[
 C_n=\max_{0\le j\le n}[-\max(H_1(j),H_2(j))].
\tag{1}
\]
For example, the only way a tentative step makes both coordinates negative is for an incoming base at coordinate zero when the opposite coordinate is already negative; a cross match is then forced. This proves (1) inductively and handles all zero-coordinate conventions.

At time \(n\) a sufficient condition for emptiness is that the reversed walk \(R_j=H_{n-j}-H_n\), \(0\le j\le n\), has first coordinate nonnegative throughout and equal coordinates at \(n\). In fact equality implies \(H_1(n)=H_2(n)=-R_1(n)\), and the first-coordinate condition ensures \(\max_i H_i(j)\ge -R_1(n)\) for every \(j\); the regulator in (1) is therefore \(R_1(n)\). The reversed walk has exactly the law of \(H\) by independence and sign symmetry.

For even \(n\) this sufficient event has probability at least \(c/n\). Condition on the number \(m\) of first-coordinate moves, binomial \((n,2a)\); with probability bounded away from zero both \(m,n-m\) are between fixed positive multiples of \(n\). The two coordinate step sequences are then independent simple symmetric walks. For each integer \(j\) of the common parity of \(m,n-m\) between \(\sqrt n\) and \(2\sqrt n\), the first walk stays nonnegative and ends at \(j\) with probability at least \(c_1/n\). This follows from reflection, since that probability is
\[
  \mathbb P(S_m=j)-\mathbb P(S_m=j+2)
    =\frac{2(j+1)}{m+j+2}\mathbb P(S_m=j),
\]
and the point probability is bounded below by \(c_2/\sqrt n\) by Stirling's formula uniformly in this range. The independent second walk ends at the same \(j\) with probability at least \(c_3/\sqrt n\). Summing over \(c_4\sqrt n\) endpoints proves the bound. The sum of return probabilities diverges; irreducibility and the imbalance projection prove null recurrence.

## 3. Negative-axis excursions with a positive cross probability

Suppose \(\theta_1>0\). When \(Y=0,\ X=x\ge1\), an incoming \(b_2\) starts an excursion to \(Y=-1\), leaving \(X\) unchanged. While \(Y<0\), the actual \(X\) is nonnegative. Away from \(X=0\), write the per-slot changes as follows: \(\ell_2\) raises \(Y\); \(b_2\) lowers it; \(\ell_1\) raises \(X\); and \(b_1\) raises \(Y\) with probability \(\theta_1\) and lowers \(X\) otherwise. At \(X=0\) this last cross is forced. Couple to the unrestricted excursion in which the same random choice at \(b_1\) is used even at \(X=0\). In that free walk both coordinate drifts are \(a\theta_1>0\), the \(Y\)-coordinate begins at \(-1\), and its first zero time \(\tau\) has an exponential tail by Chernoff (not having reached zero implies \(Y_t\le-1\)). The actual excursion ends no later under the stepwise coupling. Its horizontal displacement \(\xi_x\) has uniformly bounded exponential moments of sufficiently small order since \(|\xi_x|\le\tau\). The free displacement has mean exactly one: optional summation of the two common drifts at \(\tau\) gives \(a\theta_1\mathbb E\tau=1\) and the same value for the mean horizontal displacement. They differ only if the free excursion can hit \(X=0\), which requires at least \(x\) steps. Consequently
\[
                 \mathbb E \xi_x=1+O(e^{-c x}).
\tag{2}
\]
All constants may depend on the fixed input and priorities. Interchanging the sides gives the identical statement on the other axis when \(\theta_2>0\). Observing the chain only at steps in the relevant region (quadrant or half-plane below) skips precisely these excursions; the exits finish almost surely, and recurrence to the origin is unchanged.

## 4. Both cross probabilities positive: transience

Embed at successive visits to the nonnegative quadrant. In its interior this chain just takes the independent-arrival signed walk steps, with probabilities \(a\) per horizontal sign and \(b\) per vertical sign. On \(y=0,x\ge1\) the same horizontal steps occur, an \(\ell_2\) moves normally inward by one, and a \(b_2\) replaces the negative normal step with the tangential jump \(\xi_x\) of (2). The other axis is symmetric with \(a,b\) interchanged.

Use isotropic coordinates \(u=x/\sqrt a,\ v=y/\sqrt b\), polar coordinates \(r,\varphi\), and for large \(r\) the positive function
\[
       f=r^{-p}\cos(2p(\varphi-\pi/4))
\]
with \(p>0\) small. Extend it by positive values on the remaining finite set. In the interior the expected discrete increment equals \(\Delta f+O(r^{-p-4})\): the four opposite steps cancel odd derivatives and the step probabilities exactly normalize the two second derivatives. Its Laplacian is \(-3p^2r^{-p-2}\cos(2p(\varphi-\pi/4))<0\), so the increment is negative for large \(r\). On \(y=0,x\to\infty\) the first-order term is \(b(\partial_y f+\partial_x f)\), in raw coordinates, by (2). It is strictly negative for \(p\) small, since the inward coefficient is \(2p\sin(p\pi/2)/\sqrt b\) and the tangential coefficient is \(-p\cos(p\pi/2)/\sqrt a\), with common factor \(r^{-p-1}\). On the other axis the analogous strict inequality holds simultaneously by choosing \(2\tan(p\pi/2)<\min(\sqrt{a/b},\sqrt{b/a})\). The boundary remainder is \(O(r^{-p-2})\): Taylor-expand on jumps of size at most half the starting radius, use the uniform second moment, and bound the complementary contribution using the exponential excursion tail and boundedness of \(f\). Thus \(f\) is superharmonic outside a finite set. It tends to zero at infinity; optional stopping bounds the probability to hit that set by the starting value divided by its smallest value on the set. A sufficiently far start has probability less than one to hit it. Irreducibility gives transience of the original chain.

## 5. Exactly one positive cross probability: null recurrence

By symmetry take \(\theta_1>0,\ \theta_2=0\), and embed only at visits to \(y\ge0\), leaving \(x\) unrestricted. In the open half-plane the chain is the same symmetric signed walk, including at negative \(x\): \(b_2\) always chooses its own positive leaf when available. On the positive horizontal axis there are horizontal steps \(\pm1\) with probabilities \(a,a\), a step inward with probability \(b\), and the horizontal excursion displacement of (2) with probability \(b\). On the negative horizontal axis the last move is instead a compulsory base–base match (because there is no own leaf to match), giving a deterministic horizontal \(+1\); all other moves are the same. Thus to first order the effective reflection has the **same** tangent direction on both sides, in contrast to the quadrant case.

In the isotropic coordinates of §4, now \(0\le\varphi\le\pi\), use
\[
     g=\log r-\sqrt{b/a}\,\varphi-C v/r^2+c_0
\tag{3}
\]
for large \(r\), with \(C>0\) to be fixed. Extend \(g\) to be at least 1 everywhere by its definition on a finite set and choice of \(c_0\), and let \(f=\log g\). The continuous \(g\) in (3) is harmonic off the origin. Its first two terms satisfy \((\partial_x+\partial_y)(\log r-\sqrt{b/a}\,\varphi)=0\) on **both** horizontal rays. Therefore the expected boundary increment of those terms, including the excursion jump on the positive ray, is \(O(r^{-2})\), by the same Taylor and tail estimates as in §4 and the exponentially small mean error. The correction \(-C v/r^2\) is zero on the axis and all horizontal moves, and contributes exactly \(-C\sqrt b/(r^2+1/b)\) through the inward step. Large excursions reaching the finite extension region contribute only an exponential error. Choose \(C\) sufficiently large, and then \(r\) large, so that \(g\) is superharmonic at the boundary. Jensen implies the same for \(f=\log g\).

In the interior \(\Delta f=-|\nabla g|^2/g^2\le -c/(r^2\log^2r)\) for large \(r\): the gradient of \(\log r\) has size \(1/r\), it is orthogonal to the gradient of the angle, and the last nonconstant correction has gradient \(O(r^{-2})\). The fourth-order error in the centered discrete expansion is \(O(r^{-4})\), by differentiation of (3), so \(f\) is also superharmonic in the interior outside a finite ball. It is nonnegative and tends to infinity. This gives recurrence: stop on a fixed sufficiently large finite ball or on exiting a large \(f\)-sublevel set, apply the nonnegative supermartingale bound to the latter before the former, and send the sublevel threshold to infinity. In any fixed finite sublevel set the irreducible chain cannot avoid both the ball and an exit forever. The skipped excursions finish almost surely by §3. Finally the imbalance projection of §1 excludes positive recurrence, proving null recurrence.

This result classifies the given fixed-priority family even at its asymmetric endpoints. It leaves open the boundary behavior for arbitrary larger graphs and for policies that inspect the full arrival order instead of using fixed cross probabilities.
