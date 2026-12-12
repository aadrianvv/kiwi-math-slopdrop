# A three-halves logarithmic upper bound for monotone occupation

Let $S_t$ be a real walk with iid increments of mean zero and finite positive variance. For fixed $n$ we use times $0\le t<n$. Write $L=\log n$ and $l=\log L$, taking $n$ sufficiently large. Constants can depend on the increment law. We write $\lesssim_*$ for an upper bound up to a constant times a fixed power of $l$, with this notation used only a bounded number of times in succession.

**Proposed theorem.** The expected length of a longest weakly increasing subsequence satisfies
$$
 \mathbb E L_n\lesssim_* \sqrt n\,L^{3/2}.
$$
More generally the same bound holds for the expected maximum number of matches to a nondecreasing path of unit spatial bins, even if the positions need only lie within a fixed bounded distance of the bins. For the simple symmetric walk the [forest construction](forest.md) gives a matching power of the logarithm.

Here is the mechanism. At any one spatial scale we can encode a run of target bins by how much local occupation it consumes. A direct count costs about one choice per bin and gives the earlier [two-logarithm bound](extra.md). Instead predict whole groups of bins by spending equal amounts on them. If this gives large errors at many scales, the occupation densities of siblings are unequal. A concave potential pays for this imbalance.

## 1. Clocks and martingales

Rescale by a positive constant so that $K(x)=\mathbb E|x+X|-|x|$, with $X$ a single increment, is bounded below by a positive constant on $[-2,2]$. This is possible since $K(0)>0$ before rescaling and $K$ is continuous. It is nonnegative, bounded and summable on all translates of the integers uniformly. Indeed for $x\ge0$ it equals $2\mathbb E(-X-x)_+$, and for $x\le0$ it equals $2\mathbb E(X+x)_+$. Use the finite second moment. Any fixed original bin width can be covered after rescaling by a fixed number of translates of unit bins, or one can use the clock comparison below.

A spatial block $B$ of width $b$ consists of consecutive integers. Its clock and mass on a time interval $I$ are
$$
 P_B(x)=b^{-1}\sum_{a\in B} K(x-a),\qquad
 P_B(I)=\sum_{t\in I}P_B(S_t).
$$
The context distinguishes these uses. Write $F_H$ for the supremum of $\sum_{t<n}K(S_t-z_t)$ over nondecreasing integer targets of span less than $H$. For ordered disjoint time intervals assigned to a nondecreasing list of spatial blocks from one partition of a width $H$ block,
$$
 \sum_i P_{B_i}(I_i)\le F_H .                                      \tag{1}
$$
This allows repeated blocks. Choose one uniform target per distinct block, use it for all occurrences and fill the intervening times monotonically. Then take expectations over the targets.

For a child $B$ of width $b$ with dyadic parent $B^*$ put $f_B=P_B-P_{B^*}$. We have
$$
 |f_B|\le P_{B^*},\qquad
 \sum_{t\in I} f_B(S_t)=\sum_{t\in I}Z_{B,t+1}+O(b),              \tag{2}
$$
where $Z$ is a martingale difference at the next step satisfying
$$
 |Z_{B,t+1}|\le C b,\qquad
 \mathbb E_t Z_{B,t+1}^2\le C b P_{B^*}(S_t).                    \tag{3}
$$
Indeed $f_B$ is up to sign half the average of $K(x-a)-K(x-a-b)$ over the left child. The corresponding potential is the same signed half-average of $g_a(x)=|x-a|-|x-a-b|$, bounded by $b$ in absolute value. Its one-step expected change is $f_B$. Telescope and subtract the actual change from its conditional mean to get (2). For $x\in[a,a+b]$ the second moment of the change in $g_a$ is at most $4\mathbb E X^2\ll b P_{B^*}(x)$ by a nearest integer. For $x<a$ the square of the change is at most $4b(X+x-a)_+$, with expectation $2b K(x-a)$. For $x>a+b$ use $2b K(x-a-b)$ instead. Average by Jensen to obtain (3).

A predictable choice of a label and a weight at time $t$ may use the positions through $S_t$. For any finite family of $N_0$ such policies, a martingale sum $M$ with differences bounded by $b_0$ and sum of conditional variances $V$ satisfies simultaneously
$$
 |M|\le C\big(\sqrt{(V+1)U}+b_0 U\big),\qquad U=\log(2N_0)+C'\log n,       \tag{4}
$$
outside probability $O(n^{-12})$, when the bounds are polynomial in $n$. We can choose $C'$ for any fixed larger power of $n$ in the failure probability. Indeed apply the exponential martingale inequality on dyadic upper bounds for $V+1$, using $\mathbb E_t e^{\lambda Z}\le \exp(\lambda^2\mathbb E_t Z^2)$ for $|\lambda|b_0\le1$, and take a union bound. We will also use differences of two policies.

## 2. Preliminary localization and a coding rule

On the event $\max_{t\le n}|S_t|\le n^2/100$ choose $H$ the least power of two at least $2\max_{t\le n}|S_t|+\sqrt n+4$. We have $H\le n^2/4$ for large $n$. We can use a maximizing path inside $[-n^2,n^2]$. Any path with a target outside this range stays at distance $\gg n^2$ from all positions by the span condition, and $K(x)\ll1/|x|$ gives negligible score, whereas a single match gives a fixed positive score. The chosen $H$ allows the floors of the values in any increasing subsequence as targets. For matches within a fixed distance retain only the matched times, floor the rescaled targets there, and extend monotonically between them. Their span fits after a fixed enlargement of the range defining $H$. A bounded number of common integer shifts cover the fixed error.

For the proof use a block of width $H$ starting at the first maximizing target. Each dyadic descendant $B$ receives the times $I_B$ with targets in $B$. The intervals are consecutive, allowing empty intervals. Put
$$
 D_B=P_B(I_B)/|B|,\qquad \rho=F_H/H.
$$
Thus the width-weighted mean density at any scale is at most $\rho$ and at singleton scale equals $\rho$. At the root $D_{\rm root}\ll n/H^2\le1$ up to constants.

Initially $\rho\ll L^3$ outside probability $O(n^{-10})$. To see this, apply (2)–(4) to all individual intervals and labels (polynomially many), then sum at a fixed width $b$. By (1) and Cauchy–Schwarz the sum of absolute changes in mass divided by $H$ is
$$
 \ll \sqrt{(1+\rho)L}+L.
$$
Telescope from the root over $O(L)$ levels to obtain the preliminary bound. All applications below are simultaneous for the polynomially many deterministic choices of $H$, origin and scale. The higher probability version of (4) absorbs these choices. We may assume $\rho\ge L^{3/2}$, as otherwise the desired estimate already holds.

We explain the coding rule used repeatedly. Suppose $b$ indexes a fine spatial width, $N=H/b$, and we have at most $N$ labels in order, each with a clock from one coarser partition (labels may repeat a clock). For ordered disjoint desired intervals we may select subintervals by a predictable policy. A list of nonnegative integer pairs specifies for each label how many bins of clock mass $b$ to skip and then how many to use. From the current time a bin ends just after the first time its mass reaches $b$. Its overshoot is bounded by an absolute law-dependent constant. For a fixed list this procedure is predictable, including if truncated at the horizon.

For the realized path choose the list as follows. Keep all complete bins contained in each desired interval, skipping preceding bins from the previous stopping point. If none are available use zero counts and leave the pointer unchanged. At most two boundary or partial bins are lost per label, of total mass $O(b)$. The number of bins recorded, including skips, is at most $F_H/b$ by (1). Indeed on each label all bins recorded are consecutive, and across labels they are disjoint and ordered. In particular with $J$ prescribed labels the logarithm of the number of lists is
$$
 O\big(J\log(2+C N L^3/J)\big)                                       \tag{5}
$$
by stars and bars. We can retain a subset of labels by additionally recording those indices. This costs $O(J\log(2N/J))$ when keeping $J$ of $N$. The pathwise choice of list causes no measurability issue since (4) is imposed on every deterministic list.

## 3. Uniform comparisons at fine scales

Take a dyadic $K_0$ with $\rho^{1/3}\le K_0<2\rho^{1/3}$, considering all possible choices simultaneously. Call a width $b$ fine when $N=H/b\ge K_0 L$. The remaining $O(l)$ levels each cost $\lesssim_*\sqrt{\rho L}+L$ in normalized absolute mass change by the preliminary estimate.

Fix a fine width and index its blocks by $i=1,\ldots,N$. Use $I_i$ and $D_i$ for their assigned intervals and densities. Write $B_i^{(j)}$ for the ancestor of width $jb$ where $j$ is a power of two, starting with $j=1$. For any ordered disjoint intervals $U_i$ we have
$$
 H^{-1}\sum_i |P_{B_i^{(j)}}(U_i)-P_{B_i^{(2j)}}(U_i)|
 \lesssim_* \sqrt{j\rho}+j \qquad(1\le j\le K_0).                    \tag{6}
$$
Use (5) with clock $P_{B_i^{(2j)}}$, $J=N$, and include a sign for each interval. Replacing the intervals by the coded selections costs $O(H)$ by (2). Each martingale telescoping error is $O(jb)$, the total variance is $O(jb F_H)$ by (1),(3), and (4) has $U\lesssim_* N$. Dividing by $H$ gives (6). In particular the comparison to any ancestor up to width $kb$ costs $\lesssim_*\sqrt{k\rho}$ for $k\le K_0$, also for any fixed bounded number of ordered interval lists.

We also need the sparse version at $j=1$. If $J\le N/L^4$ intervals are retained, then
$$
 H^{-1}\sum_{\text{retained }i}|P_{B_i}(I_i)-P_{B_i^*}(I_i)|
 \lesssim_* \sqrt{\rho/L}+1.                                         \tag{7}
$$
Indeed (5) and the label cost give $U\lesssim_* N/L^4+L$. If $N\ge L^2$ this gives (7) by (4). For $N<L^2$ there are no retained intervals.

## 4. A concave potential

Use $T=L^{10}$ and the nonnegative increasing concave function $\Psi$ on $[0,\infty)$ with $\Psi(0)=0$ and
$$
 w(x)=\Psi'(x)=1+\log\!\left(\frac{1+T}{1+\min(x,T)}\right).
$$
Thus $1\le w\ll l$. For the edge to a child $B_i$ define its loss
$$
 e_i=\Psi(D_{B_i^*})+w(D_{B_i^*})(D_i-D_{B_i^*})-\Psi(D_i)\ge0,
 \qquad E_b=N^{-1}\sum_i e_i.
$$
For $x,y\le T$ the corresponding loss is at least $(x-y)^2/(2(1+\max(x,y)))$ by integrating $-\Psi''$. Telescoping the mean potentials and using $\Psi(x)\ge x$ gives
$$
 \rho+\sum_{b<H} E_b
 \le O(l)+\sum_{b<H} H^{-1}\sum_{i=1}^{H/b} w(D_{B_i^*})
       \left(P_{B_i}(I_i)-P_{B_i^*}(I_i)\right).                         \tag{8}
$$
The identity here uses that the two child intervals partition the parent interval. It remains to estimate the signed changes with their data-dependent weights.

At each fine width discard for now every group of $K_0$ consecutive aligned labels in which some density at a node from width $b$ through $K_0 b$ exceeds $T$. Since the width-weighted mean density is at most $\rho$ on every level, the discarded fraction is $O(K_0(1+\log K_0)\rho/T)\le L^{-4}$. Their contribution in (8) satisfies (7) up to a factor $O(l)$. Call the remaining labels regular and set
$$
 E_b^*=\sum_{1\le j<K_0,\ j\ {\rm dyadic}} E_{jb}.
$$
For any ancestor $G_i$ of width $kb$, $2\le k\le K_0$ dyadic, Cauchy–Schwarz along the levels gives
$$
 N^{-1}\sum_{\text{regular }i}|D_i-D_{G_i}|
 \lesssim_* \sqrt{\rho E_b^*}.                                         \tag{9}
$$
Indeed on each level the average absolute difference is at most the square root of twice the mean loss times the mean of $1+\max(D_{\rm child},D_{\rm parent})$, restricted to regular labels with normalization by all labels. Use (1) for the latter. The same estimate applies between $D_{B_i^*}$ and $D_{G_i}$.

## 5. Predicting the fine schedule from coarser groups

For dyadic $2\le k\le K_0$, take the groups $G$ of $k$ labels, each an ancestor of width $kb$. Regularity is constant on each group. Ignore discarded groups. On every other group use the coding rule on the **single** group interval $I_G$ with clock $P_G$, bins of mass $b$, and $J=N/k$ labels at this coarser level. Include an active flag and encode $D_G$ rounded down to a multiple $d_G$ of $1/k$. This adds $O((N/k)l)$ bits since $D_G\le T$. There are $\exp(O((N/k)l))$ possible codes by (5).

On the coded subinterval of $I_G$ assign successive fine labels by cumulative clock thresholds $b d_G,2b d_G,\ldots,(k-1)b d_G$ from the beginning of that subinterval. Assign all remaining times there to the last label. These are predictable choices, using the cumulative mass before the current time to select the label. Denote the resulting intervals by $J_i^k$ and the weight used by $w(d_G)$. A skipped group has no selected times. Define the signed sum
$$
 Q_k=\sum_{\text{regular }i}w(d_{G_i})\sum_{t\in J_i^k} f_{B_i}(S_t).
$$
The exact weighted sum on regular labels in (8) before normalization will be denoted $Q$.

The $P_G$-mass of every prefix of the predicted partition differs from its ideal cumulative threshold by $O(b)$, including the omitted initial part when comparing with the original interval. Indeed the full mass differs from $kb d_G$ by at most $b$, the coding removes $O(b)$, and crossing a threshold overshoots by at most a constant. This holds for repeated thresholds, empty selections and clipped last intervals as well. If $s_i=P_G(I_i)$ for the fine labels of this group, then
$$
 \sum_{i\text{ in }G}P_G(I_i\triangle J_i^k)
 \ll k\left(b+\sum_{i\text{ in }G}|s_i-bD_G|\right).                    \tag{10}
$$
Indeed compare the two ends of each interval in cumulative clock mass, allowing the two omitted boundary pieces. For zero clock increments this remains true using the mass as length.

Sum (10). Replacing $s_i$ by $bD_i$ costs $\lesssim_* H\sqrt{k\rho}$ by (6) before the factor $k$, and (9) controls the differences of densities. On the left replace $P_G$ by $P_{B_i^*}$ using (6) on each of at most four ordered interval lists, since each difference splits into at most two subintervals of either the true list or the predicted list. We obtain
$$
 H^{-1}\sum_{\text{regular }i}P_{B_i^*}(I_i\triangle J_i^k)
 \lesssim_* k(1+\sqrt{\rho E_b^*}+\sqrt{k\rho}).                       \tag{11}
$$

Now consider the predictable martingale part $M_k$ of $Q_k$ from (2). The realized difference between the coefficient functions of $M_k$ and the exact schedule, measured by the sum of squared coefficient differences against the respective parent clocks, is bounded by the right side of (11) times $H$, up to powers of $l$. On mismatches this follows from $w\ll l$. On matches use $P_{B_i^*}(I_i)\le2bD_{B_i^*}$ and
$$
 x|w(x)-w(y)|^2\ll l^2|x-y|\quad (0\le x,y\le T),
$$
by splitting at $|x-y|=x/2$ and using the derivative bound on the closer range. Apply (9) and the rounding error. Hence the conditional variance sum of the **difference of two predictable policies** at $k,2k$ is bounded on these codes by
$$
 V\lesssim_* b H k(1+\sqrt{\rho E_b^*}+\sqrt{2k\rho}).
$$
To justify the comparison with the exact schedule, at each time write the coefficients as a vector over labels, with at most one nonzero entry per policy. Use the squared triangle inequality through the exact coefficient vector purely as a pointwise bound. The difference of the two predictable policies has at most two nonzero entries, so (3) and Cauchy–Schwarz give the claimed variance. No martingale assertion is made for the exact schedule.

For $Q$ versus $Q_2$ use one additional predictable policy. Encode each regular $I_i$ with its own parent clock in bins of mass $b$, and record the parent density rounded down to a multiple of $1/T$ (using the integer part of $T$ in this mesh if necessary). Its score differs from $Q$ by $O(l H+F_H/\lfloor T\rfloor)$ by (1),(2). Its coefficient error against the exact schedule costs at most $O(l^2 H+F_H/\lfloor T\rfloor^2)$ by the same reasoning. This policy has log count $O(Nl)$.

Since $N/k\ge L$, (4) for all pairs at these resolutions, including the final extra policy, costs $U\lesssim_* N/k$. The telescoping error in (2) is $O(lH)$ per policy as there are at most $N$ runs. Consequently
$$
 H^{-1}|Q_k-Q_{2k}|\lesssim_* 1+(\rho E_b^*)^{1/4}+(2k\rho)^{1/4},
$$
with the same bound for $Q$ versus $Q_2$ at $k=1$. For $Q_{K_0}$ alone use (1) and (3) directly to bound $V\ll l^2 bF_H$, giving
$$
 H^{-1}|Q_{K_0}|\lesssim_* 1+\sqrt{\rho/K_0}.
$$
As $K_0\asymp\rho^{1/3}$ and there are $O(l)$ comparisons, the whole normalized regular contribution is
$$
 \lesssim_* \rho^{1/3}+(\rho E_b^*)^{1/4}.                              \tag{12}
$$

## 6. Summation

Write $E=\sum_b E_b$. Each $E_b$ appears in at most $O(l)$ sums $E_b^*$. Applying the coarse estimate, (7), (12) and Hölder to (8),
$$
 \rho+E\lesssim_* 1+\sqrt{\rho L}+L+L\rho^{1/3}
                        +L^{3/4}\rho^{1/4}E^{1/4}.
$$
For the last term the factor suppressed on summing the overlaps is only a power of $l$. Bounding both $\rho,E$ by $\rho+E$ and dividing gives $\rho\lesssim_* L^{3/2}$. This holds on the simultaneous event above. The estimates used only polynomially many choices of structural parameters outside the finite policy lists, since all labels and ancestors are fixed by the origin, $H$ and scale. The complements cost $O(n^{-10})$ in probability apart from the excluded walk range. Doob's inequality gives $\mathbb E H\ll\sqrt n$ and probability $O(n^{-3})$ for that range exclusion. The score is at most $Cn$ everywhere, proving the theorem.
