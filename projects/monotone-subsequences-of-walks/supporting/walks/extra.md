# A refinement to two logarithms

The later [clock argument](clock.md) gives an improved bound. Use the notation of [the walk proof](PROOF.md). We obtain
$$
 \mathbf E L_n\ll_X \sqrt n\,\log^2 n .
$$
We sharpen the bound for $g_h$ and then replace the interval union bound (3) by a sequence of predictable approximations to the level runs. The approximations are specified by counts of completed bins of local occupation. This avoids paying for arbitrary choices of endpoints at every scale.

## Uniform bound for the potential

With the indicated squared sinc kernel $K$, the first estimate in (1) improves to $\|g_h\|_\infty\ll h$. Indeed,
$$
 \int_0^b\frac{|\operatorname{Im}\phi(\xi)|}{\xi^3}\,d\xi
 \le \mathbf E|X_1|^2\int_0^\infty\frac{|\sin u-u|}{u^3}\,du<\infty
$$
by centering and Tonelli. The contribution from the imaginary part of $1/(1-\phi)$ to Fourier inversion is thus $O(h)$, since $|1-e^{-ih\xi}|\le h|\xi|$. For its real part write $1-e^{-ih\xi}=\int_0^h i\xi e^{-it\xi}\,dt$. Pairing the two signs of frequency, it suffices to bound uniformly in $y$
$$
 \int_{n^{-2}}^b \sin(y\xi) a(\xi)\,d\xi,
 \qquad a(\xi)=\xi\widehat K(\xi)\operatorname{Re}\frac1{1-\phi(\xi)} .
$$
Here $|a(\xi)|\ll1/\xi$ and $|a'(\xi)|\ll1/\xi^2$ since $\widehat K$ is real, even and triangular and $|\phi'(\xi)|\le|\xi|\mathbf E X_1^2$. Below $1/|y|$ use $|\sin(y\xi)|\le |y|\xi$ and above it integrate by parts. This gives the required constant bound.

## Counting predictable approximations

Work with $H,F_H,A_h$ as in §2 of the walk proof on $D_n\le n^2/100$. We can assume $F_H\ge H$, and choose a dyadic $\rho=2^J$ with
$$
 F_H\le \rho H<2F_H.
$$
Thus $1\le\rho\ll n$. We will take a union bound over all such deterministic parameter choices, including the block origin $k_0$.

Fix $h<H$ and offset $0\le r<h$. Enumerate the $B=H/h$ children from left to right with labels $i=1,\ldots,B$. Write $a_i$ for the left endpoint of the parent plus $r$, and $s_i=\pm1$ for the sign of the child. Thus $(a_i)$ is nondecreasing of span less than $H$. Our task is to bound
$$
 Q=\sum_{i=1}^B s_i\sum_{t\in I_i}f_h(S_t-a_i)
$$
for the ordered disjoint runs $I_i$ of a maximizing choice of targets. Define a nonnegative adapted clock
$$
 w_i(t)=K(S_t-a_i)+K(S_t-a_i-h)+h^{-1}V_h(S_t-a_i).
$$
It dominates $|f_h(S_t-a_i)|$ and is bounded by an absolute law-dependent constant by (2). For any ordered disjoint intervals $U_i$, including empty ones,
$$
 \sum_i\sum_{t\in U_i}w_i(t)\ll F_H. \tag{4}
$$
Indeed, the two kernel terms use monotone targets extendible across all omitted times, each with span less than $H$. The variance term follows by the same shifted-target argument using (2) as in §2 of the walk proof.

For each $0\le j\le J$ use bins of threshold $b_j=h\rho 2^{-j}$. Starting at time zero, process labels in order. At label $i$, consume a prescribed nonnegative integer number of bins to skip, then a prescribed number to keep. Each bin starts at the current time and ends just after the first time at which its sum of $w_i$ reaches $b_j$. Stop at time $n$ if necessary. Thus any deterministic list of $2B$ counts specifies a selection predictable for the differences $Z_{t+1}$ of §1, since at time $t$ one knows the label and whether the current bin is kept before seeing $X_{t+1}$. Each kept run is a single interval.

For each realized path there is a list selecting subintervals $I_i^j\subseteq I_i$ with
$$
 \sum_{t\in I_i\setminus I_i^j}w_i(t)\ll b_j,
 \qquad \text{sum of all counts}\ll B2^j. \tag{5}
$$
To construct the list, from the end of the last selected run form successive bins for label $i$. Keep every complete bin lying inside $I_i$, skipping the preceding bins. If no such bin exists, record both counts as zero and leave the current time unchanged. The scan starts no later than $I_i$ when it is nonempty. The uncovered portion then lies in at most two partial or boundary bins, each costing at most $b_j+O(1)$. The bins actually recorded, including all skipped bins, are complete and occupy ordered intervals across labels. The count bound follows by (4) and $F_H\le\rho H$. Empty runs are ignored.

By stars and bars the number of deterministic lists obeying the count bound is at most $\exp(CB(j+1))$. Though the list in (5) depends on the path, the following inequality holds simultaneously for all these lists.

## Comparing successive approximations

Put $Q_j$ equal to $Q$ with $I_i$ replaced by $I_i^j$, and $Q_{-1}=0$. For fixed lists at steps $j$ and $j-1$ replace $s_i f_h(S_t-a_i)$ in $Q_j-Q_{j-1}$ by $s_i Z_{t+1}(a_i)$, writing $Z_{t+1}(a)$ for the martingale difference at shift $a$. The resulting martingale sum $M$ differs from $Q_j-Q_{j-1}$ by $O(Bh)=O(H)$ by telescoping over at most $2B$ runs, using (1) with the improved potential bound. Each difference in $M$ is bounded by $C h$ even for arbitrary fixed lists. Write $V$ for its sum of conditional variances.

Take $\lambda=c 2^{j/2}/(h\sqrt\rho)$, with $c>0$ small enough that the scaled increments have absolute value at most one. For each fixed pair of lists the exponential argument of §1 gives
$$
 |M|\le \lambda V+ C\lambda^{-1}\big(B(j+1)+\log n\big) . \tag{6}
$$
With $C$ sufficiently large this holds simultaneously except with probability $O(n^{-6})$. Indeed the number of list pairs at these parameters is at most $\exp(C'B(j+1))$, and the remaining choices of $H,h,r,k_0,\rho,j$ are polynomial in $n$.

For the lists from (5), the conditional variances on the realized path satisfy
$$
 V\ll h B b_j=Hh\rho 2^{-j}.
$$
For $j\ge1$ this follows because the two selections are subsets of the same original runs, so contributions cancel on their intersections and the symmetric differences are bounded by (5) at both thresholds. For $j=0$ use (4) and $F_H\le\rho H$. Substitution in (6) gives
$$
 |Q_j-Q_{j-1}|\ll H+
 \sqrt\rho\,2^{-j/2}\big(H(j+1)+h\log n\big).
$$
Since $|Q-Q_J|\ll B b_J=H$, summing yields
$$
 |Q|\ll H(1+\log\rho)+\sqrt\rho\,(H+h\log n).
$$
Average over $r$ with factor $1/(2h)$ as in §2 and sum over the dyadic $h<H$. Since $\sum h\le H$, $H\ge\sqrt n$ and $\rho\ll n$, we find
$$
 F_H\ll n/H + H\log^2 n+ H\sqrt\rho\log n
 \ll H\log^2 n+\sqrt{HF_H}\log n.
$$
Absorbing the last term gives $F_H\ll H\log^2 n$. Taking expectations using the same maximal inequality and exceptional-event estimates as in the walk proof proves the assertion.
