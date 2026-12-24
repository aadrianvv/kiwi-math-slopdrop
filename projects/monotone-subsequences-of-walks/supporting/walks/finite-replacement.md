# P5d: finite Gaussian replacement for light-tailed walks

## The estimate

Let $S$ be positive definite and let $\gamma=\gamma(S)$ be the Brownian exponent for coordinate order in dimension $d\ge2$. For a centered iid walk of covariance $S$ with moment generating function finite near zero, both orders satisfy
$$
 \log L_n^\pm=\gamma\log n+O(\log\log n)\quad\text{a.s.},\qquad
 \log \mathbb{E}L_n^\pm=\gamma\log n+O(\log\log n).
$$
Here and below the onset may depend on the law. This proof uses finite Gaussian replacement rather than a strong approximation in path sup distance. The key is to compare expectations only of the part of the score lost by deleting the observations affected by one replacement.

## Local replacement

Let $N=2^k$, $G=\mathcal N(0,S)$ with $S$ positive definite, $\mu$ the centered increment law of covariance $S$. Work in sup norm. Pick $c>0$, $M\ge1$ such that both laws integrate
$$
W(x)=(1+\|x\|^2+\|x\|^3)\exp(c\|x\|)
$$
to at most $M$. This follows from the local moment hypothesis by choosing a small positive scalar multiple of every signed coordinate functional; polynomial factors are absorbed by the available slack.

For a Gaussian translate $Z+s x$, the exact likelihood against $G$ at $z$ equals
$$
 \exp(a-b),\qquad a=s z^\top S^{-1}x,\qquad b=\tfrac12s^2 x^\top S^{-1}x.
$$
Let $A=1+\sum_{ij}|(S^{-1})_{ij}|$, $R=L k$, $L=1+20/c$. For $\|z\|\le R$ and $t=AR|s|$, we have $|a|\le t\|x\|$ and $0\le b\le(t\|x\|)^2$. The elementary bound
$$
 |\exp(a-b)-(1+a+a^2/2-b)|\le 32u^3\exp(u)
 \quad\text{for }|a|\le u,\quad 0\le b\le u^2
$$
is global in $x$. For $u\le1/2$, expand at $a-b$, of absolute value at most $2u$, to degree two. The exponential remainder is at most $8u^3$; changing $(a-b)^2/2$ to $a^2/2$ costs at most $2u^3$. For $u\ge1/2$, bound the exponential by $e^u$ and use $1+u+3u^2/2\le 15u^3$ for the polynomial. Thus the error after averaging in $x$ under either law is at most $32Mt^3$ for $t\le c$. The displayed polynomial has the **same integral under the two laws**. Each average of the exponential is at least $1-t^2M$, by centering and $e^v\ge1+v$. Whenever $t^2M\le1/2$, the two averaged likelihoods dominate each other up to $1+128Mt^3$ on the central region.

For any measurable $0\le f\le B$, outside $\|z\|\le R$ the integral is at most $BM^2 e^{-cR}$ by the triangle inequality and independence, provided $|s|\le1$. Translation and Fubini justify the comparison without smoothing or differentiating the test function. In particular it applies to discrete-valued chain scores and their nonnegative increments under deletion.

Now insert a single independent Gaussian smoothing into a partial sum of $r\le N$ letters, at width $w=k^{10}$. Replacing a letter by a fresh Gaussian merges it with this smoothing into width $w'=\sqrt{w^2+1}$ by Gaussian pair rotation. Apply the preceding estimate at $s=1/w$, rescaling the test and holding the remaining letters fixed. For $D=2048(AR)^3M$ and $w\ge D$, the cost telescopes by
$$
 (1+128M(AR/w)^3)(1+D/w')\le1+D/w.
$$
Indeed $w'\le 2w$, $w'-w=1/(w'+w)$, so $D/w-D/w'\ge D/(6w^3)$, whereas $1+D/w'\le2$. Both resulting expectations are at most $1+D/w$ times the other expectation plus the accumulated tail charge inside this factor, $rBM^2 e^{-cR}$. This is a relative estimate for arbitrarily long sums; summing a fixed error $N$ times would not suffice.

## Sparse noisy observations

For $I$ finite, $\varepsilon_i\in[-1,1]$ nonzero on at most $k+2$ indices, test
$$
 \big(\varepsilon_i\textstyle\sum_{j=1}^r X_j+k^{20}Z_i\big)_{i\in I}
$$
against an arbitrary measurable $0\le F\le N$, with independent $Z_i\sim G$. Adding the auxiliary $k^{10}Z$ to the hidden sum amounts, on $\|Z\|\le R$, to translating at most $k+2$ noises by vectors of norm at most $D_0=R/k^{10}$. Each shifted-noise likelihood is bounded by $1+4AR D_0$ on the ball of radius $2R$, with tail charge $NMe^{-cR}$. Iterating by finite-coordinate resampling gives multiplicative excess $2(k+2)\cdot 4AR D_0$ and additive error $(2(k+2)+1)NMe^{-cR}$, including the probability of the excluded auxiliary noise. The reverse bound follows by the opposite shifts and the already shifted test.

Both this and the smoothed-sum multiplicative excess are $O(k^{-7})$. Apply perturbation, sum comparison, reverse perturbation. Since $e^{-cR}\le N^{-20}$, the two final expectations each satisfy
$$
 E_1\le(1+k^{-5}) E_2+N^{-6}.
$$
This is `Smooth.LocalPrice`. Crucially, all observations outside the sparse support may remain in the test as independent Gaussian coordinates. No conditioning on rare observations, selection measurability, or estimates depending exponentially on the number of observations are needed.

## Haar bridge and conclusion

Use the total and the unnormalized dyadic left-minus-right differences of the steps, with independent $k^{20}G$-noise on every coefficient. Each prefix depends on at most $k+1$ coefficients with reconstruction weights of absolute value at most one. Start with the finest unaltered details and proceed up the tree. At a node with independent child sums $X,Y$ of $2^j$ steps each, the coupled pair $(X+Y,X-Y)$ is replaced by $(X+Y,D)$ with $D$ an independent Gaussian of covariance $2^{j+1}S$. Keep all details already replaced at lower levels independent. Changing a child now affects only this node's detail and its ancestors; all other inputs can be frozen. Comparing the two coupled children to Gaussian children takes two sparse replacements. Gaussian children give independent total and detail, so a third sparse replacement of their total completes the comparison. The neighboring hybrids have **identical joint marginals** off this detail because they retain the same law of the total. Their expectations of any test in $[0,N]$ satisfy
$$
 E_2 F\le(1+\Delta)(E_1 F+e),\qquad \Delta=(1+k^{-5})^3-1,\qquad e=3N^{-6},
$$
and conversely.

For any path and fixed maximizing chain, deleting times affected by one coefficient loses at most the number of selected times it affected. The sum of those losses is at most $(k+1)L$ for path score $L$. Here the score is the largest cardinality of a subsequence satisfying a fixed gap constraint $x_i+g\mathbf1<x_j$ for **every** ordered pair $i<j$ in it. Requiring all pairs, not just consecutive ones, makes deleting observations harmless even when $g<0$. With $q$ fresh coefficients still to change, choose one of mean loss at most $(k+1)\mathbb EL/q$. Write $L_i$ for the optimum on times unaffected by this coefficient. Its expectations are exactly equal on both hybrids, so applying the preceding comparison only to the nonnegative test $L-L_i$ gives
$$
 E_2 L\le (1+\Delta(k+1)/q)\,E_1 L+(1+\Delta)e.
$$
The greedy order is chosen separately in each direction and depends only on the current law. The harmonic cost over a level is $O(k^2 k^{-5})$, hence $O(k^{-2})$ across all levels. The final remaining root sum is covered by one sparse replacement. The additive $O(N^{-6})$ errors are negligible even summed over all details: each noisy expectation is eventually at most twice the other plus two. Except on an event of probability at most $N^{-1}$, every standardized noise entry has magnitude at most $k^2$, by Gaussian tails and a union bound. The path moves by at most $(k+1)k^{22}\le2k^{24}$ in each coordinate. Hence the noisy scores with gaps $84k^{24},-36k^{24}$ lie, respectively, between the original $168k^{24}$-gap and strict scores, and the original weak and $-72k^{24}$-gap scores. The exceptional set costs at most one unit in expectation.

The resulting finite prices are $g_{168k^{24}}\le16\,\mathbb E L_N^-$ and $\mathbb E L_N^+\le16\,g_{-72k^{24}}$, where $g_a$ is the Gaussian gap-score mean for all ordered pairs in the selected set. The positive-gap and relaxed-grid comparisons give
$$
 a_k\le144 k^{313}\mathbb E L_N^-,\qquad \mathbb E L_N^+\le144 k^{313}a_k .
$$
The finite Gaussian error already has coefficient 32 in natural log units. Absorb 144 by $k$, obtaining coefficient 346 for both dyadic mean log-errors. Standard disjoint-block and Borel–Cantelli transfer then gives, for all sufficiently large $n$, coefficient $692+\gamma\log2$ for both log-mean errors and $696+\gamma\log2$ almost surely for both log-sample errors. These powers and constants have not been optimized.

## Lean entry points

- `Smooth.eventual_local_price` in `SmoothChoose.lean`.
- `WalkIID.smoothed_prices` in `SmoothPrices.lean`: noisy Haar hybrid and score reduction.
- `WalkIID.loglog_of_gap_prices` in `SmoothRate.lean`.
- `WalkIID.exponential_loglog` and `WalkIID.exponential_loglog_of_norm` in `ExponentialRate.lean`. The former uses the moment generating function on an open dual ball, the latter a norm-exponential moment.
- `Simple.simple_loglog` in `SimpleLogLog.lean`: uniform signed-axis model in ordinary units, exponent $\gamma(I_d)$.
