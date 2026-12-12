# Stanley's logarithmic block length has a Gaussian limit

**Source:** [Richard Stanley, MathOverflow 210098 (2015)](https://mathoverflow.net/q/210098). For the exact prescribed pattern of $`m`$ up comparisons followed by $`m`$ down comparisons, periodically repeated and allowed to stop partway through a run, write $`L=L(n,m)`$ for the longest matching subsequence in an independent uniform random permutation. For $`m=\lfloor\log n\rfloor`$, we prove

```math
\frac{L-\mathbb E L}{\sqrt{\mathrm{Var} L}}\ \Longrightarrow\ N(0,1).
```

The same result holds for any integer sequence $`m\to\infty`$ with $`m=O(\log n)`$. This solves the named logarithmic limiting-law question; the normalization is in terms of actual mean and variance, not a sharp asymptotic evaluation of either. It does not classify all possible block-length sequences.

## 1. A statistic with bounded concatenation defect

Realize the permutation by ranks of independent continuous uniform values. For a finite word $`X`$ with distinct values, let $`H(X)`$ be the largest number of *pairs* of complete runs an admissible subsequence can make. Set $`H(\varnothing)=0`$, so for nonempty $`X`$, $`H(X)=\lfloor(L(X)-1)/(2m)\rfloor`$. For any split into consecutive words, we have

```math
H(X)+H(Y)\le H(XY)\le H(X)+H(Y)+1. \qquad (1)
```

For the lower bound, take witnesses ending at the bottom of a down run, with terminal value $`u`$ in $`X`$ and initial value $`v`$ in $`Y`$. If either has zero pairs, keep just the other witness. Otherwise, when $`u<v`$, substitute $`u`$ for the initial value $`v`$ in the $`Y`$-witness. When $`u>v`$, substitute $`v`$ for the terminal value $`u`$ in the $`X`$-witness. Either splice preserves both adjacent strict comparisons and all run lengths. For the upper bound, partition an optimal subsequence into pairs of runs, each sharing a terminal/initial vertex with the next. At most one pair can use both words: the cut is between input positions, not at a vertex. The pairs wholly in either word give feasible subsequences there. Iterating (1) gives defect at most the number of cuts.

Replacing a single observation changes $`H`$ by at most two: split at the singleton and observe that both old and new $`H`$ lie in the same interval of width two. McDiarmid's inequality therefore gives

```math
\mathrm{Var}H(X)\le C |X|,\qquad
\mathbb E|H(X)-\mathbb EH(X)|^4\le C |X|^2. \qquad (2)
```

The constants are uniform in $`m`$.

## 2. A local block with appreciable variance for every exterior

Fix any $`\eta>0`$. We construct a block of length $`B=\lfloor k m^2/2\rfloor`$ with a large fixed integer $`k=k(\eta)`$ such that, as $`m\to\infty`$,

```math
\Pr(H\le k)\longrightarrow 1,\qquad
\Pr(H\ge k+4)\ge \exp(-\eta m). \qquad (3)
```

For the first inequality, completion of $`2(k+1)`$ runs by time $`B`$ would require the relaxed renewal clock to finish that many by time $`B`$. For each new run the clock tries for $`m`$ fresh monotone points of the correct sign with no endpoint requirement. Induction shows this clock is no later than any true witness: the latter uses at least $`m`$ fresh points beyond its preceding turning point. Increments are independent and have the law of $`T_m`$, the number of iid points needed to form a monotone subsequence of length $`m`$. The [ordinary LIS law of large numbers](https://arxiv.org/abs/math/9810105) implies $`T_m/m^2\to 1/4`$ in probability, using $`\Pr(T_m\le t)=\Pr(\mathrm{LIS}_t\ge m)`$. The fixed number of increments therefore exceeds $`B`$ with probability tending to one.

For the other inequality in (3), divide $`B`$ into $`j=2(k+4)`$ consecutive windows of $`W=\lfloor B/j\rfloor`$ observations, discarding the remainder, and choose $`k\ge 20`$. In each window reserve the last $`\lfloor W/k\rfloor`$ observations for a fresh extreme value: above $`1-1/m`$ in an up window and below $`1/m`$ in a down window. With probability tending to one this extreme exists. Among the remaining window observations keep the first $`A=\lfloor(1-2/k)W\rfloor`$ observations lying in $`[1/m,1-1/m]`$, if enough are present. The probability of enough surviving observations tends to one (e.g. by Markov on the total discarded). Conditional on this event the $`A`$ values are iid uniform on the central interval: the event concerns only the retention indicators, not the retained values. Independently of the extreme at the end, request a monotone subsequence of length $`m`$ and the desired sign among these $`A`$. Use all $`m`$ of those points in the first window (there was no preceding endpoint), and any $`m-1`$ in each later window. The alternating extremes then give exactly the correct $`m`$ comparisons per window.

Here $`A/m^2\to \alpha_k=(1-2/k)k/[4(k+4)]`$. For $`x>2`$, the [Deuschel–Zeitouni upper large-deviation theorem](https://arxiv.org/abs/math/9803035) (Theorem 2, the rate first evaluated by Seppäläinen) states

```math
\lim_{A\to\infty}-A^{-1/2}\log\Pr(\mathrm{LIS}_A\ge x\sqrt A)
=I(x),\qquad I(x)=2x\,\mathrm{arcosh}(x/2)-2\sqrt{x^2-4}.
```

In particular $`I(2+\delta)=O(\delta^{3/2})`$; this also follows from $`I'(x)=2\mathrm{arcosh}(x/2)`$. Apply the lower probability bound at $`x=1/\sqrt{\alpha_k}+1/k>2`$, so $`x\sqrt A\ge m`$ for large $`m`$. The per-window success probability is at least $`\exp[-m(\sqrt{\alpha_k} I(x)+o(1))]`$, including retention and endpoint costs. By independence the total cost exponent is $`j\sqrt{\alpha_k}I(x)=O(k^{-1/2})`$, since $`x=2+O(1/k)`$. Choosing $`k`$ fixed so that this exponent is less than $`\eta/2`$ proves (3). No upper-tail approximation moving with $`A`$ is used: $`k,x`$ are constants chosen before the limit.

Now for a word of length $`N\ge B`$, let $`Y_i`$ be its successive disjoint $`B`$-blocks, and set $`M_i=\mathbb E[H_N\mid Y_i]`$. Splitting just before and after $`Y_i`$ in (1), we obtain

```math
M_i\in H(Y_i)+C_i+[0,2],
```

where $`C_i`$ is the sum of the two expected exterior $`H`$-values, independent of $`Y_i`$. By (3), $`M_i`$ has mass at least $`1/2`$ below $`C_i+k+2`$ and mass at least $`e^{-\eta m}`$ above $`C_i+k+4`$. For two independent copies $`M_i,M_i'`$, $`\mathrm{Var} M_i=\frac12\mathbb E(M_i-M_i')^2`$, so $`\mathrm{Var} M_i\ge2e^{-\eta m}`$. The centered $`M_i`$'s are mutually orthogonal in $`L^2`$ by independence, and each is the orthogonal projection of $`H_N-\mathbb EH_N`$ onto centered functions of $`Y_i`$. Consequently

```math
\mathrm{Var} H_N \ \ge\ 2\lfloor N/B\rfloor e^{-\eta m}. \qquad (4)
```

## 3. Independent chunks and the limiting law

Partition the full input into $`q=\lceil n^{1/4}\rceil`$ chunks of lengths differing by at most one, denote the sum of their independent $`H`$'s by $`S`$, and set $`s^2=\mathrm{Var}S`$. If $`m\le M\log n`$ eventually, fix $`\eta>0`$ so small that $`\eta M<1/16`$. Then (4) gives $`s^2\gg n^{1-\eta M}/m^2`$ with fixed constants. Equation (2) bounds the sum of fourth centered moments by $`O(n^{7/4})`$. Thus the Lyapunov ratio is $`O(m^4 n^{-1/4+2\eta M})=o(1)`$, and $`(S-\mathbb ES)/s\Rightarrow N(0,1)`$. By (1), $`0\le H_n-S\le q-1`$. This difference, even centered and in $`L^2`$, is $`o(s)`$; the reverse triangle inequality on centered $`L^2`$ norms gives $`\sqrt{\mathrm{Var}H_n}/s\to1`$. Finally $`L(n,m)=2mH_n+1+R,\ 0\le R<2m`$, and the remainder is likewise negligible after centering and division by $`2ms`$. This proves the claimed CLT. For example, taking $`M=1`$ and $`\eta=1/32`$ in the exact logarithmic case, this also proves $`\mathrm{Var}L\gg n^{31/32}`$ (and $`\mathrm{Var}L=O(nm^2)`$); these are not claimed sharp.

## 4. Optional first-order location

For completeness the natural location is $`\mathbb E L\sim4n/m`$ whenever $`m\to\infty`$ and $`m=o(\sqrt n)`$. This equivalent does not replace the exact mean in the CLT. To prove it, take the same $`B=\lfloor km^2/2\rfloor`$ for any fixed $`k\ge2`$. In fact $`k-1-o(1)\le\mathbb EH_B\le k+o(1)`$. The lower bound follows from the window construction with $`2(k-1)`$ windows: now $`W/m^2\to k/[4(k-1)]>1/4`$, so reserve a fixed small fraction for the extreme endpoint and another fixed small fraction for thinning losses while keeping more than $`(1/4+\delta)m^2`$ central observations for some $`\delta>0`$. The LIS law of large numbers makes all $`2(k-1)`$ windows succeed with probability tending to one. For the upper bound, $`\Pr(H_B\ge j)\to0`$ for every fixed $`j\ge k+1`$ by the relaxed clock. Uniformly for $`j\ge4k`$, if $`2j`$ increments total at most $`B`$, at least $`2j-4k\ge j`$ of them are at most $`m^2/8`$. The probability of this is bounded by $`(4\epsilon_m)^j`$, with $`\epsilon_m=\Pr(T_m\le m^2/8)\to0`$. Summing the tail bounds proves the asserted expectation estimate. Split the whole input into $`B`$-blocks and a residual block; expected $`H`$ of the residual is at most $`\mathbb EH_B`$ by inclusion. By (1), the limit inferior of $`\mathbb EH_n/(n/m^2)`$ is at least $`2(k-1)/k`$ and the limit superior at most $`2(k+1)/k`$, as $`n/B\to\infty`$. Sending $`k\to\infty`$ proves the equivalent.

The accompanying script `analytic-stanley-splice-replay.py` checks the deterministic splice inequalities for 184,928 exact test cases. The script is a regression, not part of the proof.

**Scope and priority:** The ordinary LIS limit and large-deviation theorem are prior inputs, not new results. For each *fixed* m the CLT for this pattern is already a case of Abrams–Babson–Landau–Landau–Pommersheim, *A central limit theorem for repeating patterns* (Electron. J. Combin. 33(2) (2026) #P2.56; arXiv:1204.2872), Theorem 4/Corollary 6, whose concatenation property plays the role of (1); what is added here is uniformity in m (constants in (1)–(2) independent of m, and the variance lower bound (4) for m→∞), giving the CLT for m→∞, m=O(log n). Stanley’s question is about runs of exactly $`m`$ comparisons, not the distinct literature on “$`k`$-alternating” subsequences where successive peaks and valleys must differ in magnitude by $`k`$. An exact title/source-number/phrase search returned no matching Gaussian theorem for the prescribed logarithmic runs; this is a provisional novelty screen, not proof of priority.
