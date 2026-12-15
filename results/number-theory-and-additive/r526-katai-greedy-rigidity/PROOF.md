# One-point rigidity for smooth interval-filling greedy expansions

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r526.md). This is not peer review or formal verification.



## 1. Statement and source

This answers the question after [Daróczy–Kátai (1988), Theorem 7.5, p.199](https://real-j.mtak.hu/7475/1/MTA_ActaMathHung_51.pdf#page=205) ([DOI](https://doi.org/10.1007/BF01903631)), in the order-$k$ formulation of [Kátai (2009), §5, Conjecture 3, pp.154–155](https://publi.math.unideb.hu/paper/1392/download/10_5486_PMD_2009_4342.pdf#page=6). The 1988 theorem gives linearity from differentiability on a set of positive measure in the binary case. Its Lemma 7.1 and Theorem 7.3 supply the backward replacement idea below. For binary terminating expansions, differentiability at one such point was already sufficient even without smoothness by Daróczy–Járai–Kátai (1991), as reported by [Farkas (2002), p.195, Theorem 2.7 and reference 7](https://publi.math.unideb.hu/load_doc.php?p=769&t=pap#page=3).

Let $\lambda_1>\lambda_2>\cdots>0$ be summable, write $L_n=\sum_{j>n}\lambda_j$, and fix an integer $k\ge1$. Assume
$$
 \lambda_n\le kL_n,\qquad
 \lambda_{n+T}\le\lambda_n/2\qquad(n\ge1)
$$
for some positive integer $T$. These are interval filling of order $k$ and smoothness. Write $I=[0,kL_0]$. For $x\in I$, form the greedy digits $\epsilon_n(x)$ by taking the largest digit from $\{0,1,\ldots,k\}$ which does not overshoot the current remainder. Zero is included, as required by the greedy rule near zero and by interval filling; the printed digit list at the page break in the 2009 §5 omits it. After $n$ digits the remainder belongs to $[0,kL_n]$: a saturated digit gives this by induction, and otherwise the remainder is below $\lambda_n$.

Let $F:I\to\mathbb C$ be continuous with $F(0)=0$,
$$
 F(x)=\sum_{n\ge1}F(\epsilon_n(x)\lambda_n),\qquad
 \sum_{n\ge1}\max_{0\le j\le k}|F(j\lambda_n)|<\infty.
$$
No additivity over arbitrary representations is assumed.

**Theorem.** If at even one $x\in I$,
$$
 \limsup_{\substack{y\to x\\ y\in I,\ y\ne x}}
       \frac{|F(y)-F(x)|}{|y-x|}<\infty,                              \tag{1}
$$
then $F(y)=cy$ on $I$ for some $c\in\mathbb C$. In particular, differentiability at a single point suffices, including nonterminating expansions. Every nonlinear continuous example has infinite upper pointwise slope everywhere, endpoints included.

## 2. From one point to an entire tail

For any $c\in\mathbb C$ the function $G(y)=F(y)-cy$ still satisfies digit-additivity. We first record $G(d\lambda_j)=dG(\lambda_j)$ for $0\le d\le k$, also a consequence of the continuity characterization in Kátai §5. Indeed, set $P=k\sum_{i<j}\lambda_i$. For $0\le d<k$ and $0\le y<\lambda_j$, the greedy expansion of $P+d\lambda_j+y$ starts with $j-1$ saturated digits followed by $d$, and continues with the tail of $y$, whose first $j$ digits vanish. Thus
$$
 G(P+d\lambda_j+y)=G(P)+G(d\lambda_j)+G(y).
$$
Let $y\uparrow\lambda_j$ and use continuity and the exact expansion at $P+(d+1)\lambda_j$ to obtain the identity by induction.

Take $c=0$ for (1), or $c=F'(x)$ if differentiability is assumed. We prove that along an unbounded sequence of indices $n$,
$$
 \sum_{j\ge n}|G(\lambda_j)|\le C\eta_n\lambda_n,                       \tag{2}
$$
where $\eta_n$ is bounded in the first case and tends to zero in the second.

Suppose first that infinitely many digits of $x$ are positive, and take any such $n$. Fix **any** $j\ge n$. We adapt [Daróczy–Kátai, Lemma 7.1 and Theorem 7.3, pp.196–198](https://real-j.mtak.hu/7475/1/MTA_ActaMathHung_51.pdf#page=202). Start from the prefix sum through digit $j$ of $x$, within $kL_j$ of $x$ and itself greedy with those digits and a zero tail. If its last positive digit is at $i<j$, reduce that digit by one and fill positions $i+1,\ldots,j$ with the greedy expansion, truncated there, of the released amount $\lambda_i$ using only those later weights. This is possible since $\lambda_i\le kL_i$. The new digits add up to **strictly less** than $\lambda_i$ if the expansion has not terminated. To ensure strictness even if it would terminate, use the strict greedy rule throughout this refill: take the largest digit leaving a strictly positive remainder. Starting with $0<\lambda_i\le kL_i$, the new remainder after each position $l$ lies in $(0,kL_l]$, because either the digit is saturated or the remainder is at most $\lambda_l\le kL_l$. The first refill digit is positive since $\lambda_{i+1}<\lambda_i$.

With this strict refill the resulting **whole finite word** is an ordinary greedy prefix for its own value: earlier digits remain affordable and cannot increase since the total decreased, the reduced digit is correct because its suffix is below $\lambda_i$, and each refill digit is greedy since removing the final positive remainder makes its suffix strictly less than its own weight whenever that digit was nonsaturated. The sum has decreased by at most $kL_j$, and the last positive index has increased. Iterate at most $j-n$ times, reaching a prefix with a positive digit at $j$. In that prefix replace the final digit by $0$ and by $1$. Both new finite words are still greedy, again by only decreasing the total while keeping earlier digits affordable. Their values $u,v$ have $v-u=\lambda_j$ and $G(v)-G(u)=G(\lambda_j)$. Both satisfy
$$
 0\le x-u,\ x-v\le (j-n+1)kL_j+k\lambda_j
                  \le C_0(j-n+1)\lambda_j.                            \tag{3}
$$

By smoothness,
$$
 \sum_{j\ge n}(j-n+1)\lambda_j
 \le \lambda_n\sum_{r\ge0}(r+1)2^{-\lfloor r/T\rfloor}
 \le C_T\lambda_n .
$$
Thus the arguments in (3) are all within $C_0C_T\lambda_n$ of $x$. Take $\eta_n$ to be the supremum of $|G(y)-G(x)|/|y-x|$ in that punctured neighborhood in $I$. Subtract $G(x)$ from the two values and sum (3) to obtain (2). The point is to **sum the lag factor** starting at a positive digit, not to require uniformly bounded runs of zeros in the expansion of $x$.

If $x$ has a terminating expansion, it is not the upper endpoint, whose digits are all saturated. For all sufficiently small $y\ge0$, $x+y$ retains the finite prefix of $x$ through its last nonzero digit: there are only finitely many strict upper thresholds at nonsaturated digits, each with positive slack. The remainder is $y$ and its corresponding initial digits vanish. Thus $G(x+y)-G(x)=G(y)$, also true for $x=0$. Applying this with $y=\lambda_j$, $j\ge n$, gives (2) directly by smoothness.

## 3. Counting cuts and passing to the whole interval

The greedy prefix cells of each depth are intervals with left endpoints equal to their prefix sums. At stage $j$ each parent is cut at the positive multiples $1,\ldots,k$ of $\lambda_j$ from its own left endpoint that lie inside it. This follows inductively from the greedy rule. Distinct cuts at a given stage are separated by at least $\lambda_j$, even in different parents: the first cut of a later parent is at least $\lambda_j$ past its own left endpoint.

Consequently any fixed $[a,b]\subset I$ is divided by the prefixes of length $n-1$ into at most
$$
 n+(b-a)\sum_{j<n}\lambda_j^{-1}\le n+2T(b-a)/\lambda_n
$$
pieces, by grouping indices backwards from $n$ in blocks of $T$. On a single cell the oscillation of $G$ is at most $k\sum_{j\ge n}|G(\lambda_j)|$, because the initial digits agree and each later digit difference has modulus at most $k$. This also holds on the closed cell by continuity; no redigitization of a possibly large saturated remainder is needed. Telescoping across the pieces and using (2) gives
$$
 |G(b)-G(a)|\le C' \eta_n\big(n\lambda_n+2T(b-a)\big).
$$
Since $n\lambda_n\to0$, differentiability at one point gives $G(b)=G(a)$ for all $a,b$, hence $F(y)=cy$. Under (1) alone, taking $c=0$ first gives a global Lipschitz bound. The real and imaginary parts are then differentiable almost everywhere, so the case just proved applies. This completes the proof.
