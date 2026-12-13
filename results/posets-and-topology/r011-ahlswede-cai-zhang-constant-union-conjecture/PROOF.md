# The exact cross-intersection product bound for every intersection size

> ✅ **Lean verification.** The [alternative proof](lean-proof.md) gives the [sharp constant-union and intersection products](../../../formalization/KiwiLean/R011Union.lean) and [all equality cases](../../../formalization/KiwiLean/R011.lean) using only the standard axioms. The [Lean replay](../../../formalization/replays/check-r011.sh) is independent of the finite computation in the original proof below.

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r011.md)
**Proposed theorem.** Let $0\le t\le n$ and let $\mathcal A,\mathcal B$ be two families of subsets of $[n]$ such that $|A\cap B|=t$ for every cross pair. Put $c_j=\binom{2j}{j}/4^j$ for $j\ge0$. The maximum product $|\mathcal A||\mathcal B|$ is
$$
 \max_{0\le m\le n-t}2^m\binom{n-m}{t}
 =\begin{cases}
 2^n c_t & n\ge 2t-1,\\
 \binom nt & t\le n<2t-1.
 \end{cases}
$$
Indeed, the two expressions agree by taking successive ratios of $2^{-j}\binom jt$ on $t\le j\le n$. For each $m$ take a fixed set of size $n-m$ against all sets selecting exactly $t$ of those coordinates, with arbitrary choices on the rest. A [positive-weight extension](../../../self-posed/r136-weighted-constant-cross-intersections/PROOF.md) treats constant weighted intersections. The [equality supplement](equality.md) proposes a classification of all maximizers.

The [1989 source](https://noah.nrw/ubbihs/download/pdf/5110281), Section 4, p. 81, is stated for pairs of binary words with constant union size $\delta=n-t$. Complementing both families translates that condition into our constant intersection size. This is the product conjecture of Ahlswede, Cai and Zhang (1989), as stated by [Alon and Lubetzky](https://arxiv.org/abs/math/0608173). They prove it for all sufficiently large $t$ and also classify the extremizers in their range. The [earlier small-parameter draft](../../../partials/wave-36-3-uniform-cross-intersections-through-twelve/PROOF.md) covers $3\le t\le12$. We reuse its strict-majority and dense-slice reductions in a self-contained argument using entropy and an exact rational check for $9\le t\le255$. See the [priority notes](PRIOR.md).

## 1. Reduction and notation

For $t=0$ disjoint supports suffice. For $t\ge1$ we first prove the upper bound $2^n c_t$ for every $n$, trivially true for $n<t$. Use induction on $n$ at fixed $t$. Suppose the bound fails and take a maximizing pair. By the deletion argument of the earlier draft every coordinate must have strict majority in both families. Indeed if it occurs in at most half of $\mathcal A$, discard those members and project both families off the coordinate. If any discarded member used it, the projection on $\mathcal B$ is injective by the cross condition. Otherwise it loses at most a factor two. In either case induction applies. Every member has size at most $2t-1$ by averaging against the opposite family, so $t=1$ forces the singleton case by strict majority. For $t\ge2$ a member’s complement has size at most $2t-3$ since opposite members have at most $t-1$ points there and every coordinate has strict majority. Thus $t\le n\le4t-4$.

Singletons satisfy the bound since $2^{-m}\binom mt$ has maximum $c_t$. Two members are impossible by strict majority. We also dispose of three members. As in the earlier draft, the coordinates split into a common part of size $o$ and groups of sizes $u\ge v\ge w$ missed by exactly one of the three. A uniform random subset is compatible precisely when its four independent binomial counts $O,U,V,W$ satisfy
$$
 U=V=W=j,\qquad O+2j=t.
$$
All three groups have positive size since one missing group forces $j=0$, contradicting majority in the opposite family. For $w=1$, the probability of compatibility is at most $(c_t+c_{t-2})/8$, by bounding the probabilities of each fixed count in $U,V$ by $1/2$ and using $\Pr(O=h)\le c_h$. This is at most $c_t/3$ for $t\ge3$, as $c_{t-2}/c_t$ decreases and equals $8/5$ at three. For $t=2$, the mean of $W$ under a uniform member of the opposite family is strictly greater than $1/2$, and the mean of $O$ is at least $o/2$. Thus $o<2$, so $j=0$ is impossible. The $j=1$ contribution alone is at most $1/8=c_2/3$. For $w=2$, similarly $t>2$. With $c_i=0$ for negative indices the probability of compatibility is at most
$$
 \frac{c_t}{64}+\frac{c_{t-2}}{8}+\frac{9 c_{t-4}}{256}.
$$
Indeed, the bounds on the atoms at zero, one and two for $U,V$ are $1/4,1/2,3/8$ respectively. This expression is at most $c_t/3$ by checking $t=3,4$ and using the decreasing ratios from four onwards.

If $w\ge3$, the maximum atom of each of $U,V$ is at most $3/8$. The event $O+2W=t$ has probability at most $c_{\lceil t/4\rceil}$ by Sperner, since it is an antichain on $o+w\ge t/2$ bits. As $\sqrt j c_j$ is increasing, this yields at most $(3/8)^2 2c_t<c_t/3$.

Write $a,b$ for the dimensions of the two affine hulls. Each family is the entire binary slice of its affine hull by maximality. Their direction spaces are orthogonal. Every member of either family is perpendicular to all directions of the other. The span of the first family has dimension $a+1$, since its affine hull avoids zero. Therefore $k=n-a-b\ge1$. Choose disjoint sets of pivot coordinates for the two direction spaces, of sizes $a,b$. After choosing pivots for the first, projection onto the remaining coordinates is injective on the second direction space by orthogonality.

For density $\alpha=2^{-a}|\mathcal A|$ and $\beta=2^{-b}|\mathcal B|$, failure requires
$$
 \alpha\beta>g=2^k c_t.
$$
We use the strict-majority affine-slice bounds from the earlier draft, proved again below. Both dimensions are at least three, and
$$
 \alpha\le H(a),\quad \beta\le H(b),\qquad
 H(j)=\begin{cases}
 5/8&3\le j\le5,\\
 9/16&6\le j\le7,\\
 17/32&j=8,\\
 33/64&j\ge9 .
 \end{cases}\qquad(1)
$$
In particular $g<25/64$.

## 2. Exposure and residual directions

Parameterize the first slice by its $a$ pivot bits. The other coordinates are affine functions of these bits, required to take values in $\{0,1\}$. Whenever some such constraint uses at least two unexposed bits, expose all its unexposed bits in one step. Stop when no such constraint remains. Let $r$ be the number of exposed bits and $F=a-r$ the number remaining. On the other side use $s$ and $G=b-s$. Neither $r$ nor $s$ can be zero: in that case the allowed pivot set is a product of one-bit sets, all of which must be unrestricted since the affine span has full pivot dimension. This contradicts strict majority.

For $j\ge0$ put $l(j)=2c_{\lceil(j+1)/2\rceil}$. At a step of size $j$ the current constraint accepts at most the fraction $l(j)$, conditional on the past. Flip variables to make the nonzero coefficients positive and use the two largest levels of the Boolean cube, since the accepted set is a union of two antichains. Define
$$
 f(0)=1,\quad f(1)=0,\qquad f(r)=\max_{2\le j\le r} l(j) f(r-j) \quad(r\ge2).
$$
Thus the exposed bits have at most $2^r f(r)$ possible patterns. In particular $\alpha\le f(r)$ and $\beta\le f(s)$. Also $f$ is nonincreasing from index two onward. For a maximizing partition of an integer at least three, shorten a part of size at least three by one, or if all parts are twos replace two of them by one three. Neither operation decreases the product.

**Proof of (1).** Here is a compact version of the argument of Wave 36.3. We may suppose the dimension $d$ is at least three. In dimension at most two, at most four projected patterns exist and four imply balance. Assume the density exceeds $33/64$. Run the exposure procedure above, using all steps of size at least two before any unary step. Each such step of size $j$ contributes a factor at most $l(j)$. At least one such step is necessary by strict majority and full dimension.

For each remaining variable in turn, choose a constraint nontrivially restricting that variable for some assignment on the cube, since otherwise it is unrestricted and balanced. Suppose the allowed patterns on the already exposed variables have density $\rho$. Both values of the new variable can work only on a proper hyperplane of the old variables, or nowhere. Indeed its coefficient must be $\pm1$ for both values to work and then the remaining affine part has a prescribed value. A proper hyperplane contains at most half the cube by fixing all but one variable. Thus this step reduces density to at most $\rho/2+1/4$, halving excess over $1/2$.

There are at most two steps of size at least two since $(3/4)^3<33/64$. In case of two, both sizes must be at most three since $(5/8)(3/4)<33/64$. Afterward the density is at most $9/16$ in at most six exposed variables. In case of one, size eight or higher is excluded by $l(8)=126/256$. Sizes two or three leave density at most $3/4$, four or five at most $5/8$, six or seven at most $35/64$. With the halvings above these bounds give $9/16$ in dimension at least six, $17/32$ in dimension at least eight, and $33/64$ in dimension at least nine. For the cap $5/8$ in dimensions three to five the sole case requiring attention is one step on all three variables. To exceed $5/8$ requires all six possible accepted patterns. After flips, the two antichains must each have size three, so they are exactly the two middle levels. This gives balanced variables, a contradiction.

Thus for $2\le t\le8$ the density product bound $25/64< 2c_t$ already suffices after the small family cases. The remainder of the proof concerns $t\ge9$.

**Refinement.** There is one refinement when $a>r$. If more than one step was used, $\alpha\le\max_{2\le i\le r-2} f(i)f(r-i)$, taking zero for an empty maximum. Otherwise the first constraint used all $r$ bits. Every remaining bit must occur in a nontrivial constraint, since otherwise it is unrestricted and balanced. For one such constraint, conditional on the exposed pattern, at most one bit value works except possibly on a proper affine hyperplane of the exposed bits. Indeed both values require coefficient $\pm1$ and a specific matching constant. If the remaining affine part is constant, a nontrivial constraint cannot accept both. For a hyperplane involving $i\ge1$ exposed bits, its fraction intersected with the first allowed constraint is at most $c_{\lceil i/2\rceil} l(r-i)$: first test the equation on its $i$ bits by Sperner and then test the first constraint on the others. Therefore, for $a>r$,
$$
 \alpha\le\max\left\{
 \max_{2\le i\le r-2}f(i)f(r-i),\quad
 \tfrac12\left[l(r)+\max_{1\le i\le r} c_{\lceil i/2\rceil}l(r-i)\right]\right\}.       \tag{2}
$$
The second density obeys the corresponding bound for $b>s$.

Each unexposed pivot has a direction vector in the affine hull, obtained by changing just that parameter by one. Within a family these $F$ vectors have disjoint supports, because no dependent coordinate uses two remaining bits. Each support contains its own pivot and no other pivot of this family. Its size is at least two by orthogonality to the opposite family and strict majority. Hence
$$
 F\le n-a,\qquad G\le n-b.                                           \tag{3}
$$
Two-element supports are swaps, since the corresponding opposite columns are proportional nonzero binary vectors and hence identical. Two-element supports of opposite families are therefore disjoint by orthogonality.

## 3. Controlling the intersection by entropy

Sample the two members independently and uniformly. Use base-two entropy, and put
$$
 D=\log_2(1/g),\qquad E=\log_2(f(r) f(s)/g).
$$
For each coordinate let $p_i,q_i$ be its two inclusion probabilities. Thus $t=\sum_i p_i q_i$. The sum of the entropy deficits of the individual pivot bits across both families is at most $-\log_2(\alpha\beta)<D$ by subadditivity. A Bernoulli bit of mean $1/2+z$ has deficit at least $2z^2/\ln 2$ by convexity or Pinsker's inequality. On each pivot bound $p_iq_i$ by the probability belonging to its pivot family, and elsewhere by one. Cauchy–Schwarz gives
$$
 t\le (n+k)/2+\sqrt{(n-k)D\ln 2/2}.                                  \tag{4}
$$

Conditional on all exposed bits in one family, each remaining bit is either forced or free, independently, because the allowed completions are exactly a product. Let $e_j$ denote the probability that the $j$th remaining bit is forced, indexing both families together. The conditional entropy of the unexposed bits of the first family equals $F$ minus the sum of its forcing probabilities. The exposed entropy is at most $r+\log_2 f(r)$. Using the analogous estimate on the other side gives
$$
 \sum_j e_j\le \log_2\frac{f(r)f(s)}{\alpha\beta}<E .
$$
Every coordinate in support $j$ has inclusion probability in the corresponding family at most $(1+e_j)/2$, since conditional on freedom it is balanced. Moreover a support of size three necessarily has $e_j=1$. Otherwise the vector on that support consists of three signs, because on one exposed pattern both values work. The resulting signed relation on the three opposite columns forces one to be the sum of two others, impossible because the latter two have overlapping ones by strict majority.

Keeping just two coordinates in each support, the baseline product bound is one outside all supports, one half for membership on one side and one quarter for membership on both sides. The increase due to forcing is at most $e_j/2$ per kept coordinate of support $j$ by the product bound on probabilities. The overlap size is at most $2\min(F,G)$, giving
$$
 t\le n-\max(F,G)-\tfrac12\min(F,G)+E.                                  \tag{5}
$$

Finally retain the pivot and up to three other coordinates in each support, keeping four if available. Let $H_2,H_3$ count the supports of sizes two and three on both sides combined. The overlap size $Q$ of the two unions of retained coordinates satisfies
$$
 Q\ge 4(F+G)-2H_2-H_3-n\ge 2n-4(k+r+s)-H_3 ,
$$
since $H_2\le n/2$. Off the overlap use the pivot estimate of (4), but for unexposed pivots use their forcing bounds. On the overlap use instead
$$
 p_i q_i\le \tfrac14+\tfrac12(e_j+e_{j'})
$$
for the two corresponding supports. In particular the baseline $(n+k)/2$ saves at least $Q/4$. There are at most $r+s$ exposed pivots, contributing total deviation at most $\sqrt{(r+s)D\ln 2/2}$. The forcing charge is at most half the retained size times $e_j$ for each support, because a retained pivot off the overlap is counted only once. Thus it is at most $2E-H_3/2$, absorbing the possible loss of $H_3/4$ above. We obtain
$$
 t\le r+s+3k/2+\sqrt{(r+s)D\ln 2/2}+2E.                              \tag{6}
$$

## 4. Closing the bounds

Suppose first $t\ge256$. Since $c_t\ge1/(2\sqrt t)$, $D+k\le1+(\log_2 t)/2$ and $D\le(\log_2 t)/2$. Also $E\le D$. Writing $R=r+s$, inequality (6) gives $R>0.88t$: if $R\le t$, the terms beyond $R$ are at most
$$
 2+\log_2 t+\tfrac12\sqrt{t\ln t}<0.12t,
$$
as seen at $256$ and by monotonicity of the ratios thereafter.

For all $j\ge2$,
$$
 f(j)\le \sqrt{8/(\pi(j+1))}.
$$
Indeed, the one-step estimate follows from $c_i\le1/\sqrt{\pi i}$ by Wallis. The cases through five follow directly, with $f(2)=f(3)=3/4$ and $f(4)=f(5)=5/8$. For a split $j=u+v$ with $u,v\ge2$, use $f(u)f(v)$ and assume $u\le v$. For $u=2,3,4$ and $j\ge6$ use $f(u)^2(j+1)\le v+1$, and otherwise $(u+1)(v+1)\ge (8/\pi)(j+1)$, completing the induction. Using (1) on the smaller of $r,s$ when it is at most eight, and $(r+1)(s+1)\ge8(R-8)$ otherwise, yields
$$
 \alpha\beta\le\frac58\sqrt{\frac{8}{\pi(R-8)}}<
 \frac2{\sqrt{\pi(t+1/2)}}\le 2c_t\le g,
$$
where the penultimate comparison is again Wallis. This is a contradiction.

For $9\le t\le255$, the accompanying [integer and rational verification](check.py) rules out all parameters by (1)–(6). It uses no numerical logarithms. For each $k\ge1$ with $g\le25/64$, use upper bounds
$$
 D\le\min\{i\ge0:i\text{ integral},\ 2^i g\ge1\},\qquad
 E\le\tfrac32(f(r)f(s)/g-1),\qquad \ln 2\le7/10.
$$
The second follows from $\ln x\le x-1$ and $\ln2>2/3$. Swap families so $2\le r\le s$. First discard pairs of exposure counts with $\min(5/8,f(r))\min(5/8,f(s))<g$, then apply (6) by squaring the positive part. Loop over $\max(t,k+r+s)\le n\le4t-4$, apply (4), and take all $a\ge\max(3,r)$ and $b\ge\max(3,s)$ with $a+b=n-k$. Apply (3), (5), and then the density caps (1), (2) and $f$. We retain equality in all comparisons to accommodate the [classification](equality.md). No tuple remains. Run with Python 3.10 or later using `python3 check.py`.

## 5. Small ground sets

This proves the upper bound $2^n c_t$ for every $t$. It remains to obtain $\binom nt$ when $t\le n<2t-1$. Induct on $t$. At each $i\in[n]$ restrict both families to members containing $i$ and remove $i$ from those members. The resulting families have constant intersection $t-1$ on $n-1\le2(t-1)-1$ points. Their product is at most $\binom{n-1}{t-1}$ by induction (at the endpoint the two formulas coincide). Summing counts every pair exactly $t$ times and yields $|\mathcal A||\mathcal B|\le\binom nt$. The family consisting only of $[n]$ against the full $t$th level attains it. $\square$

## Prior work and what is new

*Added in the verification campaign (2026-12).*

- **Source.** R. Ahlswede, N. Cai, Z. Zhang, *A general 4-words inequality with consequences for 2-way communication complexity*, Adv. Appl. Math. 10 (1989) 75–94: the conjecture $`M^*(\mu,\delta,n)=\max_{0\le m\le\delta}2^m\binom{n-m}{\delta-m}`$ (Section 4, p. 81), with $`M^*(\mu,\delta,n)`$ the largest $`|\mathcal A||\mathcal B|`$ under constant union $`\delta`$ ((3.10)–(3.11), p. 80). Complementing both families gives the displayed formula with $`t=n-\delta`$, for every $`n`$. [Alon and Lubetzky](https://arxiv.org/abs/math/0608173) and Keevash–Sudakov restate only the range $`n\ge 2t`$ (resp. $`n\ge 2t-1`$), so the clause $`\binom nt`$ for $`t\le n<2t-1`$ is part of the original conjecture but not of those restatements.
- **Known cases.** $`t=0,1`$: the bounds $`2^n`$ and $`2^{n-1}`$ of [Frankl and Rödl](https://doi.org/10.1090/S0002-9947-1987-0871675-6) (also Remark 1 of the 1989 paper), as recounted by Alon–Lubetzky. $`t=2`$: [Keevash and Sudakov](https://doi.org/10.1016/j.jcta.2005.10.008), J. Combin. Theory Ser. A 113 (2006) 1536–1542, Theorem 1.2. All $`t\ge\ell_0`$ for an unspecified $`\ell_0`$, with the complete list of extremal pairs: Alon and Lubetzky, Combinatorica 29 (2009) 389–431, Theorem 1.1; their Section 7 asks for all $`t`$. $`3\le t\le 12`$ (bound only): the repository's [Wave 36.3](../../../partials/wave-36-3-uniform-cross-intersections-through-twelve/PROOF.md). The case $`t=1`$ of the classification is also in [Wave 34.5](../../../self-posed/wave-34-5-cross-one-extremizers/PROOF.md).
- **Ingredients that are not new.** The strict-majority deletion of Section 1 is the reducible-pair step of Keevash–Sudakov (Lemma 2.3 there), as used in Wave 36.3; the three-member analysis and the affine-slice caps (1) are those of Wave 36.3; orthogonal real affine hulls of the two families, exposing groups of pivot variables, and Sperner/two-level bounds are the framework of Alon–Lubetzky. The equality list in the [supplement](equality.md) is the list of Alon–Lubetzky, Theorem 1.1, (4)–(5).
- **What this writeup adds.** The entropy-deficit and forcing-probability bookkeeping of Sections 2–3 (bounds (2)–(6)), which with an explicit analytic argument for $`t\ge256`$ and an exact rational check for $`9\le t\le255`$ proves the bound for every $`t`$; the exact value $`\binom nt`$ for $`t\le n<2t-1`$; and the equality classification for the values of $`t`$ not covered by Alon–Lubetzky. No earlier or parallel work proving the conjecture for all $`t`$ was found in the campaign's search (arXiv, Zenodo, MathOverflow, OpenAlex citations of Alon–Lubetzky, web search; December 2026).

## Reproducibility

*Added in the verification campaign (2026-12).* Python 3.10 or later, standard library only; run from this folder.

| Command | Role | Expected output | Runtime |
|---|---|---|---|
| `python3 check.py` | **THEOREM-CRITICAL**: rules out every parameter tuple for $`9\le t\le255`$ by (1)–(6), with exact rationals, keeping equality cases (also used by the equality supplement and by [R136](../../../self-posed/r136-weighted-constant-cross-intersections/PROOF.md)) | `No feasible parameters for 9 <= t <= 255.` | about 16 s |
| `python3 equal_small.py` | SANITY-ONLY: enumerates all maximizing pairs for $`0\le t\le n\le7`$, asserts the product bound and compares with the predicted classification | eight lines, the last `7 [128, 6832, 11130, 868, 2, 2, 2, 1]` | about 13 s |
