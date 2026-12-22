# Pach–Tardos, Conjecture 3 (cross-intersecting families of vectors): status

*AI-generated research draft. It has not been peer reviewed.*

**Source.** J. Pach and G. Tardos, *Cross-intersecting families of vectors*, arXiv:1405.2805v2,
Graphs Combin. 31 (2015), [Conjecture 3](https://arxiv.org/abs/1405.2805).

> **Conjecture 3.** If $1\le r\le n$ and $p=(p_1,\dots,p_n)$ is a size vector (all $p_i\ge2$),
> then some maximal pair of $r$-cross-intersecting families $\mathcal A,\mathcal B\subseteq
> [p_1]\times\dots\times[p_n]$ consists of balls. If moreover $p_i\ge3$ for all $i$, then every
> maximal pair consists of balls.

"Maximal" means maximising $|\mathcal A|\,|\mathcal B|$. A ball of radius $l$ on coordinates $T$ around $x_0$ is
$\{x:|\{i\in T:x_i\ne(x_0)_i\}|\le l\}$. By their Theorem 4, the two balls of a maximal pair have the same $T$
and the same centre.

## Verdict: NOT SOLVED (partial results)

**What is proved here** (Theorem 2 below). It rests on published results of Pach–Tardos, two short
lemmas proved here, and an exact exhaustive computation.

* (a) The **second part** (all $p_i\ge3$: every maximal pair is a pair of balls) holds for
  **$r=2$ and every $n$**. It also holds for **every $r$ when $n\le10$**. More precisely, it holds for every maximal pair
  with at most 10 relevant coordinates.
* (b) The **first part** (all $p_i\ge2$: some maximal pair is a pair of balls) holds whenever $n\le 9$.

Together with Pach–Tardos (Theorem 1 for $r=1$, Theorem 7 for $\min p_i>r+1$, Theorem 8 for at most $r+3$
relevant coordinates), the new cases are $r=2$ with some alphabet equal to 3, and $n\le10$ (resp. $n\le9$).

**What is not claimed.** The conjecture is not proved for $r\ge3$ with more than 10 relevant
coordinates. It is not proved for $r\ge2$ with binary alphabets and more than 9 coordinates. No counterexample was found.
Section 1 explains why a full solution is out of reach of the methods here. For a uniform alphabet $k$, the conjecture is
the fixed-ground-set form of the cross version of the Ahlswede–Khachatrian $p$-biased theorem at $p=1/k$. That cross
version is the conjecture of Lee–Siggers–Tokushige, which is open in general.

The earlier draft `partials/r061-pach-tardos-cross-intersecting-vectors/PROOF.md` claims the conjecture for all
alphabets $\ge512$. I did **not** referee it, and nothing below depends on it.

---

## 1. Literature and why the problem is hard

Searches (arXiv, web; December 2026) found no resolution of Conjecture 3. Relevant results:

* **Wu–Feng, arXiv:2608.29512 (2026).** For integer sequences with a common alphabet $m\ge t+1$, they prove
  $|H_1||H_2|\le m^{2(n-t)}$, together with the Tokushige measure conjecture for $p_1,p_2\le 1/(t+1)$. In Pach–Tardos
  language this is the uniform-alphabet case with $p\ge r+1$, which the authors' own Theorem 7 already covered for $p>r+1$.
  It gives equality cases only in the open range $p<1/(t+1)$.
* **Lee–Siggers–Tokushige, arXiv:1509.02249, Conjecture 1**, and arXiv:1807.02252 (EJC 2019). They conjecture that for
  cross $t$-intersecting $\mathcal A,\mathcal B\subseteq 2^{[n]}$ with $p$ in the Ahlswede–Khachatrian range of
  index $s$, $\mu_p(\mathcal A)\mu_p(\mathcal B)\le\mu_p(F^t_s)^2$. It is proved for $s=0$ ($t\ge14$, now all $t$ by
  Wu–Feng), for $s=1$ with $t\ge200$, and for each fixed $s$ with $t\ge t_0(s)$. The general case is open.
* Chang–Liu–Liu (arXiv:2606.15618), Wu–Li–Liu–Feng (arXiv:2510.26642) and Wu–Zhang (arXiv:2611.15327) treat other regimes and variants.
  No paper found treats heterogeneous alphabets in the Ahlswede–Khachatrian regime.

**Relation to the open cross-AK problem.** Take a uniform alphabet $k$. Represent a monotone family by its agreement sets
with the all-ones vector (Pach–Tardos, Lemma 10). Then $|\mathcal A|=k^n\mu_{1/k}(\mathcal U)$, and $r$-cross-intersection becomes
$|U\cap V|\ge r$. So the conjecture with all $p_i=k$ says exactly the following: on a fixed ground set $[n]$, the maximum of
$\mu_{1/k}(\mathcal U)\mu_{1/k}(\mathcal V)$ over cross $r$-intersecting families is attained, uniquely up to isomorphism
for $k\ge3$, by ball pairs $\{|X\cap T|\ge|T|-i\}$, $\{|X\cap T|\ge|T|-j\}$.

For $k\in\{3,4,5\}$, $t=r<30$ and $n$ large, an exact rational computation (`lst_check.py`) shows that the best ball pair is
$(F^t_s,F^t_s)$. In that range the conjecture therefore implies Lee–Siggers–Tokushige Conjecture 1 at $p=1/k$.

At $p=1/3$, which is the case of a ternary alphabet, the AK index is $s\in\{t-2,t-1\}$. Already $t=3$ (index $s=1$
or $2$, both endpoints) lies outside every proven case listed above. So the conjecture for the all-ternary alphabet contains a
recognised open problem. This is why a complete proof was not expected from this session.

**Where 512 enters in the earlier draft.** The $512$-argument is a soft probabilistic one. It uses Markov's inequality on
the marginal bound $\Pr(i\text{ deviates})\le1/p_i$ (needs $64/p<1/2$), a geometric majorant with ratio $R\ge p^2/20$, and
"dense prefix" estimates $(2\sqrt6R^{-29/128})^m\le(2/3)^m$. All of these need the ball sizes to grow by a large factor per
layer. For $p=3$ the consecutive layer ratios of the families are $O(1)$, and mass spreads over many layers. No
choice of constants rescues such an argument for small alphabets.

**Obstruction for an Ahlswede–Khachatrian-type argument.** The cross analogue of the AK "pushing–pulling" step is valid
for heterogeneous weights. This is the boundary-exchange lemma in `partials/.../mixed/PROOF.md`, rechecked here. Let the top coordinate have
weight $w=p-1\ge3$. In support form, $D=A_0\setminus A_1$ and $E=B_0\setminus B_1$ lie in single layers $a,b$ with $a+b=n-r$, and
$W(D)\ge(w^2-1)W(A_1)$. Its proof uses the two exchanges (add $D_i$ to $A_1$ and delete $E_{t-i}$ from $B_0$, or
the reverse). Maximality then gives only $(1+wx)(1-y)\le1$ and $(1+wy)(1-x)\le1$. These force *either* $x=y=0$ *or*
$x,y\ge1-1/w$, and the second alternative is realised by the balls themselves.

In the single-family AK proof the two operations coincide ($x=y$ on one family). There the inequality is strict unless the generating sets are
supported on $[t+2s+1]$, which closes the induction. For two families no analogous step closes the induction. One must
identify $A_1$ as an optimal family for a modified problem, and the sections of an optimal pair are not optimal pairs
in general. This is exactly where the uniform-$p$ literature needs random walks and $t\ge t_0(s)$.

---

## 2. The partial theorem

**Theorem 2.**
1. Let all $p_i\ge3$. If $(\mathcal A,\mathcal B)$ is a maximal $r$-cross-intersecting pair with at most $10$ relevant
   coordinates, or if $r=2$, then $\mathcal A,\mathcal B$ are balls.
2. Let all $p_i\ge2$ and $n\le9$. Then some maximal pair consists of balls.

### 2.1 Reduction to shifted closed pairs with all coordinates relevant

Work with monotone families in **agreement form**. A monotone $\mathcal A$ is determined by the up-set
$\mathcal U=\{\{i:x_i=1\}:x\in\mathcal A\}\subseteq2^{[n]}$, and
$|\mathcal A|=\sum_{X\in\mathcal U}\prod_{i\notin X}(p_i-1)$. Two monotone families are $r$-cross-intersecting iff
$|X\cap Y|\ge r$ for $X\in\mathcal U,Y\in\mathcal V$ (Pach–Tardos, proof of Theorem 8). Conversely, any up-sets with this property give
an $r$-cross-intersecting pair. For a family $\mathcal F$ write $\mathrm{dual}_r(\mathcal F)=\{Y:|X\cap Y|\ge r\ \forall X\in\mathcal F\}$.
A pair is *closed* if $\mathcal U=\mathrm{dual}_r\mathcal V$ and $\mathcal V=\mathrm{dual}_r\mathcal U$. Every maximal pair is closed (Pach–Tardos, Theorem 4).

Order the coordinates so that $p_0\le p_1\le\dots$. Call an up-set *shifted* if $X\in\mathcal U$, $j\in X$, $i\notin X$,
$i<j$ imply $X\setminus\{j\}\cup\{i\}\in\mathcal U$, where smaller indices are "more favourable", i.e. smaller alphabets.

*Step 1 (part 2, all $p_i\ge3$).* Let $(\mathcal A,\mathcal B)$ be maximal and not a pair of balls.

(i) By Pach–Tardos Lemma 10 (second part), there is a monotone maximal non-ball pair with no more relevant coordinates.

(ii) Restrict it to the set $R$ of relevant coordinates, $m=|R|$. The restricted pair is maximal in
$\prod_{i\in R}[p_i]$: a better pair there, extended by free coordinates, would beat the original. It is also not a ball pair,
and every coordinate of it is relevant.

(iii) If $r=1$, Pach–Tardos Theorem 1' gives a contradiction. If $m\le r+3$, their Theorem 8.2 does. So assume $r\ge2$ and $m\ge r+4$.

(iv) Pach–Tardos Theorem 6, applied in the restricted space, gives $\prod_{i\le r}p_i\ge\prod_{i\in R}(p_i-1)^{1-2/p_i}$,
with $p$ sorted increasingly on $R$. Hence $(p_i)_{i\in R}$ lies in the finite set produced by `verify/box.py` with
`minp=3`. Its pruning is justified in Appendix A. The same theorem gives $m<5r$, which is the reason $r=2$ needs only $m\le9$.

(v) Make the pair shifted. In support (deviation-set) form, apply the shift $j\to i$ between two coordinates.
  - If $p_i\ne p_j$ and the shift moves something, it strictly increases the product, which is impossible.
  - If $p_i=p_j=p$, the shift keeps the pair cross-intersecting, keeps both sizes, and hence keeps maximality.

  *No coordinate becomes irrelevant.* For $k\notin\{i,j\}$, the weighted frequency $\Pr(k\in S)$ is unchanged, and a coordinate $k$ is
  irrelevant in a down-set iff $\Pr(k\in S)=(p_k-1)/p_k$.
  The frequency of $j$ does not increase. The frequency of $i$ becomes at most $\Pr(i\in S)+\Pr(j\in S)\le 2/p$. This
  uses Lemma 9 of Pach–Tardos: for $p\ge3$ the frequent symbol of a relevant coordinate must be the centre of a monotone family,
  so $\Pr(i\in S)\le1/p$. For $p\ge4$, $2/p<(p-1)/p$. For $p=3$, equality would force every set containing $j$
  to move. But $\{j\},\{i\}\in A$, since both frequencies are positive and $A$ is a down-set, so $\{j\}$ cannot move. Contradiction.

  *The pair stays non-ball.* If the shifted $A'$ were a ball, it would be a ball on all coordinates
  with centre all-ones, i.e. $A'=\{|S|\le a\}$. Since a shift preserves the number of sets of each size and $A$ is
  a down-set, this forces $A=A'$. Then $B$ is a ball by Theorem 4.

  Shifts terminate, because the sum of indices decreases, and the end result is closed under all shifts in a fixed linear
  order refining the alphabet sizes.

(vi) So we have a shifted closed non-ball pair on $m$ coordinates, all relevant, with alphabets in the box, which is maximal.
The computation shows that every such pair has product strictly smaller than the best ball pair. Contradiction.

*Step 1' (part 1, $p_i\ge2$, $n\le9$).* Take a maximal monotone pair (Lemma 10, first part) and shift as in (v). Equal
shifts preserve maximality and unequal shifts cannot move anything. No ball-preservation is needed here. Restrict to the
relevant coordinates $R$.

* If $r=1$, use Theorem 1. If $m\le r+2$, Theorem 8.1 gives a maximal ball pair.
* Otherwise $r\ge2$ and $r+3\le m\le 9$, and Theorem 6 puts the alphabets in the box with `minp=2`. The computation shows that every
  shifted closed pair with all coordinates relevant has product $\le$ the best ball pair in $\prod_{i\in R}[p_i]$. Hence that
  best ball pair is maximal there, and extending it by free coordinates gives a maximal ball pair of the whole space.

### 2.2 Generating all shifted closed pairs

Ordered closed shifted pairs on $[n]$ at level $r$ turn out to be counted by the number of shifted up-sets on $n-r+1$ points:
$2,3,5,10,27,119,1173,44315,16175190,\dots$. The following two lemmas explain this and give the generator used.

Let $(\mathcal U,\mathcal V)$ be a closed pair of shifted up-sets on $\{0,\dots,n-1\}$, both nonempty, with $r\ge2$.
Coordinate $0$ is the most favourable. Write $\mathcal V^+=\{Y\in\mathcal V:0\in Y\}$ and
$\mathrm{lk}\,\mathcal V=\{Y\setminus\{0\}:Y\in\mathcal V^+\}$. Note that $|Y|\ge r$ for all $Y\in\mathcal V$, because $\mathcal U\neq\varnothing$.

**Lemma A.** $\mathcal U=\mathrm{dual}_r(\mathcal V^+)$. Consequently
$$\mathcal U=\Phi_r(W):=\mathrm{dual}_r(W)\ \cup\ \{X\cup\{0\}:X\in\mathrm{dual}_{r-1}(W)\},\qquad W=\mathrm{lk}\,\mathcal V,$$
with the duals on the remaining coordinates.

*Proof.* The inclusion $\subseteq$ is trivial. Let $X\in\mathrm{dual}_r(\mathcal V^+)$ and $Y\in\mathcal V$ with $0\notin Y$.
* If $y\in X\cap Y$, then $Y'=Y\setminus\{y\}\cup\{0\}\in\mathcal V^+$ by shiftedness, and $|X\cap Y|\ge|X\cap Y'|\ge r$.
* If $X\cap Y=\varnothing$, pick any $y\in Y$. Then $Y'\in\mathcal V^+$ and $|X\cap Y'|\le1<r$, which is impossible.

So $X\in\mathrm{dual}_r\mathcal V=\mathcal U$. The displayed formula follows by splitting on whether $0\in X$. $\square$

**Lemma B.** $(\mathrm{lk}\,\mathcal U,\mathrm{lk}\,\mathcal V)$ is a closed pair of shifted up-sets at level $r-1$ on $\{1,\dots,n-1\}$.

*Proof.* Links at the most favourable coordinate of shifted families are shifted, and cross $(r-1)$-intersection is
clear. Let $X'$ be such that $|X'\cap Y'|\ge r-1$ for all $Y'\in\mathrm{lk}\,\mathcal V$. We show $X=X'\cup\{0\}\in\mathcal U$.
* For $Y\in\mathcal V^+$, $|X\cap Y|=|X'\cap(Y\setminus 0)|+1\ge r$.
* For $Y\in\mathcal V$ with $0\notin Y$ and $y\in X'\cap Y$, the set $Y\setminus\{y\}$ lies in $\mathrm{lk}\,\mathcal V$, so $|X\cap Y|=|X'\cap Y|\ge r$.
* For $Y\in\mathcal V$ with $0\notin Y$ and $X'\cap Y=\varnothing$, the set $Y\setminus\{y\}\in\mathrm{lk}\,\mathcal V$ would give $0\ge r-1\ge1$, which is impossible.

The same argument works with the roles of $\mathcal U$ and $\mathcal V$ exchanged. $\square$

Iterating, every closed shifted $\mathcal U$ at level $r\ge2$ on $m$ points equals
$\Phi_r(\Phi_{r-1}(\cdots\Phi_2(W)))$ for some shifted up-set $W$ on $m-r+1$ points, each $\Phi$ adding a new most
favourable coordinate. Every output is a dual, hence closed. The program therefore runs $W$ over **all** shifted up-sets on
$m-r+1\le8$ points: $16{,}175{,}190$ of them on 8 points, streamed. At level 1 every up-set is closed (blocker duality: the double blocker of an up-set is itself), which is the base case.

*Cross-check.* For $m\le7$ the number of distinct outputs equals the number of closed shifted pairs found by an
independent brute-force enumerator: all shifted up-sets on $m$ points paired with their duals, `enum.cpp` / `enum8.cpp`
in the scratch area. For example $(8,2)$ gives 44315, $(8,3)$ gives 1173 and $(8,4)$ gives 119. The worst ratios agree with an independent floating-point enumerator. For $n=4$, a
brute force over all 168 up-sets confirmed the shifted closed pairs.

### 2.3 What the program checks

For each $(m,r)$ and each alphabet vector in the box, the program `verify/verify.cpp` does the following.
1. It computes the best ball product exactly. Balls are taken on prefixes $T=\{0,\dots,k-1\}$, which is enough by Theorem 4, with all radius splits. Integers are 128-bit
   and products are compared in 256 bits.
2. For every generated closed pair with all $m$ coordinates relevant, it checks that $|\mathcal A||\mathcal B|\le$ best (part 1), or that
   $|\mathcal A||\mathcal B|<$ best whenever the pair is not two full-threshold families (part 2). In the monotone,
   all-relevant setting, a ball must be centred at all-ones on all coordinates, as shown in Step 1 (v).
3. It asserts closedness $\mathrm{dual}_r\mathrm{dual}_r\mathcal U=\mathcal U$ and the equality of the relevant-coordinate sets of $\mathcal U$ and $\mathcal V$.
4. With `CHECK_SHIFT=1` it asserts that every generated $\mathcal U$ is shifted (run for uniform alphabet 3 at $(7,2),(7,3),(8,2),(8,3),(8,4),(9,3)$: all shifted; distinct counts 1173, 119, 44315, 1173, 119, 44315, equal to the brute-force counts for $m\le8$ (the $(9,3)$ count has no independent brute force), so for $m\le8$ the generated set equals the set of all closed shifted pairs).
5. A mutation self-test (`MUTATION_TEST=1`, which lowers the best value to 70%) must report violations, and it does.

### 2.4 Runs that finished (all with 0 violations)

Command: `verify/run_all.sh`. Each line below is copied from program output. Runs from after the memory fix were made under
`ulimit -v 1500000`.

Part 1 (`minp=2`, test $\le$):

| (m,r) | #vectors | #closed | non-ball all-relevant | worst non-ball/best |
|---|---|---|---|---|
| (5,2) | 30 | 27 | 13 | 0.910 |
| (6,2) | 26 | 119 | 87 | 0.903 |
| (6,3) | 151 | 27 | 13 | 0.855 |
| (7,2) | 23 | 1173 | 1048 | 0.953 |
| (7,3) | 110 | 119 | 87 | 0.863 |
| (7,4) | 813 | 27 | 13 | 0.826 |
| (8,2) | 23 | 44315 | 43135 | 0.967 |
| (8,3) | 91 | 1173 | 1048 | 0.917 |
| (8,4) | 508 | 119 | 87 | 0.842 |
| (8,5) | 4653 | 27 | 13 | 0.802 |
| (9,2) | PENDING | | | |
| (9,3) | 80 | 44315 | 43135 | 0.937 |
| (9,4) | 378 | 1173 | 1048 | 0.883 |
| (9,5) | 2372 | 119 | 87 | 0.827 |
| (9,6) | 27746 | 27 | 13 | 0.782 |

Part 2 (`minp=3`, test $<$ for non-balls):

| (m,r) | #vectors | worst non-ball/best |
|---|---|---|
| (6,2) | 4 | 0.842 |
| (7,2) | 2 | 0.883 |
| (7,3) | 29 | 0.837 |
| (8,2) | 2 | 0.917 |
| (8,3) | 16 | 0.861 |
| (8,4) | 154 | 0.746 |
| (9,2) | PENDING | |
| (9,3) | 10 | 0.900 |
| (9,4) | 88 | 0.812 |
| (9,5) | 795 | 0.722 |
| (10,2) | box empty | |
| (10,3) | PENDING | |
| (10,4) | 54 | 0.874 |
| (10,5) | 410 | 0.790 |
| (10,6) | 4073 | 0.705 |

*Note on a killed run.* A first attempt at (9,6) part 1 stored per-vector tables for all 27746 vectors at once. It
was killed for excessive memory and proves nothing. The program was changed to process vectors one at a time,
and (9,6), (9,5), (8,5) part 1 were rerun under `ulimit -v 1500000` and finished. They are listed above.

**Coverage.**
* Part 2 for $r=2$ needs $m\in\{6,7,8,9\}$: $m\le5$ is Theorem 8.2 and $m\ge10$ is excluded by $m<5r$.
* Part 2 for at most 10 relevant coordinates needs $r\ge2$ and $r+4\le m\le10$.
* Part 1 for $n\le9$ needs $r\ge2$ and $r+3\le m\le9$.

Each of these sets of $(m,r)$ is exactly the corresponding table.

### 2.5 The three steps most likely to be wrong

1. The reduction to shifted, all-relevant pairs (Step 1 (v)), especially that no coordinate becomes irrelevant and that the
   pair stays non-ball. It relies on Lemma 9 of Pach–Tardos for monotone families.
2. The completeness of the generator: Lemmas A and B and the order conventions in the code. The independent count
   cross-check for $m\le8$ supports it.
3. The box: the use of Pach–Tardos Theorem 6 in the restricted space, and the pruning in `box.py` (Appendix A).

## 3. Numerical exploration and dead ends

* An independent floating-point enumerator (`enum.cpp`) covered all closed shifted pairs for $n\le7$ and alphabet sizes $2..6$
  (all nondecreasing vectors), for $n=6$ with sizes $3..8$ and $n=7$ with sizes $3..6$. No non-ball pair came within 4.5% of the best ball
  ($r\ge2$).
* Margins shrink slowly with $n$, for example uniform alphabet 3 with $r=2$: 0.842 ($n=6$), 0.883 ($n=7$), 0.917 ($n=8$). Binary
  alphabets give the closest calls: 0.967 at $2^8$, $r=2$.
* Near ties between ball configurations, i.e. alphabet vectors where two prefix sizes $|T|$ tie, did not produce near-optimal
  non-balls in the boxes tested.
* *Dead end:* a dynamic programme over Pareto frontiers of section measures, recursing on one coordinate, is **invalid**.
  It reported products above the true optimum (e.g. $841/3^{10}$ for $3^5$, $r=2$), because the compatibility between
  sections depends on the families, not only on their measures.
* *Limit of the method:* the generator needs all shifted up-sets on $m-r+1$ points. Nine points is out of reach (the counts grow from $4.4\cdot10^4$ on 7 points to $1.6\cdot10^7$ on 8). So $r=3$, which needs up to $m=14$, and binary cases with $m-r\ge8$ remain open.

## Appendix A. The box

Theorem 6 gives $\sum_{i\le r}g(p_i)-\sum_{i>r}f(p_i)\ge0$, where $f(y)=(1-2/y)\log(y-1)$ and $g=\log-f$, with $p$ sorted.

* $f$ is increasing on $y\ge2$.
* $g\le g(3)$, and $g$ is decreasing on $y\ge3$. Both facts are checked by `box.py` up to $2\cdot10^5$. Beyond that,
  $g(y)=\frac{2\log y+1}{y}+O(\frac{\log y}{y^2})$ is decreasing, and every alphabet in the boxes is $\le125$.

So, given a prefix, an upper bound for the margin of any completion is: exact terms for the prefix, $g(3)$ for unfilled
positions $\le r$, and $-f(x)$ for unfilled positions $>r$, where $x$ is the last prefix value. Once this bound is negative at some $x\ge3$, it stays
negative for larger $x$. A tolerance $10^{-9}$ in logarithms makes the output a superset of the exact set.

## Files

* `verify/verify.cpp`: the exact checker (generator from Lemmas A and B, ball comparison, self-test).
* `verify/box.py`: the alphabet boxes from Theorem 6.
* `verify/run_all.sh`: reruns everything and prints the lines quoted in §2.4.
* `verify/lst_check.py`: the uniform-alphabet comparison of balanced and unbalanced ball pairs (§1).
