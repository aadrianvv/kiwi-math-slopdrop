> **ID:** `Wave 55.6` · **Category:** Result on Externally Posed Problem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2025
> **Target / Source:** [Nathanson, Bull. Aust. Math. Soc. 114 (2026) 228–236, §4 Problem 4.1 (arXiv:2512.23574v3 §4 Problem 3)](https://doi.org/10.1017/S0004972726101270)
> **Verification Status:** ✅ `KiwiLean.Wave55_6.wave55_6_ranked_closure` proves that every set of positive sumset-intersection orders containing 1 is realizable in the fixed ambient group ℤ, with strict descent, nonempty intersection, and repeated summands allowed. The strict two-module cold replay passed with 8 allowed-axiom reports. [Lean scope and replay](../../../formalization/WAVE55-6-SCOPE.md).
> **Scope & Prior-Work Credit:** The journal §4 numbers this Problem 4.1; arXiv v3 §4 numbers it Problem 3. In semigroups depending on X (products of non-commutative concatenation semigroups) every X ∋ 1 was already realized by van Doorn–Monticone–Tang (arXiv:2604.18869, Thm 1.1); Marques–Nathanson (arXiv:2603.14510, Thms 4–5) realized special spectra in Z. Retained contribution: every X ∋ 1 in the fixed ambient group Z.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-55-6.md)

---

# 55.06 · Every sumset-intersection spectrum containing 1 occurs in the integers

**Source and theorem.** Nathanson, *Intersections of sumsets in additive number theory*, [Bull. Aust. Math. Soc. 114 (2026), no. 2, 228–236](https://doi.org/10.1017/S0004972726101270) §4, Problem 4.1 ([Problem 3 in §4 of arXiv:2512.23574v3](https://arxiv.org/html/2512.23574v3#S4)), asks which sets of positive orders satisfy equality of the iterated sumset of the intersection and the intersection of iterated sumsets. For every $`X\subseteq\mathbb N`$ with $`1\in X`$, there is a strictly decreasing sequence of subsets $`A_q\subseteq\mathbb Z`$, whose intersection $`A`$ is nonempty, such that

```math
X=\{k\ge1:\ kA=\bigcap_{q\ge1} kA_q\}.
```

Order one is automatic and is the only restriction. The single ambient group here is $`\mathbb Z`$; it does not depend on $`X`$. [Van Doorn–Monticone–Tang](https://arxiv.org/html/2604.18869v2) earlier proved the unrestricted product-set realization theorem by a suitable semigroup and a coordinate product. Our count is for the exact **integer sumset** realization, not for the prior product-set classification.

**Setup and notation.** $`\mathbb N=\{1,2,3,\dots\}`$. For $`B\subseteq\mathbb Z`$ and $`k\in\mathbb N`$, $`kB=\{b_1+\dots+b_k: b_i\in B\}`$ (repetitions allowed). A sequence $`(A_q)_{q\ge1}`$ is strictly decreasing if $`A_q\supsetneq A_{q+1}`$ for all $`q`$; $`A=\bigcap_qA_q`$, and always $`kA\subseteq\bigcap_q kA_q`$, with equality at $`k=1`$. Nathanson's Problem 3 (arXiv v3, verbatim): "Let $`(A_q)_{q=1}^\infty`$ be a strictly decreasing sequence of sets in an additive abelian semigroup and let $`A=\bigcap_{q=1}^\infty A_q`$. Describe the set $`\{h\in\mathbb N: hA=\bigcap_{q=1}^\infty hA_q\}`$. What sets of integers arise in this way?" The theorem answers the second question with the ambient semigroup fixed to be $`(\mathbb Z,+)`$: exactly the sets containing 1. It also answers the additive analogue (which that paper explicitly proposes) of the first part of Problems 4 and 7 of Nathanson, arXiv:2604.04781, for $`S_0=(\mathbb Z,+)`$ and index set $`Q=\mathbb N`$: no set containing 1 is missing from $`\mathcal H_{\mathbb N}(\mathbb Z)`$ or $`\mathcal H^*_{\mathbb N}(\mathbb Z)`$. Throughout, $`X\subseteq\mathbb N`$ with $`1\in X`$ is fixed, and $`E=\mathbb N\setminus X\subseteq\{2,3,\dots\}`$ may be empty, finite or infinite.

## A bounded baseline for excluding exactly one order

For each excluded order $`h\ge2`$ put $`x_h=h+1`$ and

```math
D_h=\{0,1\}\cup\{h+2,h+3,\ldots,3h+3\}.
```

Three elementary facts will be used:
1. $`x_h\notin hD_h`$, since using any entry above 1 overshoots it, and using only 0 and 1 gives at most $`h`$.
2. $`x_h+D_h\subseteq(h+1)D_h`$. If the addend is 0, use $`h+1`$ copies of 1. If it is 1, use $`h+2`$ and zeros. For a larger addend the resulting integer is either already in the displayed interval or is a sum of two elements in it, since those two-element sums fill $`[2h+4,6h+6]`$. Zero is available for padding.
3. $`2x_h`$ and $`3x_h`$ are in $`D_h`$. So for every integer $`t\ge2`$, $`t x_h`$ is a sum of at most $`t`$ elements of $`D_h`$ by writing $`t`$ as a sum of 2s and 3s.

Let $`E=\mathbb N\setminus X`$. Use formal signed integer coordinate vectors of finite support. For each $`h\in E`$ reserve one baseline coordinate $`b_h`$, and for each packet label $`j\ge1`$ give this component $`h-1`$ escape coordinates unique to $`(h,j)`$. Also reserve a neutral family of separate escape coordinates, one for each $`j\ge1`$. Enumerate all coordinates at positive integer indices, with $`b_h`$ at index at least $`h`$ and all escape coordinates of label $`j`$ at indices at least $`j`$. For example, take $`b_h`$ at $`2h`$ and assign the escape coordinates to distinct sufficiently large odd indices.

At stage $`q`$, a *single* vector may independently make one of the following choices per component $`h`$, making a nonzero choice in only finitely many components:
- A baseline choice: one element of $`D_h`$ in coordinate $`b_h`$, with all escape coordinates of that component zero.
- One member of a packet with label $`j\ge q`$: for each of its $`h-1`$ distinct escape unit vectors, the packet has that positive vector with baseline value 0. The final member has the negative sum of all the escape unit vectors, with baseline value $`x_h`$.

Independently, the neutral part of a vector is zero or one positive unit in a neutral coordinate with label $`j\ge q`$. Write $`\mathcal B_q`$ for this set of formal vectors, and $`\mathcal D`$ for the vectors making only baseline choices, with neutral part zero. A packet cancels its escape coordinates in a sum if and only if all of its $`h`$ members are used equally often. Each complete packet uses $`h`$ terms in its own component and contributes $`x_h`$ there. Repetition of packets and of summands is permitted.

## Positional encoding without spurious late cancellation

Assign a bound $`C_i\ge1`$ on the magnitude of the $`i`$th coefficient of a single allowed vector, for example $`C_{b_h}=3h+3`$ and $`C_i=1`$ on escape coordinates (packet members have escape entries $`\pm1`$) and on indices left unused by the enumeration, so that $`C_i`$ is defined for every $`i\ge1`$. Define positive integer weights by $`L_1=1`$ and

```math
L_i=1+2i\sum_{a<i} C_a L_a\qquad(i\ge2).
```

Send a finite vector $`v`$ to the integer $`\Phi(v)=\sum_i v_i L_i`$; set $`A_q=\Phi(\mathcal B_q)`$. Two facts follow from domination by the last nonzero digit.
- If $`u,v`$ have coefficients bounded in magnitude by $`kC_i`$ and have the same encoded value, they agree at every index $`i\ge k`$. Otherwise if the last differing index is $`i\ge k`$, its contribution has magnitude at least $`L_i`$, strictly greater than the sum of magnitudes at smaller indices. The case $`i=1`$ has no smaller terms. In particular at $`k=1`$ the allowed single vectors encode injectively.
- For a fixed integer $`y`$ and fixed $`k`$, all vectors $`u`$ with coefficients bounded by $`kC_i`$ and $`\Phi(u)=y`$ have support in a bounded initial interval of indices. If their final index is $`i`$ sufficiently large, $`|y|\ge L_i-k\sum_{a<i}C_a L_a>L_i/2`$, a contradiction.

The first fact verifies $`A_q\supsetneq A_{q+1}`$ using the neutral unit of label $`q`$. It also verifies $`\bigcap_q A_q=\Phi(\mathcal D)=A`$ because each nonzero escape choice eventually disappears and codes are injective on the allowed single vectors.

## Exact evaluation at every order

Fix $`k\ge1`$ and $`y\in\bigcap_q kA_q`$. Choose $`q`$ above the bound in the second digit fact. A representation of $`y`$ by $`k`$ terms from $`A_q`$ lifts to $`k`$ vectors; their sum has no nonzero coefficient at indices $`\ge q`$. Every available escape coordinate is at such an index, so all escape coordinates cancel, and the neutral selections must all be zero. In component $`h`$ the resulting coefficient is $`t x_h`$ plus a sum of $`k-th`$ baseline entries, for some $`t\ge0`$ with $`th\le k`$. (In detail: if the members $`1,\dots,h`$ of the packet $`(h,j)`$ occur $`m_1,\dots,m_h`$ times among the $`k`$ vectors, the coefficient of its $`i`$th escape coordinate is $`m_i-m_h`$; these vanish, so $`m_1=\dots=m_h=:t_j`$, and the packet contributes $`t_jx_h`$ at $`b_h`$ while using $`ht_j`$ of the $`k`$ vectors. With $`t=\sum_jt_j`$, the remaining $`k-th`$ vectors make baseline choices in component $`h`$, a zero choice counting as the baseline entry $`0\in D_h`$.) If $`E=\emptyset`$ there are no components, $`\mathcal D=\{0\}`$, and the argument shows $`\bigcap_qkA_q=\{0\}=kA`$ for every $`k`$.

If $`k\in X`$, then $`k\ne h`$ for every component. When $`t=0`$ the coefficient is already in $`kD_h`$. When $`t=1`$ there is at least one baseline entry ($`k>h`$), so replace that entry plus $`x_h`$ using fact 2, pad if necessary, and keep the remaining entries. When $`t\ge2`$, apply fact 3 and pad. In all cases the coefficient is in $`kD_h`$. Reconstruct $`k`$ vectors in $`\mathcal D`$ coordinatewise: at the finitely many nonzero baseline coordinates take these $`k`$ summands; use only zero elsewhere. Therefore $`y\in kA`$. The reverse inclusion always holds.

If $`k\notin X`$, take $`h=k`$. The value $`x_h L_{b_h}`$ belongs to $`hA_q`$ for every $`q`$ by summing a full packet of any label $`\ge q`$ with the other components zero. If that value belonged to $`hA`$, its baseline coordinate $`b_h`$ would have to be $`x_h`$, by the first digit fact applied at $`k=h`$ and $`b_h\ge h`$. This contradicts $`x_h\notin hD_h`$. Thus exactly the orders in $`X`$ have equality.

## Source and novelty boundary

The semigroup product principle and enforcing exclusions one at a time are earlier methods, credited to Nathanson and van Doorn–Monticone–Tang. Their decreasing-family construction uses a special concatenation semigroup with absorbing outcomes; it does not embed into the additive integers. Here the cancellation packets first live in a free abelian group, and the mixed-radix encoding simultaneously protects each prescribed failed count and prevents all spurious late escape contributions. This gives the classification in the much smaller fixed ambient group. Different problems in these papers, including affine invariance and prescribing an intersection in advance, are not being counted.

## Prior work and what is new

- M. B. Nathanson, *Intersections of sumsets in additive number theory*, arXiv:2512.23574v3; Bull. Aust. Math. Soc. 114 (2026) 228–236: the inclusion $`hA\subseteq\bigcap_qhA_q`$, equality whenever representation counts are finite (Theorems 1–2), and Problem 3 (§4), answered here for $`\mathbb Z`$.
- D. Marques and M. B. Nathanson, *Arithmetical structure of sumset intersections*, arXiv:2603.14510: in $`\mathbb Z`$, the spectra $`\{1\}\cup\{h\ge h_0\}`$ (Theorem 4) and $`\{h:d\nmid h\}`$ (Theorem 5) occur; Corollary 2. These are special cases of the theorem above.
- M. B. Nathanson, *Problems and results on intersections of product sets and sumsets in semigroups*, arXiv:2604.04781: the "master sets" $`\mathcal H_Q(S)`$, $`\mathcal H^*_{\mathbb N}(S)`$, Problems 4 and 7 (whether some $`X\ni1`$ is missing for a given $`S_0`$, or for all $`S`$), and closure of the global sets under intersections by product semigroups (Theorem 14).
- W. van Doorn, P. Monticone and Q. Tang, *Global product intersection sets in semigroups*, arXiv:2604.18869v2: Theorem 1.1 ($`\mathcal H^*_{\mathbb N}`$ over all semigroups is $`\{X\subseteq\mathbb N:1\in X\}`$) and Theorem 1.2, by single-exclusion semigroups $`S_n`$ (words of length $`<n`$ under concatenation, with two absorbing elements; §3.1) combined by a direct product over the excluded orders. The present proof keeps their architecture of one component per excluded order combined by a product, and replaces $`S_n`$ by cancellation packets in a free abelian group and the product by a mixed-radix embedding into $`\mathbb Z`$.

What this writeup adds: the realization of every $`X\ni1`$ inside the single additive group $`\mathbb Z`$ (a strictly decreasing sequence with nonempty intersection), which resolves the second question of Problem 3 for $`\mathbb Z`$ and the additive analogue of the first part of Problems 4 and 7 of arXiv:2604.04781 for $`S_0=\mathbb Z`$. No earlier realization of arbitrary spectra in $`\mathbb Z`$ was found (searches in the verification report).

## Reproducibility

The proof uses no computation. The bundled [`checks/sumset-intersection-spectra-replay.py`](checks/sumset-intersection-spectra-replay.py) is **SANITY-ONLY**: for $`2\le h\le33`$ and $`1\le k<2h+8`$ it checks by direct set computation that $`\bigcup_{t\le k/h}\bigl(tx_h+(k-th)D_h\bigr)`$ equals $`kD_h`$ for $`k\ne h`$ and $`hD_h\cup\{x_h\}`$ for $`k=h`$ (the combined content of facts 1–3 in this range), checks the packet-multiplicity cancellation criterion for $`h\le5`$ and multiplicities $`<4`$, and checks the digit inequality $`L_j>2k\sum_{i<j}C_iL_i`$ for one sample bound sequence. Command (Python 3 standard library, about 5–11 s): `python3 checks/sumset-intersection-spectra-replay.py`; expected output: `Passed 1344 collapsed-order checks, 1360 packet multiplicity checks, and all test digit inequalities.`
