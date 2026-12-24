# Strong completeness of rounded powers for each fixed multiplier up to 1.543689…

This part of the [geometric floors result](PROOF.md) prescribes the multiplier. The [converse order of quantifiers](FIXED-BASE.md) is proved separately.

Let $`\kappa`$ be the root greater than one of $`\kappa^3(\kappa-1)=2`$.

**Theorem.** For every fixed $`t>0`$ and Lebesgue-almost every base

```math
\sqrt2<q<\kappa,
```

the set of integers $`a_h=\lfloor t q^h\rfloor`$, $`h\ge1`$, is strongly complete: after any finite deletion, every sufficiently large integer is a sum of distinct remaining values.

Together with the separate result below $`\sqrt2`$, this yields strong completeness for every fixed $`t>0`$ and almost every $`1<q<\kappa`$. This is not a classification of all pairs as in [Erdős and Graham (1980), p. 57](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=53).

**Prior method and new step.** The [sparse-remainder argument in the Davis collection](https://github.com/1337isnot1337/solved-conjectures/blob/d93f38b10e8cad3f7406a54c7878c669cf39a2ae/results/komornik-upper-gaps/sparse-remainders.md) proves vanishing upper gaps for *unrounded real* binary sums for almost every base up to $`\kappa`$, in work on Komornik's question. We use its four-place spacing, two-path centering and maximal interior gap idea. We give the needed real argument below, with a short parameter-density proof of the small-remainder input. A small real remainder alone is insufficient for floors, since rounding a growing block can cost its whole length. The main new ingredient is an exact signed difference of **one** between rounded sums at arbitrarily late scales. We slide only the base. The real difference scarcely changes, but a finite family of fractional parts can be made to move together. A two-coordinate rounding argument neutralizes intervening terms.

## 1. Sparse blocks and transversality

Work on a compact rectangle

```math
\sqrt2<a\le q\le b<\kappa,\qquad 0<A\le t\le B<\infty .
```

A word $`e_1,\ldots,e_L`$ in $`\{-1,0,1\}`$ is sparse if distinct nonzero positions are at least four apart. Define

```math
P_e(q)=q-1-\sum_{i=1}^L e_i q^{-i}.
```

For such a word, uniformly in its length, $`P'_e(q)>1/5`$ whenever $`|P_e(q)|\le 1/16`$ in the stated base range. Indeed

```math
qP'_e(q)+2P_e(q)=3q-2+\sum_i(i-2)e_i q^{-i}.
```

The absolute value of the sum is at most

```math
\frac1{\sqrt2}\left(1+\sum_{k\ge1}(4k-1)4^{-k}\right)
=\frac{22}{9\sqrt2}.
```

The first nonzero position costs at most $`1/\sqrt2`$ and the later ones have index at least $`1+4k`$, where $`(i-2)2^{-i/2}`$ is decreasing. This proves the bound. The derivatives also have an absolute upper bound by the geometric series.

**Greedy estimate.** For every sufficiently large $`j`$ and every $`s>j`$, there is a sparse word of length $`L=s-j`$ with

```math
\left|a_{s+1}-a_s-\sum_{i=1}^L e_i a_{s-i}\right|\le 16B b^j . \qquad\text{(1)}
```

With real powers instead of floors, the same construction gives a word of any length $`L`$ satisfying $`|q^L P_e(q)|\le16`$.

Here are the details. Normalize a partial difference after $`i`$ digits by $`t q^{s-i}`$, writing its value as $`r`$. Each further digit sends

```math
r\longmapsto qr-e_{i+1}+O((A a^j)^{-1}).
```

The initial value is $`q-1+O((A a^j)^{-1})`$. Put

```math
c=(q+q^{-2})^{-1},\qquad M_0=qc.
```

At a block boundary choose a zero if $`|r|\le c`$, and otherwise choose $`\mathrm{sgn}(r)`$ followed by three zeros. For unrounded powers the outer block sends $`|r|`$ with its initial sign factored out to $`q^3(q|r|-1)`$. At $`|r|=c`$ this is $`-M_0`$ and at $`|r|=M_0`$ it is strictly less than $`M_0`$ because $`q^3(q-1)<2`$. Also $`q-1<M_0<1`$. By compactness, choose a fixed small $`\lambda>0`$ with $`M_0+\lambda<1`$ and the outer upper endpoint still strictly less than $`M_0+\lambda`$ at $`M_0+\lambda`$. The inner branch has absolute output at most $`M_0`$. Thus $`|r|\le M_0+\lambda`$ at block boundaries is preserved for all large $`j`$ including the perturbations. Truncating a final block leaves $`|r|\le16`$ (even the bound $`q<2`$ suffices for the intermediate steps from $`|r|<1`$). The unrounded proof has zero errors and no lower-scale restriction. This proves (1).

## 2. Exact unit defects at fixed multiplier

**Lemma.** For each fixed $`t>0`$, for almost every $`q`$ in the base interval and every sufficiently large integer $`j`$, there are arbitrarily large $`s>j`$ and sparse words of length $`s-j`$ with

```math
a_{s+1}-a_s-\sum_{i=1}^{s-j} e_i a_{s-i}=1. \qquad\text{(2)}
```

Throughout the proof of this lemma $`t`$ is fixed. Fix $`j`$ large enough for (1), and suppose a measurable set $`E\subset[a,b]`$ of positive length has no solution of (2) at any $`s\ge S`$. Here we may take the entire set of such bases, which is measurable by countability. Put $`D_*=16B b^j`$.

### Two tools for phases

For any fixed finite list of distinct integer indices $`i`$, as $`s\to\infty`$ the fractional parts

```math
p_i(q)=\{t q^{s-i}\}
```

become jointly uniform on the corresponding torus when $`q`$ is sampled with normalized Lebesgue measure on **any fixed measurable subset** of $`[a,b]`$ of positive measure. In fact a nontrivial Fourier character has phase $`t q^s P(q)`$, where $`P`$ is a nonzero Laurent polynomial with integer coefficients. Outside arbitrarily small neighborhoods of its finitely many zeros, the first derivative has magnitude tending uniformly to infinity and is monotone on each remaining interval for large $`s`$: the leading terms of the first and second derivatives are respectively $`t s q^{s-1}P(q)`$ and $`t s(s-1)q^{s-2}P(q)`$. The first derivative estimate for oscillatory integrals gives convergence to zero on intervals, and approximation in measure gives it on arbitrary measurable subsets. The Fourier criterion proves the assertion.

We also need a finite rounding observation. Given arbitrary real $`d_i`$ and coefficients $`c_i\in\{-1,0,1\}`$ on any finite index set, there are phases $`p_i\in(0,1)`$ at continuity points such that

```math
\left|\sum_i c_i(\{p_i+d_i\}-p_i)\right|\le 2,\qquad
\left|\sum_i c_i(\{p_i-d_i\}-p_i)\right|\le 2. \qquad\text{(3)}
```

Indeed, the two-dimensional contribution for each $`i`$ takes finitely many values on open continuity intervals, and uniform $`p_i`$ gives mean zero. Consider nonnegative weights on those values with total weight one per index and with the sum of the weighted vectors zero. For $`r`$ indices this nonempty polytope has an extreme point with at most $`r+2`$ positive weights: more would give a linear dependence among the corresponding columns of the $`r+2`$ constraint rows and permit a two-sided perturbation. Thus at most two indices require a mixture. Replacing each mixture by a single value from its support changes either coordinate by at most one per index, proving (3).

### The small change of base

For bounded real $`u`$, define

```math
Q_{s,u}(q)=q+\frac{u}{s t q^{s-1}} .
```

For each fixed bound on $`|u|`$ these maps converge uniformly to the identity, with derivative $`1-(s-1)u/(st q^s)\to1`$ uniformly. They are injective on the interval for large $`s`$. In particular, for each fixed $`U>0`$,

```math
\int_E\int_{-U}^{U}\mathbf1_{E^c}(Q_{s,u}(q))\,du\,dq\ \longrightarrow\ 0. \qquad\text{(4)}
```

To see this approximate $`\mathbf1_E`$ in $`L^1(\mathbb R)`$ by a continuous compactly supported function. The derivative bound controls the error after composition, and uniform continuity handles the approximant.

Write $`f_i(u)=t Q_{s,u}(q)^{s-i}`$ for $`-1\le i\le s-j`$. Uniformly for these $`i`$ and $`|u|\le U`$, Taylor's formula gives

```math
f_i(u)-f_i(0)=(1-i/s)u q^{-i}+O_{U,t}(q^{-s-i}).
```

Indeed the relative increment in the base is $`u/(s t q^s)`$ and the exponent is at most $`s+1`$. The sum of the errors over $`i`$ tends to zero. In particular for $`i>0`$,

```math
|f_i(u)-f_i(0)|\le 2U a^{-i} \qquad\text{(5)}
```

for all sufficiently large $`s`$.

At any anchor $`q`$, take the greedy word in (1), with $`c_{-1}=1`$, $`c_0=-1`$, and $`c_i=-e_i`$ for $`i>0`$. Keep this word fixed when varying $`u`$. Its signed **real** sum changes by

```math
\sum_{i=-1}^{s-j} c_i (f_i(u)-f_i(0))=u P_e(q)+O_{U,t}(1/s)=o(1), \qquad\text{(6)}
```

since $`|P_e(q)|\le(D_*+s+2)/(tq^s)`$ and $`\sum_{i=-1}^\infty |i| q^{-i}`$ is uniformly bounded. All these estimates are uniform in the chosen word satisfying (1). We will make its signed fractional-part sum change substantially in opposite directions at $`u=\pm U`$.

### Selecting finitely many coordinates

Choose a transcendental density point $`q_0`$ of $`E`$ in $`(a,b)`$. Run the unrounded greedy rule there indefinitely. No equality $`|r|=c`$ occurs: each $`r`$ after $`i`$ digits is the polynomial $`q^i P_e(q)`$ of degree $`i+1`$, and $`c=q^2/(q^3+1)`$, so an equality would give a nonzero integer polynomial equation. No remainder is zero either. There are infinitely many nonzero digits, since otherwise the remaining nonzero remainder would be repeatedly multiplied by $`q_0>1`$ and become unbounded. For any **fixed** initial length, the rounded greedy words agree with these initial signs throughout some neighborhood of $`q_0`$ when $`s`$ is sufficiently large. This follows by the strict branch tests and the fact that the rounding errors in any fixed number of initial steps tend uniformly to zero.

Choose $`M_1`$ so that the active indices $`I=\{i:-1\le i\le M_1,\ c_i\ne0\}`$ in this initial word number more than $`10(D_*+10)`$. By Kronecker's theorem for a continuous linear flow on a torus, choose $`U>0`$ with

```math
\|U q_0^{-i}-c_i/4\|<1/100,\qquad i\in I.
```

The required rational independence of the finite list $`q_0^{-i}`$ follows from transcendence. For phases $`p_i\in(0.45,0.55)`$ and $`q`$ close enough to $`q_0`$, the signed fractional increments

```math
c_i(\{p_i+U q^{-i}\}-p_i),\qquad c_i(\{p_i-U q^{-i}\}-p_i)
```

are respectively larger than $`1/5`$ and smaller than $`-1/5`$ at every active index in $`I`$.

Now choose a fixed $`M>M_1`$ so large that $`\sum_{i>M} 4U a^{-i}<1/4`$. For $`M_1<i\le M`$ use (3) at $`d_i=U q_0^{-i}`$ with the corresponding real greedy signs. We can choose open intervals of phases at these indices on which the two sums in (3) remain of magnitude less than three for $`q`$ close to $`q_0`$. Include arbitrary open phase intervals at any inactive initial positions.

Shrink these intervals to a product of positive-length intervals $`J_i`$, $`-1\le i\le M`$, so that all floor jumps of the finitely many affine functions

```math
p_i+u q_0^{-i},\qquad -U\le u\le U,
```

are uniformly separated from one another and the endpoints. This is possible because only finitely many integer levels are relevant and coincidences or endpoint hits exclude only finitely many proper affine hyperplanes in the open phase box. Choose a point off them, then take small closed subintervals with nonempty interiors there. All properties persist with a common separation $`\delta>0`$ (reduced if necessary) for $`q`$ in a sufficiently small fixed neighborhood $`V`$ of $`q_0`$, and also for the actual functions $`p_i+f_i(u)-f_i(0)`$ when $`s`$ is large. Indeed these functions are strictly increasing in $`u`$ and converge uniformly to their affine models for the finite index list. Choose $`V`$ also to ensure stability of all first $`M`$ signs as above. The endpoint increment inequalities have slack and so persist. The set $`E\cap V`$ has positive length.

### Remote terms and the contradiction

There is a positive lower bound, independent of all sufficiently large $`s`$, on the measure of anchors $`q\in E\cap V`$ satisfying

```math
p_i(q)\in J_i\quad(-1\le i\le M),\qquad
\|t q^{s-i}\|>2U a^{-i}\quad(M<i\le s-j). \qquad\text{(7)}
```

To prove it, impose the remote conditions first only up to any fixed $`H>M`$. By joint uniformity, the limiting measure is at least

```math
|E\cap V|\prod_{i=-1}^M |J_i|\prod_{i>M}(1-4U a^{-i})>0,
```

independently of $`H`$. For $`r\ge1`$ and $`0<v<1/2`$ one has

```math
|\{q\in[a,b]:\|t q^r\|\le v\}|\le C_{a,b,t}v.
```

Indeed in the variable $`w=t q^r`$ the inverse derivative is decreasing and bounded above by $`1/t`$ for $`q\ge a>1`$. Integrate it on the length-$`2v`$ pieces about successive integers, bounding each supremum except the first by the integral over the preceding unit interval (or allow two initial pieces). The sum of these integrals is at most $`b-a`$. Thus the remaining remote exclusions cost $`O_{a,b,t}(U a^{-H})`$ unconditionally. Choose $`H`$ large after the phase boxes and then let $`s\to\infty`$. This proves (7).

On those anchors, (5) ensures all remote floors remain unchanged, and their total fractional change has magnitude below one. The primary phase contributions exceed $`|I|/5`$ at $`+U`$ and are less than $`-|I|/5`$ at $`-U`$; the intermediate contribution costs at most three in each direction. By (1) and (6), the integer function

```math
D(u)=\sum_{i=-1}^{s-j} c_i\lfloor f_i(u)\rfloor
```

therefore satisfies $`D(-U)>2`$ and $`D(U)<-2`$. Every jump has magnitude at most one and consecutive jump locations are separated by at least $`\delta`$. Hence on some open subinterval of length at least $`\delta`$ this integer function equals one. The word used here need not be greedy for the new base: it is still sparse, which is all (2) requires. This whole interval of offsets leaves $`E`$ as soon as $`s\ge S`$, contradicting (4) by the uniform lower bound in (7). This proves the lemma on taking a countable union over $`S,j`$.

## 3. Steering the two paths

We detail the geometry needed to use (2). Let $`R=1/(q-1)`$ and

```math
B_*=\frac{q^{-1}}{1-q^{-4}}.
```

We have $`R-B_*>1`$, equivalently $`q^4<q^2+q+2`$; this follows from $`q^4<q^3+2`$ and $`q^2<q+1`$. Choose $`\eta>0`$ small and $`u`$ such that

```math
R-B_*>1+2\eta,\qquad
\frac1{q+1}<u<\frac{R-B_*-2\eta}{q^2}.
```

The second interval is nonempty since $`q^2/(q+1)<1`$.

For a target $`z`$, after selecting digits above position $`p`$, let $`x_p`$ denote the remaining amount divided by $`tq^{p+1}`$. In the real model (terms $`tq^p`$) choosing a digit $`d=0,1`$ sends $`x_p`$ to $`qx_p-d`$; with floors it sends $`x_p`$ to $`qx_p-d+O(1/(tq^p))`$. In the centered coordinate $`Y=2x_p-R`$, the two maps are therefore $`Y\mapsto qY\pm1`$ up to the stated type of error.

Suppose $`|Y|\le u`$ before places $`s+1,s`$. Use $`10`$ and $`01`$ respectively on two paths. At the following places $`s-i`$ for $`1\le i\le L=s-j`$ choose the two digits to have difference $`-e_i`$, keeping both equal when $`e_i=0`$. The difference of the two sums is then the expression in (2). In the unrounded model the normalized difference at the end, in units of $`tq^j`$, is $`q^L P_e(q)`$.

The **mean** $`Y_0`$ of the two centered coordinates after the initial two digits equals $`q^2Y`$ up to $`O(1/(tq^j))`$. In the next steps its changes are $`Y_i=qY_{i-1}`$ at a nonzero digit and $`Y_i=qY_{i-1}\pm1`$ at a zero, with the same uniform error bound; in the real model there are no errors. Define

```math
B_i=\sum_{\ell=i+1}^L |e_\ell|q^{i-\ell}.
```

Then $`B_i\le B_*`$ by spacing and $`qB_{i-1}=|e_i|+B_i`$. We can maintain

```math
|Y_i|\le R-\eta-B_i. \qquad\text{(8)}
```

This holds initially by the choice of $`u`$. At nonzero digits the bound before rounding is $`R-q\eta-B_i`$. At zeros choose the common digit minimizing the ideal absolute value, giving at most $`\max(1,R-q\eta-B_i)`$. The slack is uniform in the word length, so the estimate also holds for floors when $`j`$ is sufficiently large. At the end $`B_L=0`$. If the absolute normalized difference is below $`\eta/2`$, the two final uncentered coordinates both lie in $`[\eta/4,R-\eta/4]`$. In particular this applies to (2) for large $`j`$.

## 4. A real finite-scale centering fact

To use an integer word at its **prescribed** indices we need a fixed-length preliminary steering step. Here is a proof of the real input, adapting the sparse-remainder argument cited above. Put

```math
P_m^*=\left\{\sum_{i=0}^{m-1} d_i q^i:d_i\in\{0,1\}\right\}.
```

These finite sets have endpoints $`0,R(q^m-1)`$ and successive gaps at most one, by induction adjoining a translate by $`q^m`$ (the old maximum is at least $`q^m-1`$).

For almost every base under consideration there are sparse words with

```math
0<|q^L P_e(q)|\longrightarrow 0. \qquad\text{(9)}
```

Indeed, for each $`q`$ and each $`L`$ the real greedy estimate in Section 1 gives $`|P_e(q)|\le16q^{-L}`$. In an interval of radius $`100 q^{-L}`$ about an interior $`q`$, keeping these digits fixed, the derivative is bounded above by a constant and below by $`1/5`$ for large $`L`$. Hence $`P_e`$ has a zero in that interval with room to spare. For each fixed $`0<\epsilon<1`$ there is a subinterval of length $`\gg\epsilon q^{-L}`$ where $`|q'^L P_e(q')|<\epsilon`$, since $`(q'/q)^L\to1`$ uniformly there. By the Lebesgue density theorem the set avoiding all such subintervals for a given $`\epsilon`$ has measure zero. Take a countable sequence of $`\epsilon`$ tending to zero and exclude the countably many exact polynomial roots. This proves (9).

For these bases the supremum of gap lengths in the $`P_m^*`$ with both endpoints at distance at least $`H`$ from the boundary of the corresponding hull tends to zero as $`H\to\infty`$. To see this, suppose the decreasing limit is $`D>0`$. Choose $`h>0`$ with $`R-2h>1`$. Any $`x\in[h,R-h]`$ can be sent by at most $`K`$ real digits to $`|2x-R|\le u`$, with $`K`$ uniform in $`x`$. Indeed choosing the smaller absolute centered value sends $`w=|2x-R|`$ to $`|qw-1|`$, a uniform strict decrease on $`[u,R-2h]`$ if this interval is nonempty.

For a word from (9) let $`r=q^L P_e(q)`$ and take the largest integer $`N`$ with $`q^{N+K}|r|\le D/2`$. Then $`N\to\infty`$. Set $`p=N+K+L+2`$. Choose a gap of length $`g\to D`$ in some $`P_m^*`$ with midpoint $`z`$ so far from both boundaries that $`m>p`$ and a choice of the digits above the last $`p`$ places leaves a normalized remainder in $`[h,R-h]`$. Explicitly these higher sums divided by $`q^p`$ form $`P_{m-p}^*`$ with gaps at most one; the interval $`[z/q^p-R+h,z/q^p-h]`$ is inside its hull when both boundary distances are sufficiently large compared with $`q^p`$. Such gaps exist by the definition of $`D`$.

After $`k\le K`$ centering digits apply Section 3 in the real model with the chosen word. This leaves $`\ell=N+K-k`$ positions. In $`P_\ell^*`$ the two remaining targets are centers of empty open intervals of length $`g`$ (otherwise the original gap was hit). They are both in $`q^\ell[\eta/4,R-\eta/4]`$ and separated by

```math
D/(2q^{K+1})<q^\ell|r|\le D/2 .
```

For all large $`N`$ the intervals overlap, giving an empty interval of length at least $`g+D/(2q^{K+1})`$. It is far from both ends, and the enclosing consecutive pair is also far from both ends since gaps are bounded by one. This contradicts the limiting supremum $`D`$.

In particular, for almost every such $`q`$, given the above $`h,u`$, one can choose a **fixed** $`k`$ so that every $`x\in[h,R-h]`$ admits a real word of exactly $`k`$ digits leaving $`|2x_{\rm end}-R|<u/2`$. Indeed approximate $`q^k x-R/2`$ by a point of $`P_k^*`$ within $`u/4`$; the targets recede uniformly from the ends as $`k\to\infty`$.

## 5. Maximal recurrent integer gaps

For the prescribed $`t`$, take a base satisfying both the lemma of Section 2 and the centering conclusion of Section 4. It suffices to prove completeness of every sufficiently late tail. Fix a start $`J`$ beyond which the terms are positive, strictly increasing and have successive ratios less than two. Let $`S_{J,m}`$ be the subset sums using $`J,\ldots,m`$. All successive gaps are bounded by $`a_J`$: inductively the total through index $`i`$ is at least $`2a_i-a_J`$, since $`a_i<2a_{i-1}`$, so the next translate creates no larger gap. The same bound with the corresponding first term works for every later start.

If the tail is incomplete then a gap of length at least two occurs arbitrarily far from both boundaries of these finite sumsets. Indeed take arbitrarily large missed integers and then $`m`$ large enough to put them deep inside the hull. The integer gap lengths are bounded, so choose the largest $`g\ge2`$ that occurs with both boundary distances arbitrarily large.

Let $`j>J`$ tend to infinity through the scales in (2), and for each choose $`s`$ and its signed word. Use the fixed $`k`$ from Section 4, and put $`p=s+k+2`$. Choose an occurrence of the gap $`g`$ with midpoint $`z`$ so far from both boundaries of $`S_{J,m}`$ that $`m\ge p`$ and the high digits $`p,\ldots,m`$ can be chosen to leave a remainder in $`tq^p[h,R-h]`$. Indeed those high sums have gaps at most $`a_p\le tq^p`$; the target interval of length $`(R-2h)tq^p`$ lies inside their hull when the boundary distances are large compared to $`tq^p`$, since the total of the lower terms is at most $`Rtq^p`$.

Now use **exactly** $`k`$ more digits in positions $`s+2,\ldots,s+k+1`$. The normalized endpoint differs from the real steering endpoint by at most $`k/(tq^{s+2})`$ in the uncentered coordinate, because the total rounding cost on these positions is at most $`k`$. Thus $`|Y|\le u`$ before positions $`s+1,s`$. The two paths of Section 3 use the same higher choices, then the prescribed signed word, and leave **the same unused positions** $`J,\ldots,j-1`$. Their remaining targets are in $`tq^j[\eta/4,R-\eta/4]`$ and differ by exactly one.

Each remaining target is the center of an empty open interval of length $`g`$ in $`S_{J,j-1}`$: any point inside, combined with the digits on that path, would lie in the original gap. As $`g\ge2`$, these intervals overlap to give an empty open interval of length $`g+1`$. Both boundary distances tend to infinity, since $`\max S_{J,j-1}=Rtq^j+O_{q,t,J}(j)`$ and $`j\to\infty`$. The enclosing gap has length at least $`g+1`$ and still recedes from the boundaries by the uniform gap bound. Some such integer length therefore recurs arbitrarily far inside, contradicting the choice of $`g`$.

This proves completeness for every such $`J`$ simultaneously. Every finite deletion leaves one such tail, proving the theorem after a countable exhaustion of the base range by compact intervals. $`\square`$
