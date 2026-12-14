# Geometric floors: prescribed bases, including 3/2

This part of the [geometric floors result](PROOF.md) prescribes the base, not the multiplier. The [other order of quantifiers](FIXED-MULTIPLIER.md) requires a separate proof.

Let $`\kappa=1.543689\ldots`$ solve $`\kappa^3(\kappa-1)=2`$.

**Theorem.** For **every** fixed $`\sqrt2\le q<\kappa`$ and Lebesgue-almost every $`t>0`$, the sequence $`a_i=\lfloor t q^i\rfloor`$ is strongly complete: after every finite deletion all sufficiently large integers are sums of distinct remaining values.

In particular this covers $`q=3/2`$. This is a metric theorem in the multiplier, not a solution of Mahler's problem. At $`\sqrt2`$ the [dyadic-root argument](https://erdosproblems.ai/wiki/research/leads/dyadic_root_floor_completeness) gives more: strong completeness for all multipliers. The finite centering step uses [a small exact-integer checker](check-geometric-centering-fixed-base.py).

The strategy of separated signed digits, path centering and maximal interior gaps comes from the [Davis collection's real-power argument](https://github.com/1337isnot1337/solved-conjectures/blob/d93f38b10e8cad3f7406a54c7878c669cf39a2ae/results/komornik-upper-gaps/sparse-remainders.md). To handle the prescribed base we need a signed **integer** defect of one. We obtain it from stationary floor increments on a compact group. If no power is rational, the jumps are simple. For bases with a rational power the jumps can coincide; a separate argument compares two visits at the same height and changes a late coordinate of the group.

## 1. Digit supply

Work on a compact interval $`0<A\le t\le B`$. For $`s>j`$ consider

```math
D=a_{s+1}-a_s-\sum_{i=1}^{s-j} e_i a_{s-i},\qquad e_i\in\{-1,0,1\}.
```

We use words whose nonzero digits have spacing at least four. For $`L=s-j`$ put

```math
B_i=\sum_{\ell=i+1}^L |e_\ell|q^{i-\ell},\quad
B_*=\frac{q^{-1}}{1-q^{-4}},\quad R=\frac1{q-1}.
```

Thus $`B_i\le B_*`$. We have $`R-B_*>1`$, equivalently $`q^4<q^2+q+2`$, following from $`q^4<q^3+2`$ and $`q^2<q+1`$. We require also

```math
B_0\le B_{\rm in}(q):=
\begin{cases}
q^{-2}/(1-q^{-4})&q\le3/2,\\
q^{-1}/(1-q^{-4})&q>3/2 .
\end{cases} \qquad\text{(1)}
```

For all sufficiently large $`j`$ and all $`s>j`$ we can choose such words with $`|D|\le16B q^j`$. The words can be chosen so that for fixed $`j`$ and any fixed number of initial positions they eventually agree there as $`s\to\infty`$, uniformly in $`t`$, with an infinite signed word $`(e_i^\infty)`$ satisfying

```math
q-1-\sum_{i\ge1}e_i^\infty q^{-i}=0. \qquad\text{(2)}
```

To see this, divide the partial defect after $`i`$ digits by $`tq^{s-i}`$, calling the result $`r`$. The initial value is $`q-1+O(q^{-s}/A)`$ and a digit sends $`r`$ to $`qr-e+O(q^{-j}/A)`$. In the unrounded rule all errors vanish.

At a block boundary write a zero if $`|r|\le c`$, otherwise write $`\mathrm{sgn}(r)`$ followed by three zeros. Initially take $`c=(q+q^{-2})^{-1}`$ and $`M=qc`$. On $`c\le |r|\le M`$ the outer block's normalized output with the incoming sign factored out varies from $`-M`$ to $`q^3(qM-1)<M`$, by $`q^3(q-1)<2`$. Also $`q-1<M<1`$. Increase the invariant bound $`M`$ slightly, still below one, giving strict slack on both branches. Perturb $`c`$ slightly, avoiding every equality $`|r|=c`$ at any block boundary of any finite unrounded word (only countably many values). If $`q\le3/2`$, keep $`c>q-1`$, possible since the initial threshold is decreasing on this interval and exceeds $`1/2`$ at $`3/2`$. This gives $`e_1=0`$ there and proves (1) by the spacing bound.

This construction has fixed slack for the chosen base, so the invariance estimates persist with rounding for large $`j`$. Truncate the final block if needed. All intermediate remainders are bounded by 16, since the incoming magnitude is at most $`1.1`$, $`q<2`$ and an unfinished block has at most three steps with just the first digit nonzero. This gives the claimed integer bound, and boundedness in the unrounded rule gives (2). The threshold choices give the claimed stabilization by induction on any fixed initial segment: its rounding errors tend uniformly to zero.

## 2. The increment process

Set $`c_{-1}=1,c_0=-1,c_i=-e_i^\infty`$ for $`i>0`$, and $`\omega_i=q^{-i}`$ for $`i\ge-1`$. Let $`H`$ be the closure of the real one-parameter subgroup $`u\omega`$ in the countable product of circles, and let $`p`$ have Haar probability measure on $`H`$, coordinates written in $`[0,1)`$. Write $`T_vp=p+v\omega`$ modulo one. Define

```math
F_p(u)=\sum_{i\ge-1} c_i\lfloor p_i+u\omega_i\rfloor.
```

Each coordinate is uniform on the circle. On each bounded $`u`$-interval, almost surely only finitely many terms can contribute, by summability of $`\omega_i`$ and Borel–Cantelli. For fixed $`u`$ the sum converges also in $`L^2`$, by summability of $`\sqrt{\omega_i}`$ in the tail. It has mean $`u\sum c_i\omega_i=0`$ by (2), and

```math
F_p(u+v)=F_p(v)+F_{T_vp}(u).
```

Suppose infinitely many $`c_i`$ are nonzero. We will prove that for **every** positive integer $`K`$ there are fixed rational offsets $`u_\ell`$, $`-K\le\ell\le K`$, with

```math
\mathbb P\big(F_p(u_\ell)=\ell\text{ for every }-K\le\ell\le K\big)>0. \qquad\text{(3)}
```

This suffices because the actual rounded greedy defect is bounded at a fixed bottom scale $`j`$. We give the two cases separately.

### 2.1. No positive power of $`q`$ is rational

Any pair of coordinates has joint Haar measure on the two-torus, since the ratio of their frequencies is irrational. Thus there are almost surely no simultaneous jumps (take a countable union over pairs and integer levels), and every jump has magnitude at most one.

However, the $`L^2`$ norms of $`F_p(v)`$ for positive rational $`v`$ are unbounded. The characters $`e^{2\pi i p_i}`$ for distinct active positions are orthonormal. The character for index $`i`$ is not any integer harmonic of a different coordinate: that would require $`q^n`$ to be an integer for some $`n>0`$, which is impossible here. Testing $`F_p(v)`$ against each of these characters thus gives the absolute Fourier coefficient $`|1-e^{2\pi i v\omega_i}|/(2\pi)`$ from the single corresponding floor. For any finite active list, Bessel's inequality gives the sum of the squares of these coefficients as a lower bound. Its average for $`v\in[0,X]`$ tends as $`X\to\infty`$ to the list length divided by $`2\pi^2`$. The finite sum is continuous in $`v`$, so restricting to positive rational $`v`$ still gives unbounded lower bounds.

For every integer $`K>0`$ there must then be a positive rational $`v`$ with $`F_p(v)>2K+2`$ on a set of positive measure. Otherwise

```math
V(p)=\sup_{u\in\mathbb Q,\ u\ge0}F_p(u)
```

would be bounded between 0 and $`2K+2`$ almost surely. For each positive rational $`v`$, the cocycle identity gives $`V(p)\ge F_p(v)+V(T_vp)`$. By invariance of Haar measure and the zero mean, equality holds almost surely, contradicting the unbounded $`L^2`$ norms.

By the jump bound, on this positive-measure event the path visits every integer from 0 to $`2K`$ at some rational times in $`[0,v]`$. Indeed it is locally a step function with finitely many jumps and no jump at a fixed rational time almost surely. By countability one can fix rational times $`w_0,\ldots,w_{2K}`$ for which these visits occur simultaneously on a set of positive measure. Translate the phases by $`T_{w_K}`$. With $`u_\ell=w_{\ell+K}-w_K`$ this gives (3).

### 2.2. Some power of $`q`$ is rational

Let $`h`$ be least with $`q^h=P/Q`$ rational, in lowest terms, $`P>Q\ge1`$. We will show that for every $`m\ge1`$, with positive probability the range of $`F_p`$ at rational times contains $`m`$ consecutive integers somewhere. This implies (3): take $`m=2K+1`$, fix the initial height and a witnessing list of rational times on a positive-measure event by countability, and shift the time origin to the visit to the middle height using Haar invariance.

**The phase group.** The degree of $`q`$ is $`h`$: if it is $`d\le h`$, then $`|\mathrm{Norm}(q)|^h=q^{hd}`$, so $`q^d\in\mathbb Q`$. Thus frequencies in different residue classes of indices modulo $`h`$ have rationally independent representatives. Within each residue class the phases satisfy

```math
Pp_{i+h}=Qp_i\pmod 1.
```

These are the only constraints. In a finite initial list within a class, vectors of successive multiples $`w(1,Q/P,\ldots,(Q/P)^l)`$ modulo one give every compatible list: after fixing through position $`l-1`$, adding multiples of $`P^{l-1}`$ to $`w`$ realizes all $`P`$ next choices by coprimality. For several classes together, the initial frequencies divided by their respective periods $`P^l`$ are rationally independent, so the real flow is dense in the product of those finite projections by Kronecker's theorem. This verifies the description on every finite projection.

In particular, for $`k=i+hd`$ with $`d>0`$, given $`p_i`$ the coordinate $`p_k`$ is uniform on $`P^d`$ equally spaced points. This follows also from the Haar projection onto the pair, which is the uniform measure on $`(w,(Q/P)^d w)`$ modulo one with $`w`$ uniform on $`[0,P^d]`$. Coordinates in different classes are independent. For each positive index $`i`$ we may translate by the following element of $`H`$:

```math
(\sigma_i)_k=
\begin{cases}
q^{i-k}/P& k\ge i,\ k\equiv i\pmod h,\\
0&\text{otherwise}.
\end{cases}
```

Call a position active if $`c_i\ne0`$. For active positive $`i`$, define

```math
X_i(p)=\mathbf1_{\{p_i\ge1-1/P\}},\qquad
J_i(p)=\sum_{k\ge i} c_k\lfloor p_k+(\sigma_i)_k\rfloor.
```

The sum is almost surely finite. Directly subtracting the floors gives

```math
F_{p+\sigma_i}(v)-F_p(v)=J_i(T_vp)-J_i(p). \qquad\text{(4)}
```

The identities used here hold for almost every anchor simultaneously on compact time intervals, since the total lengths of the possible tail crossing sets are summable, also after any of these countably many translations.

Call $`i`$ blocked at $`p`$ if any active $`k>i`$ in the same class has $`p_k\ge1-q^{i-k}/P`$. Otherwise $`J_i(p)=c_iX_i(p)`$. Since active positive indices are at least four apart,

```math
\mathbb P(i\text{ blocked})\le\frac{1}{P(q^4-1)}\le\frac1{3P}.
```

For any sequence of distinct active positive indices $`i_1<i_2<\cdots`$, the probability that more than $`2n/(5P)`$ among the first $`n`$ are blocked tends to zero. Here is a concentration proof. Bound the number blocked by the sum of all the individual crossing indicators, grouped by offset $`k-i=\ell>0`$. For fixed $`\ell`$, the summands use distinct coordinates; the variance of their sum is $`O(n)`$ because two interval indicators at distance $`hd`$ have covariance at most $`P^{-d}`$ in magnitude by the conditional distribution above, and all other covariances vanish. Thus for any fixed truncation in $`\ell`$, the sum divided by $`n`$ differs from its mean by $`o(1)`$ in probability. Its mean is at most $`1/(3P)`$, while the expected omitted sum divided by $`n`$ is at most $`P^{-1}\sum_{\ell>\ell_0}q^{-\ell}`$ for cutoff $`\ell_0`$. Apply Markov's inequality and then let $`\ell_0\to\infty`$.

**A bound on time spent near one bit string.** Choose $`i_1<i_2<\cdots`$ by starting sufficiently far out in the active positions and taking every $`D`$-th active position thereafter, where the integer $`D`$ is a sufficiently large constant. Let $`L_j=q^{i_j}`$, so successive ratios are at least $`q^D`$. For any anchor $`p`$ and binary string $`\xi`$ of length $`n`$, at most $`L_n \gamma^n`$ time in $`[0,L_n]`$ satisfies

```math
\#\{j\le n:X_{i_j}(T_vp)\ne\xi_j\}\le\frac{4n}{5P}, \qquad\text{(5)}
```

for some $`\gamma<1`$ independent of $`n,p,\xi`$.

Indeed set $`W_j(v)=\exp(-\lambda\mathbf1_{\{X_{i_j}(T_vp)\ne\xi_j\}})`$ with $`\lambda>0`$. It is periodic of period $`L_j`$, with mean at most $`a_\lambda=1-(1-e^{-\lambda})/P`$ since $`P\ge2`$. The integral of $`\prod_{j\le r}W_j`$ over **any** interval of length $`L_r`$ is at most $`L_r(a_\lambda+3q^{-D})^r`$. For the induction, split the interval into at most three pieces of constancy of $`W_r`$; cover each piece by intervals of length $`L_{r-1}`$, with excess length at most $`L_{r-1}`$ per piece. The base case uses the mean directly. Thus (5) holds with

```math
\gamma=e^{4\lambda/(5P)}(a_\lambda+3q^{-D})<1
```

by first taking $`\lambda>0`$ small (the derivative without the error term is negative at zero) and then taking $`D`$ large.

**Extending the range by one.** The induction starts with the height zero. Suppose the range contains $`m`$ consecutive integers with positive probability. By shifting the time origin to the bottom height as above, there are a finite $`W>0`$ and a set $`A_0`$ of Haar measure $`\tau>0`$ on which the path visits all of $`0,\ldots,m-1`$ at rational offsets in $`[-W,W]`$. We can arrange, on a subset of measure at least $`3\tau/4`$, that all these visits are preserved by every translation $`\sigma_i`$ for $`i`$ sufficiently large. Indeed the probability that $`F_p`$ or $`F_{p+\sigma_i}`$ uses any coordinate $`k\ge i`$ on this window is at most $`4W\sum_{k\ge i}q^{-k}`$; summing over all $`i`$ beyond a cutoff gives a vanishing bound. Earlier coordinates are unchanged.

Start the chosen index subsequence beyond that cutoff. Intersect this subset with the event of at most $`2n/(5P)`$ blocked selected positions, obtaining $`G_n`$ of measure at least $`\tau/2`$ for all large $`n`$. By stationarity the expected time for which $`T_vp\in G_n`$ in $`[0,L_n]`$ is at least $`\tau L_n/2`$. Consequently a set of anchors of measure bounded away from zero spends at least $`\tau L_n/4`$ time there.

We may retain positive measure and also require that $`F_p`$ takes only $`O(n)`$ distinct heights in this window. In fact there are $`O(n)`$ active indices through $`i_n`$ because we took every $`D`$-th one. Replacing their floors by the linear increments $`v q^{-i}`$ costs at most one per index; by (2) their combined linear part has magnitude at most $`L_n\sum_{k>i_n}q^{-k}=1/(q-1)`$. The expected number of jumps in the omitted coordinates, counted with multiplicity on the whole window, is at most the same constant. With probability tending to one there are at most $`n`$ such jumps.

At one of these anchors consider the visits $`T_vp\in G_n`$, grouped by the integer height $`F_p(v)`$. There must be two visits at the same height whose bit strings differ in more than $`4n/(5P)`$ places. Otherwise, taking one representative string per nonempty height, (5) bounds all visiting time by $`O(n)L_n\gamma^n`$, impossible for large $`n`$. Among the differences there is an $`i=i_j`$ unblocked at both visits. Hence the two values of $`J_i`$ there differ by exactly one in absolute value. By (4) the two corresponding heights for $`p+\sigma_i`$ differ by one. Each still starts a translated copy of the $`m`$ consecutive heights, by stability and the identity $`T_v(p+\sigma_i)=T_vp+\sigma_i`$. Thus the translated path attains $`m+1`$ consecutive heights. Real visit times cause no problem: on every bounded window these paths are almost surely right-continuous step functions with finitely many jumps and all attained values recur at rational times. There were positive-measure many anchors and only finitely many possible translations, each preserving Haar measure, so the event for $`m+1`$ has positive measure. This proves (3) and completes the rational-power case.

## 3. Transfer to actual floors

Fix $`j`$ sufficiently large. We show for almost every $`t\in[A,B]`$ that at arbitrarily large $`s`$ some admissible word has $`D=1`$. Suppose a measurable positive-length set $`E`$ has no such word for any $`s\ge S`$. For every fixed finite list of indices, the phases $`\{t q^{s-i}\}`$, with $`t`$ uniform on $`E`$, converge in law to the corresponding Haar projection on $`H`$. Indeed a Fourier character with frequency $`\sum k_i\omega_i\ne0`$ has integral tending to zero by the Riemann–Lebesgue lemma at frequency $`q^s\sum k_i\omega_i`$, and a character of zero frequency is identically one.

If only finitely many $`c_i`$ are nonzero, use this finite word padded with zeros. Its defect equals $`-\sum c_i\{tq^{s-i}\}`$ by (2). On the finite projection of $`H`$, this expression equals one on a nonempty relatively open set: take phases from $`w\omega`$ with $`1/q<w<1`$, when only the top real term has floor one. No coordinate is on a boundary there and the expression is integer-valued by (2) and continuity of the character on the group. Equidistribution contradicts the choice of $`E`$.

Otherwise take $`K>16B q^j+2`$ integral and the fixed shifts in (3). At each $`t\in E`$ take the rounded greedy word at scale $`s`$ and keep it fixed under the shifts $`t\mapsto t+u_\ell/q^s`$. The change of $`D`$ for each shift is exactly the corresponding finite increment sum with phases $`\{tq^{s-i}\}`$ and coefficients from that word. The vector of these changes converges in law to $`(F_p(u_\ell))_\ell`$: on every fixed prefix this follows from coefficient stabilization and phase convergence, since each floor discontinuity has Haar measure zero. Beyond a fixed prefix $`M`$, the chance of any change at any of the finitely many offsets is $`O_{E,q,A,B,K,\mathbf u}(\sum_{i>M} q^{-i})`$ uniformly in $`s`$. Indeed for $`i\le s-j`$ a change requires $`\|t q^{s-i}\|\le\max_\ell|u_\ell|q^{-i}`$, and the length bound follows by counting integer cells on $`[A,B]`$ since $`q^{s-i}\ge1`$. The limiting process has the same tail estimate. This proves the convergence, including the probability of the exact integer vector in (3), by using half-unit neighborhoods.

Thus a positive fraction of $`E`$ for all large $`s`$ has **all** the indicated changes simultaneously. The offset with $`\ell=1-D`$ produces a unit defect and hence leaves $`E`$. The word need not be greedy for the shifted multiplier: only the spacing and (1) are imposed on the word witnessing a unit defect. But each of finitely many translations $`u_\ell/q^s\to0`$ carries only a vanishing fraction of $`E`$ outside $`E`$, by $`L^1`$ continuity of translations. This is a contradiction. Taking the countable union over $`S`$ and $`j`$ proves the assertion.

## 4. A finite, exact centering check

Here is the finite assertion we need. For $`1.414\le q\le 1.544`$, using the bound $`B_{\rm in}`$ of (1), put

```math
U(q)=\frac{R-B_{\rm in}(q)}{q^2}.
```

There is an integer $`k\le15`$ depending on $`q`$ such that for every $`|Y|\le1+10^{-4}`$ one can apply **exactly** $`k`$ moves $`Y\mapsto qY\pm1`$ to end with absolute value at most $`U(q)-10^{-4}`$.

The linked Python checker proves this by exhaustive rational interval covers. To specify the proof completely, let $`D_0=10^{12}`$. Start with $`[1.414,1.5]`$ and $`[1.5,1.544]`$ and use the respective formulas for $`B_{\rm in}`$ (at the joining point we need only the first test). For interval $`[l/D_0,h/D_0]`$ bound $`D_0R`$ from below at its right endpoint by rounding down, and $`D_0B_{\rm in}`$ from above at its left endpoint by rounding the closed-form expression up. Both functions decrease. Divide their difference by $`(h/D_0)^2`$, round down and subtract $`D_0/10000`$, obtaining an integer radius $`\rho\le D_0(U(q)-10^{-4})`$ if positive.

For $`i=0,1,\ldots`$ start at $`a_0=b_0=D_0`$ and use

```math
a_{i+1}=\lfloor a_i l/D_0\rfloor,\qquad
b_{i+1}=\lceil b_i h/D_0\rceil .
```

Thus $`a_i\le D_0 q^i\le b_i`$. For each length $`k`$, enumerate all $`2^k`$ lower endpoints $`v`$ of the signed sums of $`D_0q^i`$, $`0\le i<k`$, using $`a_i`$ for a plus and $`-b_i`$ for a minus. Their upper endpoints are $`v+W`$ for $`W=\sum_{i<k}(b_i-a_i)`$. Check whether

```math
\bigcup_v[v+W-\rho,v+\rho]\ \supset\
[0,\lceil (1+10^{-4}) b_k\rceil].
```

The intervals are sorted by left endpoint, so extending the rightmost covered point from zero is exact. This test, together with symmetry, ensures that every $`D_0q^kY`$ in question lies within $`\rho`$ of a signed sum for the actual base, which is exactly the required steering. If no length through 15 certifies a whole interval, bisect the integer endpoint range at $`\lfloor(l+h)/2\rfloor`$, checking both closed children. A width-one interval failing would raise an error. Early termination when $`W\ge2\rho`$ only triggers subdivision. No real base is sampled or omitted.

Replay with Python 3, no dependencies:

```text
python3 -I -B check-geometric-centering-fixed-base.py
verified intervals: 296
intervals by (d,k): [((1, 8), 5), ((1, 9), 56), ((1, 10), 5), ((1, 11), 165), ((1, 12), 36), ((1, 13), 5), ((2, 3), 4), ((2, 6), 20)]
shortest width in units of 10^-12: 42968750
```

In this output the checker's $`d=2`$ labels the lower subinterval formula in (1), $`d=1`$ the upper one; the actual spacing is always at least four.

## 5. Ruling out persistent integer gaps

Fix a multiplier satisfying Section 3 and a tail start $`J`$ from which all $`a_i`$ are positive, strictly increasing and have successive ratios below two. Write $`S_{J,m}`$ for the subset sums at positions $`J,\ldots,m`$. Their gaps are bounded by $`a_J`$: the total through index $`i`$ is at least $`2a_i-a_J`$ by induction, so adjoining a translate by the next term creates no larger gap. The same holds for every later tail with its corresponding first term.

If this tail is incomplete then choose the largest $`g\ge2`$ that occurs as a gap arbitrarily far from both boundaries of these finite sumsets. Such an integer exists by taking arbitrarily large missed integers in sufficiently long prefixes, using the gap bound.

Take $`j>J`$ tending to infinity and $`s>j`$ with a unit defect word as in Section 3. Let $`k`$ be given by Section 4, and put $`p=s+k+2`$. Take an occurrence of $`g`$ with midpoint $`z`$ so deep inside $`S_{J,m}`$ that $`m\ge p`$ and the high positions $`p,\ldots,m`$ admit a choice leaving

```math
Y=2(z-\text{chosen sum})/(tq^p)-R,\qquad |Y|\le 1+10^{-4}.
```

Indeed their gap bound is $`a_p\le tq^p`$ while the permitted interval for their sum has length $`(1+10^{-4})tq^p`$ and lies in their hull for sufficiently large boundary distances compared to $`tq^p`$.

When the remaining highest digit is at index $`i`$, normalize the remaining target by $`tq^{i+1}`$ and center it by doubling and subtracting $`R`$. A digit sends this centered coordinate to $`qY\pm1`$ up to an error at most $`2/(tq^i)`$. Apply the centering choice of length $`k`$ on indices $`s+2,\ldots,s+k+1`$. Its final rounding error is at most $`2k/(tq^{s+2})`$, giving $`|Y|\le U(q)-10^{-4}/2`$ for all large $`j`$.

Take two paths using $`10`$ and $`01`$ respectively on $`s+1,s`$, and then digit differences $`-e_i`$ on positions $`s-i`$. At $`e_i=0`$ the two digits can still be chosen equal to either zero or one. Denote by $`Y_i`$ the mean of their centered coordinates after the initial two digits and $`i`$ further digits. Then $`Y_0=q^2Y+O(1/(tq^j))`$. Choose a small $`\eta>0`$ with $`R-B_*>1+\eta`$ and $`\eta<q^2\cdot10^{-4}/4`$. We can maintain

```math
|Y_i|\le R-\eta-B_i.
```

This holds initially by (1). Since $`qB_{i-1}=|e_i|+B_i`$, at a nonzero digit the ideal update $`qY_{i-1}`$ has magnitude at most $`R-q\eta-B_i`$. At a zero choose the smaller ideal absolute value among $`qY_{i-1}\pm1`$, bounded by $`\max(1,R-q\eta-B_i)`$. In both cases the slack absorbs the $`O(1/(tq^j))`$ rounding error uniformly for large $`j`$.

At the end $`B_L=0`$. By the unit defect the two remaining ordinary targets differ by one, so both lie in $`tq^j[\eta/4,R-\eta/4]`$ for all large $`j`$. Their common unused positions are $`J,\ldots,j-1`$. Each target centers an open interval of length $`g`$ missing $`S_{J,j-1}`$, or else the original gap was hit. The intervals overlap, producing a gap of at least $`g+1`$. It recedes from both boundaries because $`\max S_{J,j-1}=Rtq^j+O_{q,t,J}(j)`$ and all gaps are bounded. Some such larger integer length must recur, a contradiction.

Thus every sufficiently late tail is complete, proving the theorem on taking a countable exhaustion of the multiplier range. $`\square`$
