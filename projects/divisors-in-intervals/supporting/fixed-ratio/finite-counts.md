# Part II. Fixed-ratio divisor counts and the central transition

> **Verification campaign (2026-12):** VERIFIED — [report](../../../../review/reports/r214.md)

This is the finite-sample part of [Exact multiplicities of divisors in fixed-ratio intervals](../../p11d-fixed-ratio.md), cited below as Part I.

For $`x,y>1`$, $`w>0`$, let $`H_r(x,y,e^w y)`$ be the number of integers $`n\le x`$ with exactly $`r`$ divisors in $`(y,e^w y]`$. The subscript $`+`$ means at least one. Put

```math
b=\log2,\quad\eta=1-(1+\log b)/b,\quad
\log_{(2)}t=(\log t)/b,\quad g(T)=(\log T)^{-\eta}(\log\log T)^{-3/2},
```

```math
T=\min(y,x/y),\qquad \beta=\frac{\log y}{\log x},\qquad
\sigma=\log(x/y^2),\qquad t=\log_{(2)}\log T\bmod1.
```

**Theorem.** Fix $`w>0`$. For $`\alpha=+`$ and for each fixed integer $`\alpha=r\ge1`$, there exist continuous functions $`A_\alpha`$ on $`[0,1]\times\mathbb R/\mathbb Z`$ and $`B_\alpha`$ on $`[-\infty,\infty]\times\mathbb R/\mathbb Z`$, with $`B_\alpha(\pm\infty,t)=0`$, such that

```math
\boxed{\displaystyle
\frac{H_\alpha(x,y,e^w y)}{x g(T)}
=A_\alpha(\beta,t)+B_\alpha(\sigma,t)+o(1)
\qquad (T\to\infty).
}
\qquad\text{(1)}
```

The error is uniform, with no further relation between $`x`$ and $`y`$. The values $`A_\alpha(\beta,t)`$ and $`A_\alpha(1/2,t)+B_\alpha(\sigma,t)`$ are all strictly positive. In particular

```math
H_r(x,y,e^w y)\asymp_{r,w} H_+(x,y,e^w y)\asymp_w x g(T).
\qquad\text{(2)}
```

Moreover $`B_+(\sigma,t)<0`$ at every finite $`\sigma`$ and every phase. The functions are given below by expectations. The endpoint values $`A_\alpha(0,t)=A_\alpha(1,t)`$ are the natural-density profiles from Part I. In the limiting laws the central correction comes from counting both members of complementary divisor pairs when the two recentered windows are at bounded log distance. We do not assert that any phase dependence is nonconstant.

**Scope and credit.** We address the **fixed** ratio $`z/y=e^w`$ throughout, including $`yz`$ near or above $`x`$, not the full varying-width problems. [K. Ford, Annals of Mathematics 168 (2008), 367–433](https://arxiv.org/pdf/math/0401223), Corollary 2, gives (2) for $`H_+`$, and Theorems 4–5 treat exact multiplicities under restrictions including $`yz\le x^{1-c}`$. Compare his questions §1.6(i),(iii), p. 380.

[Green–Sawhney, Oberwolfach Report 51/2025, pp. 2725–2727](https://publications.mfo.de/bitstream/handle/mfo/4400/OWR_2025_51.pdf?sequence=1#page=25) already announced the periodic multiplication-table asymptotic and a closely analogous result for integers up to $`x`$ with a divisor in $`[\sqrt x/2,\sqrt x]`$. That finite central **hit** problem is not claimed as new. The tilted Poisson walk, two end measures and periodic kernel also feature in their work. See [Green–Sawhney, *The proportion of permutations fixing a k-set*](https://arxiv.org/abs/2604.28116), which treats the permutation model and cites forthcoming integer work. The focus here is the exact multiplicity laws at all fixed ratios and their uniform transition, including the coalescing and separated complementary targets.

The precise overlap with the announced central hit occurs at $`w=\log 2`$, $`y=\sqrt{x}/2`$, hence $`\sigma=\log 4`$. Changing either endpoint convention there costs $`O(\sqrt{x})`$, negligible on the stated scale. For earlier **order bounds** with growing dyadic multiplicity see [Ford–Gabdullin–Pratt, Theorem 1.1](https://arxiv.org/pdf/2611.15534#page=1). Equation (1) here is for each **fixed** multiplicity, not a uniform estimate for growing $`r`$.

## 1. Finite sampling in the central range

First take $`\beta\in[\epsilon,1-\epsilon]`$ for fixed $`0<\epsilon<1/2`$. Put $`X=\log x`$ and choose an integer $`J`$ with $`\theta_J=X/2^J\in[1/4,1/2]`$. Use the model of Part I, §1. Before centering the counts, the sampled integer $`n`$ has independent geometric valuations at primes through $`Y=\exp(2^J)`$. It also contains the independent prime powers from the higher-order Poisson variables of $`B`$ at $`p>Y`$. Thus for **each** integer $`1\le n\le x`$ the probability of sampling it is precisely $`P_J/n`$, where

```math
P_J=\prod_{p\le Y}(1-1/p)\exp\left(-\sum_{p>Y,\ h\ge2}\frac1{hp^h}\right).
```

Indeed the first product includes every prime of $`n`$, and for the higher powers beyond $`Y`$ we require absence. Put

```math
c_J=(2^J P_J)^{-1}\to e^\gamma,\qquad u=X-\log n,\qquad
V=2^J e^{-u}1_{\{u\ge0\}},
```

using Mertens' product theorem. The weighted mass $`c_J V P_J/n`$ equals $`1/x`$ for every $`n\le x`$. Change shell counts to independent $`\mathrm{Pois}(1)`$ as in Part I, with $`S_j=K_j-j`$, $`M_J=\max_{0\le j\le J}S_j`$ and $`W_J`$ as there. For the required count event $`E_\alpha`$ we have

```math
\frac{H_\alpha(x,y,e^w y)}x
=c_J\,2^{-\eta J}\mathbb E[b^{S_J}W_J V1_{E_\alpha}].
\qquad\text{(3)}
```

## 2. Uniform tails with the total equation

The bound needed in place of Part I (6) is, for integer $`v\ge0`$,

```math
J^{3/2}\mathbb E[b^{S_J}W_J V1_{E_+};
  M_J=m,\ S_J=s,\ v\le u<v+1]
\ll_{\epsilon,w} (v+1)e^{-v/2}(m+1)(m-s+1)b^m(2b)^{s-m}.
\qquad\text{(4)}
```

The bound is summable over $`m\ge0,s\le m,v\ge0`$.

Fix counts with $`S_J=s`$ and $`S_h=m=M_J`$, and fix $`B`$. Use

```math
T_h=1+\log B+\sum_{i\le h}2^{i-h} Z_i,\qquad
U=\sum_{i\le J}2^{(i-J)/2}Z_i.
```

A selection of labels with log sum at least $`\epsilon X/4`$ has largest selected shell $`i`$ satisfying $`2^{J-i}\ll_\epsilon(1+U)^2`$, by bounding the sum by $`2^{(i+J)/2}U`$. We claim that the conditional expectation of $`V1_{E_+}1_{\{v\le u<v+1\}}`$ is

```math
\ll_{\epsilon,w}(v+1)e^{-v/2}(1+U)^4(1+\log B)T_h\,2^{s-m}.
\qquad\text{(5)}
```

All bounds are uniform for large $`J`$.

* If $`v\ge\epsilon X/8`$ use $`V\le 2^J e^{-v}`$ on the strip and $`2^{s-m}\ge2^{-J}`$, with $`X\ge2^{J-2}`$. If $`\log B>\epsilon X/4`$ the same trivial bound suffices since $`(1+\log B)T_h\gg_\epsilon 2^{2J}`$.
* Otherwise the total label sum is at least $`X/2`$. Its largest shell supplies a pivot: given the others its log must lie in a unit interval, of probability $`O(2^{-J}(1+U)^2)`$ by Part I (2). This suffices if $`2^hT_h>\epsilon X/4`$, since $`2^{s-m}\ge2^{h-J}`$.
* It remains that $`2^hT_h\le\epsilon X/4`$. On a hit, both the divisor and its complement have log at least $`\epsilon X-v-1-w`$, so each side uses labels above $`h`$ of combined log at least $`\epsilon X/4`$. There are $`2^{K_J-K_h}`$ partitions of the high labels into two ordered selections. For each, take one largest-shell pivot on each side. The divisor-side pivot is restricted to a log interval of length at most $`w+2^hT_h`$ independently of the other pivot. Once it is fixed, the total equation restricts the second pivot to a unit interval. Thus the probability is

```math
\ll_{\epsilon,w} 2^{-2J}(1+U)^4(1+2^hT_h)
```

per partition. Sum over the partitions, multiply by $`2^J e^{-v}`$ and use $`2^{K_J-K_h+h-J}=2^{s-m}`$. This proves (5), including if the sampled primes have repetitions, since every representation is covered by a partition of labels and a split of the low part.

Apply the weighted walk argument in Part I, §3, to (5). Indeed

```math
W_J(1+U)^4(1+\log B)T_h
\ll(1+\log B)^2\exp\left(\sum_i a_i Z_i\right)
```

with $`a_i=|\log(\mu_i/b)|+4\cdot2^{(i-J)/2}+2^{i-h}1_{\{i\le h\}}`$ of bounded sum. The same Poisson additions and split at $`h`$ give the factor $`(m+1)(m-s+1)J^{-3/2}`$ after summing over $`h`$, and $`B`$ has the required moments. This proves (4).

We may therefore condition on one fixed $`\mathcal B_J(m,s)=\{M_J\le m,S_J=s\}`$ and work first with $`0\le u\le A`$ for fixed $`A`$. To control errors even **without** $`E_+`$, the single total pivot just used shows

```math
\mathbb E[V1_{\{0\le u\le A\}}\mid (Z_i),B]\ll_A(1+U)^2(1+\log B).
\qquad\text{(6)}
```

If $`\log B>X/8`$ use $`2^J\ll1+\log B`$, otherwise the labels must supply at least $`X/2`$. By Part I (8) and the moments of $`\log B`$, the right side, also multiplied by $`W_J`$, has bounded second moment under the fixed bridge conditioning. In particular we can use the restrictions $`G_{J,C}`$ from Part I (10) and then remove them, and approximate $`W_J`$ by its fixed bottom prefixes. These statements use (6) for events and errors measurable in the counts and $`B`$.

## 3. Orienting complementary pairs and keeping both marks

Fix the bridge and $`G_{J,C}`$. Use the slowly growing cutoff $`D=D(J)`$, the low integer $`A_D`$, $`k=K_J-K_D`$, $`R_D=\tau(A_D)/2^{K_D}`$, and the end coupling from Part I, §4. Label the $`k`$ high locations $`x_t=2^{-J}\log p_t`$ in increasing depth $`\ell(t)`$, with sampling order at ties. There is a first high label for large $`J`$, and $`\ell(1)\le m-s`$: if the top $`l`$ shells are empty, $`S_{J-l}=s+l\le m`$.

After weighting by $`V1_{\{0\le u\le A\}}`$, the mass of configurations in this restriction with a repeated high prime is still $`o(1)`$ under the bridge conditioning. For a repetition not involving the first label, integrate that label against the unit-scale total constraint of width $`A`$, at cost $`O_{A,m,s}(1)`$ including $`2^J`$, by its bounded depth. The remaining repetition probability is

```math
\ll_C\sum_{i>D}(1+i)^2\exp(-2^{i-1})=o(1)
```

by Part I (10) and the maximum prime atom. A repetition involving the first label costs $`O_{C,m,s}(\exp(-c_{m,s}2^J))`$ before weighting, harmless even times $`2^J`$. No high prime divides $`A_D`$ for large $`J`$ on $`B\le C`$. The weight $`W_J`$ is bounded on this restriction by (2) of Part I and $`Z_i\le C+i`$.

Thus up to negligible weighted mass the first high prime divides $`n`$ exactly once. Of the two members of each complementary divisor pair, choose the one that omits this prime. It consists of a subset of labels $`2,\ldots,k`$ and any low divisor $`d\mid A_D`$. The other member necessarily contains the first prime. This is a bijective orientation and no square diagonal occurs on these configurations. For a high subset with log sum $`z`$ in **unscaled** coordinates, write $`v=z-\log y`$. The number of counted divisors from this subset together with its complementary high subset is

```math
C_D(v;\sigma-u)=
\sum_{d\mid A_D}\left(
1_{\{0<v+\log d\le w\}}+
1_{\{0<\sigma-u-v-\log d\le w\}}
\right).
\qquad\text{(7)}
```

Indeed the second term is the test for the complementary divisor, using $`\log n=X-u`$. Both terms must be counted when both hold. Use the resulting sum over all oriented high subsets as a surrogate also on repetitions when computing moments; the preceding estimate transfers probabilities back to the genuine count.

Take any sequence with $`\beta\to\beta_0\in(0,1)`$, $`\sigma\to\sigma_0`$ in the extended real line and $`\theta_J\to\theta`$. There are two cases.

* **Coalescing targets, $`\sigma_0`$ finite.** Here $`\beta_0=1/2`$. For real $`a`$, let $`\ell_j^{[a]}`$ be the limit of $`|\{v:C_D(v;a)=j\}|/\tau(A_D)`$ on the infinite bottom sequence for $`j\ge1`$, and similarly define $`\ell_{\ge j}^{[a]}`$. To see existence take the normalized integral of $`\min(C_D(v;a),j)`$ first. After the final repeated prime or coincidence with $`B`$, a new prime adds a translate to $`C_D`$ and doubles the normalizer, so this capped integral decreases. It lies in $`[0,2w]`$ and is 2-Lipschitz in $`a`$ by shifting the second interval for each divisor. Thus convergence is uniform on compact $`a`$-sets. Take finite differences in $`j`$ as in Part I (12), obtaining precisely the stated limits, with $`\ell_{\ge j}^{[a]}\le2w/j`$. The end coupling transfers the convergence in probability with $`a=\sigma-u`$ to those limits at $`a=\sigma_0-u`$, uniformly for $`0\le u\le A`$.
* **Separated targets, $`|\sigma|\to\infty`$.** Take $`D`$ slowly enough that $`(D+1)2^D=o(|\sigma|)`$ as well. Then on the restrictions the supports of the two counts in (7) are disjoint for $`0\le u\le A`$, since $`\log A_D\ll_C(D+1)2^D`$. Label the marks by side in addition to multiplicity. For either side the normalized lengths for multiplicities $`j,\ge j`$ converge to the single-window lengths $`\ell_j,\ell_{\ge j}`$ of Part I (12); translation and endpoint convention do not affect these lengths. This applies even if $`\beta_0=1/2`$.

For any fixed $`r`$, use the finitely many marks $`1,\ldots,r,>r`$ (and sides when separated). They are disjoint offset sets, each a union of $`O(\tau(A_D))`$ intervals or singletons. On (10) of Part I the first side has offsets $`O_{C,w}((D+1)2^D)`$, and the second the same bound about $`\sigma-u`$. Thus the corresponding targets for the normalized log sum $`2^{-J} z`$ tend uniformly to $`\beta_0\theta`$ and $`(1-\beta_0)\theta`$, or to $`\theta/2`$ in the coalescing case.

## 4. The pinned top law

Fix any sequence $`\theta_J\to\theta\in[1/4,1/2]`$. We first name two finite measures and check the comparison used in §6.

Recall from Part I (4)–(5) that the bridge with ceiling $`m`$ and endpoint $`s`$ has limiting end law which factors into independent bottom and top laws. Define finite measures $`\mathcal L_m`$ and $`\mathcal T_l`$, $`m,l\ge0`$, by multiplying the bottom law by $`U_m`$ and the top law for $`l=m-s`$ by $`l+1`$. The bottom includes $`B`$ and all bottom primes, the top its scaled locations. The full end law times $`\kappa(m-s,m)`$ is thus

```math
\frac1{\sqrt{2\pi}}\mathcal L_m\otimes\mathcal T_{m-s}.
```

Both families are increasing as measures. Indeed on a finite bottom prefix with centered count sum $`A`$, its density relative to the independent mean-one Poisson counts and the usual conditional data is $`U_{m-A}`$ times the indicator of staying below or at $`m`$. The sequence $`U_d`$ is nondecreasing: $`q_n(a+1,d+1)\ge q_n(a,d)`$, so $`(a+2)U_{d+1}\ge(a+1)U_d`$ by Part I (4), and then let the integer $`a\to\infty`$. The top prefix with centered count sum $`C`$ has density $`l+1+C`$ times the indicator that all top prefix sums are at least $`-l`$. Monotonicity on cylinder events extends to the generated sigma algebra by the monotone class theorem.

For $`\mathcal T_l`$, conditional on its counts, use the independent locations with densities $`1/(bx)`$ on their dyadic shells as in Part I (9). Define $`\mathcal T_l^\theta`$ by integrating all locations except the first as usual, setting

```math
x_1=\theta-\sum_{t\ge2}x_t
```

and weighting by $`1/(bx_1)`$ if this lies in its shell, zero otherwise. This is finite since $`\ell(1)\le l`$. We retain the full mass factor $`l+1`$ from $`\mathcal T_l`$; we do not normalize the conditional density of the total. The pinning is also the limit of restricting the total to a shrinking interval around $`\theta`$ and dividing by its length, against bounded continuous tests of the summable location sequence with its $`\ell^1`$ topology. Indeed substitute for the first location, use the bound on its density, and note that the sum of the other locations has no atoms, conditionally on the counts. There are infinitely many top locations by the end barrier.

With fair independent bits define

```math
f^\circ_\theta(\lambda)=\lim_{h\downarrow0}\frac1{2h}\Pr_\xi
\left(\left|\sum_{t\ge2}\xi_t x_t-\lambda\theta\right|\le h\right)
\quad(0<\lambda<1)
\qquad\text{(8)}
```

in probability for the finite pinned measure. The density with **all** bits allowed at that target is

```math
f_\theta(\lambda)=
\tfrac12\big(f^\circ_\theta(\lambda)+f^\circ_\theta(1-\lambda)\big),
```

since taking complements around the pinned total $`\theta`$ interchanges the two possible first-bit values.

Here are the moment details for (8). On the count restrictions of Part I (10), use $`a`$ independent bit rows and add the total row of ones. The first column is $`(1,0,\ldots,0)^t`$. After it, the remaining pivots are precisely those increasing the rank on the $`a`$ bit rows alone. Full rank occurs almost surely. At rank $`a+1`$ solve for these $`a+1`$ pivot locations, with the total fixed at $`\theta`$ and row targets in the intervals of (8). The weight is

```math
\frac1{|\det P|}\prod_{t\text{ pivot}}
  \frac{1_{\{x_t\text{ in its shell}\}}}{b x_t},
\qquad\text{(9)}
```

where $`P`$ is the square column matrix including the total row. This follows also by first eliminating $`x_1`$, since expanding the determinant down its column gives the remaining minor. Its absolute determinant is at least one. The first pivot contributes a bounded factor; the others have the summable bounds of Part I (13)–(15) with column indices shifted by one. In particular the moment integrals are bounded on each restriction for every fixed order. At the limit no solved coordinate lies on a shell boundary almost surely: even after the pivots, all patterns $`(1,\xi_1,\ldots,\xi_a)^t`$ occur infinitely often and span the full space. Thus every solved location varies with at least one independent continuous nonpivot.

Consequently, as in Part I, §5, products of the expressions in (8) with widths tending independently to zero have a common limiting integral, also with continuous cylinder tests of locations and bounded tests of the counts and bottom data. Expand even powers of a difference to obtain convergence in every finite $`L^p`$ on each count restriction. Increasing the restrictions gives (8), since pinning costs at most a fixed factor on the count law. Formula (9) evaluated at any fixed targets $`\theta,\lambda_1\theta,\ldots,\lambda_a\theta`$ computes the mixed moments of the limit, integrated over nonpivots and averaged over the columns.

## 5. The weighted marked limit

On the fixed bridge and with $`u\in[0,A]`$, use the finite measure with weight $`V`$. We claim that in the limit, after multiplying by $`\kappa(m-s,m)`$, the end data and $`u`$ have measure

```math
d\mathcal P_{m,s,\theta}
=\frac{d\mathcal L_m\,d\mathcal T_{m-s}^\theta}{\sqrt{2\pi}}e^{-u}\,du ,
\qquad\text{(10)}
```

restricted to $`0\le u\le A`$. Conditionally on these variables, the limiting numbers of high subsets of each mark are independent Poisson variables. After summing counts of the two sides for a given multiplicity in the separated case, the mean for mark $`j\ge1`$ is

```math
\Lambda_j=
\begin{cases}
 2^{s-1}R\,\ell_j^{[\sigma_0-u]}\, f_\theta(1/2), &\sigma_0\text{ finite},\\
 2^s R\,\ell_j\, f_\theta(\beta_0), &|\sigma_0|=\infty,
\end{cases}
\qquad\text{(11)}
```

where $`R`$ is the limiting $`R_D`$ of Part I. Use $`\ell_{\ge r+1}`$ or its paired analogue for the last flag. Before summing sides, the separated means use $`2^{s-1}R\ell_j`$ times $`f^\circ_\theta(\beta_0)`$ or $`f^\circ_\theta(1-\beta_0)`$, respectively.

Work on $`G_{J,C}`$ first. A product of falling factorials of the mark counts of total degree $`a`$ is evaluated by sampling $`a`$ independent uniform subset rows on labels $`2,\ldots,k`$, multiplying by $`2^{(k-1)a}`$, and imposing (7) with the required marks and distinctness of the rows. The total log row uses every high label, plus $`\log A_D`$. Include a bounded test of the end data as in Part I, §6, and of $`u\in[0,A]`$; polynomials in finitely many location coordinates and $`u`$ suffice, times bounded tests of finite end counts and bottom data.

### Rank and summability

Suppose the bit rows have rank $`q`$, with pivots $`2\le t_1<\cdots<t_q`$; the total contributes the additional pivot 1. The schedule costs at most

```math
2^{-\sum_{j=1}^q(t_j-1-j)-(a-q)(k-1-q)}
```

by Part I (14). As every bit row has first entry zero and the total row has first entry one, the first column forces **zero coefficient of the total** in any expression for a bit row as a linear combination of independent bit rows and the total row. Thus there is no extra affine freedom, in particular no complementary row can occur. A bit row cannot be zero by the target size in (7), and no two rows are equal. As in Part I, §6.1, when $`q<a`$ the binary slice of the bit column span therefore has strictly fewer than $`2^q`$ points, giving the extra factor $`(1-2^{-a})^{k-t_q}`$ after the final pivot. If $`a>0`$, rank zero is impossible.

For an upper bound, relax each mark condition to one of the two sides containing a hit. The $`q`$ independent bit rows on a nonsingular minor must each use one of $`2\tau(A_D)`$ intervals in unscaled logs of length at most $`w+A`$ after allowing $`u\in[0,A]`$. For any such choices the integer minor and cofactors put each bit pivot log in a bounded interval depending only on $`a,A,w`$. The total log has an interval of width $`A`$ and supplies the corresponding bound on pivot 1, or one can integrate that pivot last. By Part I (2) and $`V\le 2^J`$ the weighted probability is at most

```math
O_{a,A,w}\left(2^{\ell(1)}
 \tau(A_D)^q\, 2^{-Jq}\prod_{j=1}^q2^{\ell(t_j)}\right).
```

Combining the schedule and row count factors bounds the contribution per schedule by

```math
O_{a,A,w,m,s}\left((2^{s-1}R_D)^q
 \prod_{j=1}^q2^{\ell(t_j)-t_j}\right).
```

This is summable with uniformly negligible deep pivots by Part I (13). Since $`k\to\infty`$, deficient ranks contribute $`o(1)`$ by the extra factor on bounded depths. The degree-zero calculation uses just the first pivot and is included throughout.

### Full rank and the total variable

For bounded pivot depths replace pivot locations by continuous ones via Part I (2). The interval distribution discrepancy is $`O(\exp(-c_L2^{J/2}))`$ for depths at most $`L`$. With other locations fixed, the total factor $`e^{-u}1_{\{0\le u\le A\}}`$ has bounded variation. For each low divisor and row both window conditions in (7) are pairs of linear inequalities in a pivot variable, since $`u=X-\log A_D-2^J\sum x_t`$. Therefore the indicator of each individual mark has variation $`O(\tau(A_D))`$. Fixed polynomial tests on the compact ranges preserve the bound $`O_{g,a,A}(1+\tau(A_D))`$ for the product. The discrepancy error is negligible even times $`2^J 2^{(k-1)a}`$, since $`k\le J+m`$ and $`\tau(A_D)\le\tau(B)2^{D+m}`$.

Change variables from the $`a+1`$ continuous pivots to $`u`$ and the $`a`$ normalized subset sums. The total-row solution uses

```math
\sum_t x_t=\theta_J-\frac{\log A_D+u}{2^J}.
```

The Jacobian contributes $`2^{-J}/|\det P|`$, canceling $`2^J`$ in $`V`$ and retaining the determinant in (9). This leaves $`e^{-u}\,du`$ on $`[0,A]`$, and the factor from averaging the row targets over the sets of (7) is

```math
2^{(k-1)a-Ja}\prod_{j=1}^a |I_j(u)|
=(2^{s-1}R_D)^a\prod_{j=1}^a \frac{|I_j(u)|}{\tau(A_D)},
```

where $`I_j(u)`$ is the offset set for the $`j`$th required mark. A zero length gives zero contribution; possible isolated points were included in the variation bound before replacing the pivot laws. By §3 the normalized lengths converge to the required single or paired lengths. The total and row targets converge uniformly over those sets to $`\theta`$ and their respective targets from §3. Using common bit columns, convergence of the nonpivot sums in probability follows from the $`\ell^1`$ coupling. The limiting solutions avoid shell boundaries by §4 above. All factors on the fixed restrictions with bounded pivot depths are bounded. Thus the integrals converge by bounded convergence in probability and integration in $`u`$. Remove the pivot-depth cutoff by the summable estimate.

The weighted factorial integrals on the restrictions, with the tests and multiplied by $`\kappa(m-s,m)`$, therefore converge to the corresponding integrals of the products of powers of the mark means against (10) on $`G_C`$. This uses (9) at all the row targets; it applies also when the two separated targets have equal **limiting** value, since their finite mark sets were disjoint. For $`a=0`$ this gives the limiting mass and environment. The tightness and conditional moment argument of Part I, §6.3, identifies the joint limit: higher degrees ensure uniform integrability on each restriction; conditional on the environment and $`u`$ the moments are those of independent Poisson variables, determined by their joint generating function. No determinacy of a mixture is required. Remove the restrictions by (6), and include $`W_J`$ for bounded tests by (6) and Part I (8). Finally transfer from surrogate to genuine count probabilities by §3.

Let $`\pi_\alpha`$ be the conditional probability of the desired count event for $`\sum_{j\ge1}jP_j`$ where $`P_j`$ are independent Poisson variables with means (11). This sum is almost surely finite by $`\sum_j \Lambda_j<\infty`$; the finite truncation with a flag suffices to test the event. Thus, using also Part I (4),

```math
\lim_{J\to\infty} J^{3/2}
\mathbb E[W_J V1_{E_\alpha};\mathcal B_J(m,s),\ 0\le u\le A]
=\int_{0\le u\le A}W_\infty\,\pi_\alpha\,d\mathcal P_{m,s,\theta}.
\qquad\text{(12)}
```

## 6. Central profiles and their positivity

Write $`G_\alpha(m,s)`$ for the integral in (12) over all $`u\ge0`$, with value zero for $`m<0`$ or $`s>m`$. The dependence on $`\beta_0,\sigma_0,\theta`$ is implicit. Equation (4) permits the removal of the cutoff in (12), summing over exact maxima from $`\max(0,s)`$ through $`m`$. Define

```math
\Phi_\alpha(\beta_0,\sigma_0,\theta)
=\sum_{m\ge0}\sum_{s\le m} b^s
  [G_\alpha(m,s)-G_\alpha(m-1,s)].
\qquad\text{(13)}
```

The differences are nonnegative by (12) and the series converges uniformly for $`\beta_0`$ in compact subintervals of $`(0,1)`$ by (4). Equations (3) and (12) give along the specified sequences

```math
2^{\eta J}J^{3/2}H_\alpha(x,y,e^w y)/x
\longrightarrow e^\gamma\Phi_\alpha(\beta_0,\sigma_0,\theta).
```

If $`\rho=\min(\beta_0,1-\beta_0)`$, the limit after dividing by $`xg(T)`$ instead is

```math
e^\gamma b^{3/2}(\rho\theta)^\eta\Phi_\alpha(\beta_0,\sigma_0,\theta),
\qquad \log_{(2)}(\rho\theta)\equiv\lim t\bmod1.
\qquad\text{(14)}
```

This is well defined when either endpoint $`\theta=1/4,1/2`$ could occur: take $`X=2^{J-1}`$ and both admissible indices for the same $`x,y`$. Every allowed central limiting pair $`(\beta_0,\sigma_0)`$ can be realized on this sequence: use constant $`\beta_0\ne1/2`$, or choose $`\log y=(X-\sigma)/2`$ with the desired $`\sigma=o(X)`$ when $`\beta_0=1/2`$. Thus (14) gives a unique limit whenever the phase converges.

### Strict positivity

We give the argument also for exact multiplicities, not deducing them from the hit order. It suffices for some $`m\ge0,l\ge0`$ to have $`\Lambda_1>0`$ on a set of positive measure in (10), with $`s=m-l`$. Indeed $`W_\infty>0`$ almost surely and any exact positive count can arise from that many single jumps and no other jumps. This makes some $`G_\alpha(m,s)>0`$ and hence (13) positive by telescoping.

First, $`f_\theta(\beta_0)>0`$ on a positive-measure subset of some $`\mathcal T_l^\theta`$. To check this using (9) for one bit row, put $`c=\theta\beta_0`$ and $`d=\theta(1-\beta_0)`$. Designate two shells containing $`c,d`$, including upper boundaries but excluding lower boundaries as in (9) of Part I. Prescribe exactly those two points, allowing them in one shell, in the first $`L`$ top shells and no others there. Choose $`l=L`$. The prescription has positive mass by Part I (5) and the remaining top process has, after rescaling, the law proportional to $`\mathcal T_2`$ by the prefix weights in §4: its new index is $`L+(2-L)=2`$. Its unscaled total is arbitrarily small with positive probability for $`L`$ large. The first two points are pivots if the second bit is one. Use as oriented target the one of $`c,d`$ assigned to the second point; both are included in the average defining $`f_\theta`$. Each side receives a strictly positive tail sum almost surely over the later bits, since there are infinitely many points. Take the total tail smaller than both distances from the desired values to their respective lower shell boundaries. The two solved locations are then in the interiors, each desired value minus the tail on its side. Hence the moment integrand (9) is positive on a set of positive measure, also on some increasing count restriction. The integrated first moment proves the assertion. This works in particular at $`\beta_0=1/2`$.

For the bottom, the unpaired length $`\ell_1`$ is positive on a positive-measure subset of some $`\mathcal L_m`$. Otherwise the single-jump mean would be zero in every bridge in Part I, contradicting Part I's $`F_1>0`$ from Ford's Corollary 7. The remaining factor $`R`$ is positive almost surely. For coalescing targets we claim that under this same finite measure

```math
\ell_1^{[a]}\longrightarrow 2\ell_1
\quad\text{in probability as } |a|\to\infty .
\qquad\text{(15)}
```

Indeed, the discrepancy of the two singleton counts in length, divided by $`\tau(A_D)`$, is at most twice the normalized intersection length of the two positive-count sets. Bound that intersection by $`w`$ times the number of pairs of low divisors with log difference within $`w`$ of $`a-w`$, divided by the same normalizer. The sign of the target may be reversed by interchanging the pair. It is enough to use $`2^{K_D}`$ as normalizer first, since $`R_D\to R>0`$ a.s.

Condition on $`B`$ and the bottom counts, and overcount by choosing divisors of $`B`$ and independent binary coordinates for the labels as in Part I. The normalized pair weights per label are $`1,1/2,1/2`$ for differences $`0,1,-1`$. For pairs whose last nonzero coordinate is in shell $`i>H`$, its log is confined to an interval of fixed length given all others. The expected normalized contribution is therefore

```math
\ll_w \tau(B)^2\sum_{i>H}2^{K_i-i}
```

by Part I (2), since the summed weight for last nonzero index $`j`$ in bottom order is $`2^{j-1}`$. This series tends to zero as $`H\to\infty`$ almost surely in the counts by the bottom restriction of Part I (10), whose union over $`C`$ has full measure. With no nonzero label beyond $`H`$ the absolute difference is bounded by $`\log B+\sum_{i\le H}2^i Z_i`$, excluding all sufficiently large $`|a|`$. Conditional Markov, with probabilities bounded by one when averaging, and then the almost sure length limits prove (15). Consequently for finite $`\sigma_0`$ the paired singleton length is positive with positive bottom probability for all sufficiently large $`u`$, taking $`a=\sigma_0-u`$. Integrating against $`e^{-u}du`$ gives the needed positivity in (10).

### A genuine transition in the hit profile

We record the strict sign of the correction. At any fixed $`\theta`$ and $`\beta_0=1/2`$, compare the paired and separated formulas. Put $`\ell_+=\ell_{\ge1}`$ and $`\ell_+^{[a]}=\ell_{\ge1}^{[a]}`$. Then $`\ell_+^{[a]}\le 2\ell_+`$ by the union bound. Consequently the total mean $`\sum_j\Lambda_j`$ in (11) for paired targets is at most that for separated ones, and the same holds for the conditional hit probability $`1-\exp(-\sum_j\Lambda_j)`$.

For each finite $`\sigma_0`$ this comparison is strict on a positive-measure set for some $`(m,s)`$. Indeed choose $`m`$ giving positive bottom measure to $`\ell_+>0`$, as in the positivity proof. Choose an integer $`k_0\ge1`$ so large that $`u_0=\sigma_0-w+k_0 b>0`$. Increase the independent geometric exponent $`V_2`$ in $`B`$ by $`k_0`$, a change of law absolutely continuous with respect to the old bottom law. At $`a=\sigma_0-u_0=w-k_0 b`$, the two windows in (7) for the enlarged core overlap in at least the full old union up to endpoints. More explicitly, the first window for $`2^{k_0}d`$ has the same interior as the second for $`d`$ for every old divisor $`d`$. The new divisor count is at most $`k_0+1`$ times the old one. The limiting normalized overlap is therefore positive on the transformed event. It remains positive in an interval of $`u`$ by continuity in $`a`$. The original bottom law thus gives strictly positive overlap with positive probability after integrating in $`u`$. Combine with positive top measure of $`f_\theta(1/2)>0`$ and take $`s=m-l`$ as before.

To see that this strict gain for separated targets survives summation in (13), keep $`s`$ fixed and telescope over $`m`$. In addition to the monotonicity of $`\mathcal L_m`$ from §4, we have monotonicity of $`\mathcal T_l^\theta`$ in $`l`$ on the location sequence. Indeed the unpinned comparison there holds against any bounded nonnegative continuous test of the sequence times a normalized shrinking interval indicator for the total. Pass to the pin limit of §4. Comparison on bounded nonnegative continuous functions implies comparison of finite Borel measures in this metric space. All functions used in the integral can be taken common to the countably many measures: for (8) take a common subsequence giving almost sure convergence under all the finite pinned measures. Thus, for fixed $`s`$, the nonnegative difference of the two $`G_+(m,s)`$ values is an integral of a fixed nonnegative function against increasing product measures. Its positive value for some $`m`$ persists as $`m\to\infty`$. The two sums over exact ceilings telescope separately to their respective limits, with finite totals by (4). This proves

```math
B_+(\sigma_0,t)<0\qquad(\sigma_0\in\mathbb R,\ t\in\mathbb R/\mathbb Z)
```

in the notation of §8.

## 7. The two outer limits

The central proof assumed that $`\beta`$ stayed away from 0 and 1. Ordinary approximation in probability by independent small primes need not have error $`o(g(T))`$ when $`\beta`$ tends to zero slowly. We give the needed relative estimates.

### 7.1. The limit $`\beta\to0`$

Now choose $`J`$ using $`\log y/2^J\in[1/4,1/2]`$ instead, with $`Y=\exp(2^J)`$ and $`K=X/2^J\to\infty`$, $`X=\log x`$. The tested divisors use only primes through $`Y`$. Write $`n=ma`$ where $`m`$ is the full $`Y`$-smooth part, $`a`$ has all its prime factors $`>Y`$. Put $`P(Y)=\prod_{p\le Y}(1-1/p)`$. We use the uniform sieve estimate

```math
\#\{a\le z:p\mid a\Rightarrow p>Y\}
=zP(Y)(1+O(e^{-(\log z)/(5\log Y)}))\quad(2\le Y\le z)
```

from [Ford, *Anatomy of Integers and Random Permutations*, Theorem 3.11, p. 55](https://ford126.web.illinois.edu/lectnotes_2025.pdf#page=55). For $`m\le\sqrt x`$ summing over smooth $`m`$ satisfying the test thus gives the corresponding geometric-model probability, with relative $`o(1)`$, after division by $`x`$. Indeed each such $`m`$ has probability $`P(Y)/m`$. For $`m>\sqrt x`$ and $`a>1`$ we have $`x/m\ge Y`$ so the same estimate gives an upper bound by an absolute constant times the remaining geometric-model probability.

The geometric probability of a hit with $`\log m>X/2`$ is $`\ll_w g(y)/K`$. To see this, use the original sample of Part I with the present $`J`$ before recentering: its projection through $`Y`$ gives the exact geometric law, and the additional prime powers in $`B`$ can only increase the total log, without affecting hits. The log divided by $`2^J`$ is bounded by $`U+\log B`$. Multiply the conditional bound Part I (7) by $`2(U+\log B)/K`$ to account for the large log. The extra factor $`U+\log B`$ costs only a constant in the weighted proof of Part I (6), by adding $`2^{(i-J)/2}`$ to the exponential coefficients and using an extra moment of $`\log B`$. Sum Part I (6) over both bridge parameters with its prefactor $`2^{-\eta J}`$ from (3) of Part I. This gives the asserted estimate.

It remains to bound $`m>\sqrt x`$, $`a=1`$. Here the sieve main term alone is insufficient. For **every** $`Y`$-smooth integer $`n`$ the original model has mass $`P_J/n`$ as in §1 even though now $`Y<x`$. Thus an upper bound for the normalized contribution, counting all smooth hits, is the right side of (3) for $`E_+`$ with the present $`J`$ and $`u=X-\log n`$, dropping the requirement that the sample be smooth. The estimate (4) still holds here with an extra factor $`O_w(1/K)`$, as we now check.

For $`v\ge X/4`$ on the strip in (4) use
$`2^J e^{-v}\ll K^{-1}2^{-J} e^{-v/2}`$.
For $`v<X/4`$, $`\log n\ge X/2`$ is necessary, so $`U+\log B\ge K/2`$. Apply the proof of (5) with the following thresholds:
* $`\log B>2^J/16`$ permits the trivial bound with $`(1+\log B)T_h\,2^{s-m}\gg2^J`$.
* Otherwise the total labels supply at least $`2^J/8`$ for large $`K`$, so a largest-shell pivot suffices if $`2^h T_h>2^J/16`$.
* If $`2^h T_h\le2^J/16`$, both the target divisor and its complement have log at least $`2^J/4`$ for large $`K`$, since $`\log y\in[2^{J-2},2^{J-1}]`$ and $`\log n\ge X/2`$. Each therefore uses labels above $`h`$ of combined log at least $`2^J/8`$. The same two-pivot proof gives (5).

In all three cases additionally multiply by $`2(U+\log B)/K`$ using the necessary log condition. As before this costs $`O(1/K)`$ after the weighted bridge estimate. Summation and (3) give $`O_w(g(y)/K)`$ for the contribution of all smooth hits. We have proved for every $`\alpha`$ that

```math
H_\alpha(x,y,e^w y)/x
=\varepsilon_\alpha(y,w)+o(g(y))\qquad(\beta\to0,\ y\to\infty).
\qquad\text{(16)}
```

Here $`\varepsilon_\alpha`$ is the natural density from Part I. We used its upper order $`O_w(g(y))`$ when applying the sieve relative error.

We record that for width $`h>0`$ tending to zero the natural hit profiles satisfy

```math
\sup_t F_+(t;h)\longrightarrow0 ,
\qquad\text{(17)}
```

where the width is shown explicitly. Indeed on each fixed bridge the positive-count mean in Part I is $`2^s R L_1 f_\theta`$ with $`L_1\le h`$. The positive-hit probability tends to zero for fixed phase. Dominated convergence applies first on each bridge and then in the summed exact-maximum formula since Part I (6) is uniform for $`0<h\le1`$ by comparison with width 1. Monotonicity in $`h`$ of the continuous limiting profiles and compactness of the circle give (17).

### 7.2. The limit $`\beta\to1`$

Here $`T=x/y\to\infty`$ and $`\log T=o(\log x)`$. For $`u=\log(x/n)`$ the exact complementary interval is

```math
[T e^{-u-w},\,T e^{-u}).
```

Fix $`A>0`$, and partition $`0\le u<A`$ into equal strips $`a\le u<a+h`$ of width $`h=A/k`$ for a positive integer $`k`$. On each replace this interval by $`[T e^{-a-w}, T e^{-a})`$. A count can change only if there is a divisor in the two edge intervals obtained by moving either endpoint down by the factor $`e^{-h}`$, including endpoints. Use (16) at both cutoffs $`x e^{-a}`$ and $`x e^{-a-h}`$ for each static interval and subtract. The lower arguments are constant multiples of $`T`$, have $`g`$-values asymptotic to $`g(T)`$, and phases differing from $`t`$ by $`o(1)`$ on the circle. Inclusion of any fixed endpoint costs at most $`O_{A,w}(x/T)=o(xg(T))`$ on a strip. Thus for the static test the normalized contribution of that strip is

```math
(e^{-a}-e^{-a-h}) F_\alpha(t;w)+o(1).
```

The normalized error on the strip is at most
$`2(e^{-a}-e^{-a-h})\sup_{t'}F_+(t';h)+o(1)`$
by the same subtraction for the hit test. Here all estimates are first taken for fixed $`A,k`$.

For the tail $`u\ge A`$ take $`A`$ integral and use unit strips $`j\le u<j+1`$ up to $`j\le(\log T)/2`$. Each hit lies in the enlarged fixed interval $`[T e^{-j-1-w},T e^{-j}]`$ among integers at most $`x e^{-j}`$. Its count is $`O_w(xe^{-j}g(T))`$ by Ford's Corollary 2: the log of the smaller scale in that corollary is comparable to $`\log T`$, since $`x/T=y`$ and $`\log T=o(\log x)`$. One may enlarge the fixed ratio by an additional constant at the lower end to include the boundary. The rest has at most $`x/\sqrt T=o(xg(T))`$ integers. Summing, then taking $`k\to\infty`$ using (17), then $`A\to\infty`$, proves

```math
H_\alpha(x,y,e^w y)/(xg(T))=F_\alpha(t;w)+o(1)\qquad(\beta\to1).
\qquad\text{(18)}
```

## 8. Assembly and uniformity

For $`0<\beta_0<1`$ define $`A_\alpha(\beta_0,t_0)`$ by (14) for separated targets, at phase $`t_0`$. It does not matter which sign of infinity is used in (11); the attainable sign is positive if $`\beta_0<1/2`$, negative if $`\beta_0>1/2`$, and either at $`\beta_0=1/2`$. Use $`F_\alpha(t_0;w)`$ at $`\beta_0=0,1`$. For finite $`\sigma_0`$ define $`B_\alpha(\sigma_0,t_0)`$ by (14) at $`\beta_0=1/2`$ minus $`A_\alpha(1/2,t_0)`$, and put $`B_\alpha(\pm\infty,t_0)=0`$.

Here is the continuity and uniformity argument. Any limit point of $`(\beta,\sigma,t)`$ as $`T\to\infty`$ belongs to the compact parameter set

```math
\left(
 [0,1/2]\times\{+\infty\}\ \cup\
 \{1/2\}\times[-\infty,\infty]\ \cup\
 [1/2,1]\times\{-\infty\}
\right)\times(\mathbb R/\mathbb Z).
```

Conversely all these limits are realizable. For interior $`\beta_0`$ choose $`X`$ along a geometric progression of ratio 2 with $`\log_{(2)}(\rho X)`$ at the prescribed phase, and take $`\log y=\beta_0 X`$ off the center; at the center take $`\log y=(X-\sigma)/2`$ with the specified $`\sigma=o(X)`$, tending to its prescribed limit. For the endpoints take $`\log T`$ along such a progression with the chosen phase, $`X=(\log T)^2`$, and $`y=T`$ or $`x/T`$.

Along **every** sequence tending to any one of these limits the normalized count tends to its specified value by (14), (16) and (18). Hence the values are continuous on the compact parameter set: for a converging sequence of limit points choose one realizing sample for each with $`T`$ at least the index, approximating both parameters and limiting value to within the reciprocal of the index, and apply the assertion to this diagonal sequence. In particular $`A_\alpha,B_\alpha`$ are continuous on their stated domains. Every sequence with $`T\to\infty`$ has a subsequence on which the parameters converge, where the difference in (1) tends to zero. Applying this to any sequence purportedly violating the uniform error proves (1). Positivity from §6 and Part I, and compactness, give (2).
