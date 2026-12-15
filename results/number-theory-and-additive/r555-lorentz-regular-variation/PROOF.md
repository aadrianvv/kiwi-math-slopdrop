# Growth alone and the sharp order of Lorentz's bound below index one

*Research draft. The statement concerns worst-case sets of a prescribed growth rate, not all individual sets of that growth rate. It addresses a regime of the sharpness question raised by Lorentz in 1954, not every possible growth rate.*

For $`A\subseteq\mathbb N_0`$ write $`A(x)=|A\cap[0,x]|`$. A cofinite complement is a set $`B\subseteq\mathbb N_0`$ for which $`A+B`$ contains all sufficiently large integers. All logarithms are natural.

**Theorem.** Let $`f`$ be positive, nondecreasing and unbounded on $`[1,\infty)`$, regularly varying of index $`0\le\rho<1`$: for each fixed $`c>0`$,
```math
             f(cx)/f(x)\longrightarrow c^\rho .
```
There exists $`A`$ with $`A(x)\sim f(x)`$ such that **every** cofinite complement $`B`$ satisfies
```math
 \liminf_{x\to\infty}\frac{A(x)B(x)}{x\log A(x)}
                  \ \ge\ \sqrt5-2 .                                      \tag{1}
```

The constant is not asserted optimal. Lorentz's upper bound gives the reverse order for some $`B`$ for every such $`A`$. In particular, at every unbounded slowly varying profile the worst-case cost differs by a logarithmic factor from the counting lower bound. This differs from the existence of specially structured sets of the same profile having an asymptotically exact complement.

## 1. Finite input

For a nonempty finite $`S\subset\mathbb Z`$ write $`\tau(S,N)`$ for the smallest number of translates of $`S`$ covering $`[1,N]\cap\mathbb Z`$ and
```math
          \kappa(S)=|S|\inf_{N\ge1}\frac{\tau(S,N)}N .
```
The infimum equals the limit with the same normalization by subadditivity. In particular every interval of $`N`$ integers requires at least $`\kappa(S)N/|S|`$ translates. Translation of $`S`$ changes nothing; dilation by any positive integer $`q`$ cannot decrease $`\kappa`$, since a covering by $`qS`$ splits into residue classes modulo $`q`$, each requiring an $`S`$-cover of the corresponding compressed interval.

We use the classical finite inefficiency theorem of Newman in the quantitative diameter form supplied by the proof of Theorem 6.6 of Bollobás, Janson and Riordan, [*On covering by translates of a set*](https://arxiv.org/pdf/0910.3815#page=20). For every large $`k`$ one can choose a set $`S\subset\mathbb N_0`$ with
```math
 \min S=0,\qquad |S|=k,\qquad \operatorname{diam}S\le\lceil k\log k\rceil,
 \qquad \kappa(S)\ge(1-o(1))\log k.                                     \tag{2}
```
Indeed the cited proof uses a subset of $`[1,\lceil k\log k\rceil]`$ and passes from a large cyclic group to $`\mathbb Z`$. Taking a maximizer among sets in this interval allows the fixed tolerance in that proof to go to zero.

## 2. Overlapping finite patterns

Set $`k_1=k_2`$ equal to a sufficiently large integer and define
```math
             k_{t+2}=(t+2)^3 k_t k_{t+1}\quad(t\ge1).
```
Writing $`z_t=\log k_t`$ and $`\phi=(1+\sqrt5)/2`$ gives $`z_{t+1}/z_t\to\phi`$. In fact $`z_t`$ grows at least as fast as a positive multiple of $`\phi^t`$, while $`d_t=z_{t+1}-\phi z_t`$ satisfies $`d_{t+1}=-d_t/\phi+3\log(t+2)`$ and hence $`d_t=O(\log(t+2))`$.

Take $`S_t`$ satisfying (2) with $`k=k_t`$. Let $`q_1=1`$; for $`t\ge2`$ take $`q_t`$ to be the smallest power of 2 for even $`t`$ or of 3 for odd $`t`$ strictly exceeding $`\operatorname{diam}S_{t-1}`$. Set
```math
 T_t=q_t S_t,\qquad F_t=T_{t-1}+T_t,\qquad b_t=k_{t-1}k_t\quad(t\ge2),
```
with $`T_1=S_1`$. Every sum in $`F_t`$ is unique: equality of two sums implies that $`q_t`$ divides the difference of two elements of $`S_{t-1}`$ by coprimality with $`q_{t-1}`$, so that difference vanishes. Consequently $`|F_t|=b_t`$. Also
```math
        1+\operatorname{diam}F_t\ll b_t(\log b_t)^2 .                    \tag{3}
```
Indeed $`q_t\ll k_{t-1}\log k_{t-1}`$, and the same estimate one index earlier suffices for the other summand. Crucially both $`F_t`$ and $`F_{t+1}`$ decompose into disjoint translates of the *same* inefficient set $`T_t`$.

Define the placement and test thresholds, respectively, by
```math
       s_t=t b_t,\qquad h_t=t^2s_t k_t\quad(t\ge2).
```
These increase to infinity. We have
```math
       h_{t+1}=(t+1)^3 k_t k_{t+1}^2 < (t+2)k_{t+1}k_{t+2}=s_{t+2},     \tag{4}
```
and
```math
           \frac{\log k_t}{\log h_{t+1}}
             \longrightarrow\frac{1}{1+2\phi}=\sqrt5-2.                 \tag{5}
```

## 3. Realizing the profile

Choose $`\eta`$ with $`\rho<\eta<1`$ and a positive integer $`p`$ with $`p(1-\eta)>1`$. By iterating $`f(2x)\le 2^\eta f(x)`$ at sufficiently large $`x`$, we have $`f(x)=O(x^\eta)`$. Put $`Y_n=n^p`$. Monotonicity and regular variation give $`f(Y_{n+1})/f(Y_n)\to1`$ by squeezing between 1 and the ratio at any fixed dilation greater than 1.

Start with the empty set at a sufficiently large grid index. At step $`n`$ put $`m=f(Y_n)`$ and select the largest $`t`$ with $`s_t\le m`$. If $`Z`$ points have already been placed, add
```math
            \left\lfloor\frac{\lfloor m\rfloor-Z}{b_t}\right\rfloor
```
disjoint translates of $`F_t`$ in $`[Y_n,Y_{n+1})`$. The numerator is nonnegative by monotonicity. Consecutive blocks of length $`1+\operatorname{diam}F_t`$ suffice, so by (3) the required length is $`O(m\log^2(2m))=o(n^{p-1})`$, which fits. The new total lies between $`\lfloor m\rfloor-b_t`$ and $`m`$, with $`b_t\le m/t=o(m)`$. This proves $`A(x)\sim f(x)`$, by the counts at the ends of the grid intervals and monotonicity. No smoothness or strict increase of $`f`$ was assumed.

## 4. Forcing inefficiency on every large scale

Fix $`x`$ large and take $`n`$ with $`Y_n\le x<Y_{n+1}`$. Let $`A^*`$ be the set placed through the **entire** step $`n`$, so $`A\cap[0,x]\subseteq A^*`$ and $`|A^*|\le f(Y_n)\le f(x)`$. Choose the unique $`t`$ with $`h_t\le f(x)<h_{t+1}`$. We have $`t\to\infty`$ with $`x`$.

All points placed in steps with pattern index less than $`t`$ number at most $`s_t`$, by the cap on the total at the last such step. No step through $`n`$ has index at least $`t+2`$, by (4). Thus apart from at most $`s_t`$ points, $`A^*`$ is a disjoint union of translates of $`T_t`$, numbering at most $`f(x)/k_t`$. Each exceptional point can itself be covered by one further translate. Therefore $`A\cap[0,x]`$ is covered by at most
```math
             \frac{f(x)}{k_t}+s_t
             \ \le\ (1+t^{-2})\frac{f(x)}{k_t}
```
translates of $`T_t`$.

Now let $`B`$ be any cofinite complement. Nonnegativity implies that $`[1,\lfloor x\rfloor]`$ is covered, apart from $`O_B(1)`$ points, by sums of elements in the truncated sets. Each missing point can be covered by one more translate, so the finite input yields
```math
    \frac{\kappa(T_t)\lfloor x\rfloor}{k_t}
          \ \le\ (1+t^{-2})\frac{f(x)B(x)}{k_t}+O_B(1).
```
Here $`k_t\le f(x)=o(x)`$, while $`\kappa(T_t)\ge(1-o(1))\log k_t`$. Apply (5) and $`\log f(x)<\log h_{t+1}`$, then $`A(x)\sim f(x)`$, to obtain (1).

## 5. Comparison with Lorentz's bound

Lorentz, [*On a problem of additive number theory*](https://www.ams.org/journals/proc/1954-005-05/S0002-9939-1954-0063389-3/S0002-9939-1954-0063389-3.pdf), Proc. Amer. Math. Soc. 5 (1954), 838–841, Theorem 1, gives for any infinite $`A`$ a cofinite complement satisfying
```math
             B(x)\ll 1+\sum_{k\le x,\ A(k)\ge2}\frac{\log A(k)}{A(k)} .
```
For $`A(x)\sim f(x)`$ above the sum is asymptotic to $`x\log A(x)/((1-\rho)A(x))`$. Indeed, writing $`g(y)=\log A(y)/A(y)`$ past a fixed threshold and zero before it, we have $`g(cx)/g(x)\to c^{-\rho}`$. Also $`g`$ is eventually nonincreasing and $`g(y/2)\le 2^\eta g(y)`$ for large $`y`$. Dyadic iteration gives $`g(ux)/g(x)\ll u^{-\eta}`$ for $`0<u\le1`$, enlarging the constant for the last bounded interval. Dominated convergence after scaling the integral to $`[0,1]`$ gives the assertion; the sum and integral differ by $`O(1)`$ by eventual monotonicity. Thus (1) establishes sharp order in this class, not the optimal leading constant.

Lorentz's growth-only sharpness discussion is on pp. 840–841. Erdős, [*Some results on additive number theory*](https://www.renyi.hu/~p_erdos/1954-09.pdf#page=2), Theorem 2, gave a positive-lower-density example forcing order $`\log^2 x`$. That is a different endpoint. [Immediately after the proof, p. 851](https://www.renyi.hu/~p_erdos/1954-09.pdf#page=5), Erdős also anticipates optimal-order lower bounds under fairly general hypotheses near the linear growth regime, without giving a prescribed-profile result. [Aquila, Theorems 1.1–1.2 and 4.1](https://hexagonmath.org/pdf/2612.00864v1#page=1) analyzes prime-like and related index-one profiles, which are outside the theorem here. No claim is made here for general index one, for primes, or for complements that need cover only a density-one set.

For the contrasting existence statement at slowly varying profiles, see the [exact profile construction](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/8c38a1dff813ef8a8b2d7f0c8a7e822db529abe5/research/exact-additive-complement-hierarchy/PROFILES.md). That result picks a favorable set; this one picks an unfavorable set of the same asymptotic growth. Neither result classifies the complements of each fixed set.

[Ruzsa, p. 309 (1972)](https://doi.org/10.4153/CMB-1972-058-2) also announces an infinitely-often obstruction under a logarithmic lower-growth condition. It does not state an all-large-cutoff bound with prescribed asymptotic counting function. The difficult-random-set criterion of [Kolountzakis, Theorem 2](https://matwbn.icm.edu.pl/ksiazki/aa/aa77/aa7711.pdf#page=2) is another precedent; the paper notes that its criterion is not informative for power-growth sampling rates.
