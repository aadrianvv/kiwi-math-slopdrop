# Arbitrary separated inputs in the metric prime theorem

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

**Supplement to [Two primes on an irrational line](PROOF.md).** We use the notation and zero-density inputs of that note. Only the output variable needs to range over primes. This gives a relative asymptotic even for highly irregular input sequences.

Let $A\subset[2,\infty)$ be any fixed infinite set of reals with distinct elements at distance at least one, and put
$$
A(x)=|A\cap[2,x]|,\quad W_A(x)=\sum_{\substack{a\in A\\a\le x}}\frac1{\log a},
\quad \tau=\liminf_{x\to\infty}\frac{\log A(x)}{\log x}.
$$
For a bounded interval $J$ of positive length, write
$$
N_A(x;\alpha,J)=\#\{(a,q):a\in A,\ a\le x,\ q\ \text{prime},\ q-\alpha a\in J\}.
$$

**Theorem.** Under either row of the following table, write $\theta$ for its dimension bound.

| Hypotheses | $\theta$ |
|---|---:|
| Unconditional, $\tau=1$ | $9/16$ |
| Assuming RH, $0<\tau\le1$ | $1-\tau$ |

* Outside a single set of $\alpha>0$ of Hausdorff dimension at most $\theta$, for every such $J$,
$$
N_A(x;\alpha,J)\sim |J|\,W_A(x). \tag{S1}
$$
* The set of $\alpha>0$ for which $N_A(x;\alpha,J)$ stays bounded for some such $J$ has packing dimension at most $\theta$.

The exceptional sets may depend on $A$. In particular $J=(\beta-1,\beta]$ counts inputs $a$ for which $\lfloor\alpha a+\beta\rfloor$ is prime. For $\tau=1$ one has $W_A(x)\sim A(x)/\log x$: for each fixed $0<\epsilon<1$ the inputs up to $x^{1-\epsilon}$ are negligible even with weight $1/\log 2$, and the remaining weights are between $1/\log x$ and $1/((1-\epsilon)\log x)$. In the second row with $\tau<1$ the weighted normalization avoids an assumption of regular growth.

[Harman, *Metrical Theorems on Prime Values of the Integer Parts of Real Sequences*, Proc. London Math. Soc. (3) 75 (1997), 481–496](https://doi.org/10.1112/S0024611597000415), treats almost-everywhere infinitude for general real sequences and asymptotic formulae in lacunary cases; see also his *Metric Number Theory*, Theorems 8.3–8.4. Our theorem concerns high counting growth rather than lacunarity. It gives simultaneous interval asymptotics with dimension bounds, without requiring each dyadic block of $A$ to be large.

## 1. A triangular array estimate

Let $X=2^n$. At any of these scales choose an arbitrary nonempty finite 1-separated set $D_X\subset(X,2X]$ of cardinality $m=m_X$. An assertion along the chosen scales need not assume any relation between successive sets. Fix $f,g\in C_c^\infty(0,\infty)$ and $\psi\in C_c^\infty(\mathbb R)$, and define
$$
\begin{aligned}
F_X^D(y)&=\frac1m\sum_{a\in D_X,q\ \mathrm{prime}}(\log q)
  f(a/X)g(q/X)\psi(X(y-\log(q/a))),\\
M_X^D(y)&=\left(\int_{\mathbb R}\psi\right)\frac1m
  \sum_{a\in D_X} f(a/X)g(e^ya/X)e^ya/X .
\end{aligned}
$$

For each fixed $25/32<\sigma<4/5$ there is $0<\kappa=\kappa(\sigma)<1$ such that, if $m\ge X^{1-\kappa}$, the set where $|F_X^D-M_X^D|>\epsilon$ is covered for all sufficiently large $X$ by
$$
O_{\epsilon,f,g,\psi,\sigma}\left(\frac{X^{2\sigma}}{m}(\log X)^4\right)
\quad\text{intervals of length }1/X. \tag{S2}
$$
Under RH take $\sigma=1/2$ with no lower bound on $m$ other than $m\ge1$. The bounds are uniform over the allowed sets $D_X$ at that scale; the exceptional intervals themselves can depend on $D_X$.

To prove this, the Fourier factor from the input is
$$
B_f(t)=\frac1m\sum_{a\in D_X}f(a/X)(a/X)^{it}.
$$
It satisfies
$$
\|B_f\|_\infty\ll1,\qquad
\int_{\mathbb R}|B_f(t)|^2(1+|t|/X)^{-2}\,dt\ll X/m.
$$
Indeed, the kernel calculation of (4) in the main note gives an upper bound $O(Xe^{-c|a-a'|})$ for each pair before normalization, and separation bounds each exponential row sum absolutely.

In the notation of (3) in the main note, for $T=X^{1+\eta}$ the decomposition of $L_g$ on $[-T,T]$ may be sharpened to
$$
L_g=\Phi_g+H_1+H_2+R_g,\qquad
\|H_1\|_2\ll X^{-c_0},\quad
\|H_2\|_1=o(1),\quad
\|R_g\|_\infty\ll X^{\sigma-1}(\log X)^2
$$
with $c_0=c_0(\sigma)>0$. Here and below the high-zero terms vanish under RH. For the unconditional estimate choose $s_1$ in the proof of (2) there even closer to one, so $B\sqrt{1-s_1}\le1/2$ in Bellotti's bound. On $[\sigma,s_1]$ the finite subdivision there already gives a power saving for the sum of $X^{-2(1-b)}$, hence for the $L^2$ norm of the corresponding zero terms $H_1$ after absorbing a logarithm. On $b>s_1$, $|\gamma|\le2T$, the same mesh of size $1/\log X$ gives
$$
\sum X^{-(1-b)}=o(1).
$$
Indeed an interval with left endpoint $s$ costs at most
$O((\log X)^C X^{-(1-(1+\eta)/2)(1-s)})$, and the zero-free region absorbs the logarithms. Each such zero contributes $O(X^{-(1-b)})$ in $L^1$ by rapid vertical Mellin decay, giving the assertion for $H_2$.

Now $\widehat{F_X^D}(t)=\widehat\psi(t/X) B_f(t)L_g(-t)$. The $\Phi_g$ term transforms back to the convolution of $X\psi(X\cdot)$ with
$$
y\mapsto\frac1m\sum_{a\in D_X} f(a/X)g(e^ya/X)e^ya/X .
$$
This function and its first derivative are uniformly bounded, so the main term is $M_X^D+O(1/X)$. As in the main note we discard the Fourier tail $|t|>T$ at uniform $o(1)$ cost. The $H_2$ term costs uniform $o(1)$ by the supremum bound on $B_f$. The $H_1$ term costs $O((X/m)^{1/2}X^{-c_0})$ by Cauchy–Schwarz, uniformly $o(1)$ if $\kappa<2c_0$. Under RH neither condition is needed. The inverse transform $D$ of the remaining term $\widehat\psi(t/X) B_f(t)R_g(-t)$ with zero extension satisfies
$$
\|D\|_2^2+X^{-2}\|D'\|_2^2
\ll (X/m)X^{2\sigma-2}(\log X)^4.
$$
The same interval Sobolev bound as in the main note proves (S2).

## 2. Passing to strips and prefixes

In the unconditional case take $r<1$ with $r>1-\kappa$. Under RH take $0<r<\tau$. Suppose the chosen dyadic blocks satisfy $m_X\ge c X^r$ for some fixed $c>0$. By (S2) and the countable test argument in the main note, off a Hausdorff exceptional set of dimension at most $2\sigma-r$ we have, along these scales, for every continuous compactly supported test $h$ on $[1,2]\times\mathbb R$,
$$
\frac1m\sum_{a\in D_X,q\ \mathrm{prime}}(\log q)h(a/X,q-\alpha a)
-\frac1m\sum_{a\in D_X}\int_\mathbb R h(a/X,z)\,dz\ \longrightarrow\ 0. \tag{S3}
$$
For clarity, in coordinates $u=a/X$, $w=X\log(\alpha a/q)$, (S2) first compares the empirical prime measure to
$$
\frac1m\sum_{a\in D_X}\delta_{a/X}(du)\,\alpha u\,dw .
$$
This reference measure can vary with $X$ but has uniformly bounded mass on compact rectangles, so the same is true eventually for the empirical measures by testing bumps. A countable dense family of smooth tensor tests with compact support, with $g$ a cutoff identically one for the relevant $q/X$ range, now gives the comparison for all continuous compactly supported tests by uniform approximation. As before, $z=\alpha u X(e^{-w/X}-1)$ converges uniformly on compact sets to $-\alpha u w$, and inverse images of compact supports stay in a common compact set. Against the latter linear change the reference measure becomes the empirical $u$-measure times $dz$, proving (S3).

For $h(u,z)=1_J(z)$ approximate the interval from above and below by continuous functions of $z$ with integrals arbitrarily close to $|J|$. No regularity of the empirical $u$-distribution is used. Since $\log q=\log X+O_{\alpha,J}(1)$ on the target, (S3) yields the unweighted count $m(|J|+o(1))/\log X$ simultaneously for every fixed $J$.

Now take a dyadic block of $A$ in $(X,2X]$. We need uniformity for prefixes of this block since the input mass may concentrate near a moving cutoff. For each fixed integer $l\ge1$, consider all available prefixes whose sizes are
$$
m_j=\left\lfloor X^r(1+1/l)^j\right\rfloor\qquad (j=0,1,\ldots),
$$
also adjoining the full block if it has size at least $X^r$. This includes only $O_l(\log X)$ arrays per scale. The union of their bad-cell covers for a fixed test and tolerance still gives the dimension bound $2\sigma-r$ by summability; the extra logarithm does not change it. Off that limsup set, (S2)'s test comparison therefore converges uniformly over these arrays at each scale. The bounded-mass and approximation argument for (S3) is unchanged, and so is the interval comparison. Take the countable union over $l$ and the tests.

For every prefix of size $m'\ge X^r$, sandwich its count between the counts at adjacent grid sizes (including the full block as an upper endpoint). Their ratio is at most $1+1/l+o(1)$. Thus the limsup of the absolute error relative to $m'|J|/\log X$ is at most $1/l$, uniformly over such prefixes. Sending $l$ to infinity gives the relative asymptotic uniformly, with the equivalent main term $|J|\sum_{a\text{ in prefix}}1/\log a$. In particular the error in an incomplete block is charged to its **observed** size, not the size of its unseen tail.

## 3. Global asymptotic and exceptional dimension

Let $x\to\infty$ and sum over complete dyadic blocks and the last possibly incomplete block. On blocks or prefixes with fewer than $X^r$ inputs the total of both actual counts and proposed main terms is $O_J(x^r)$, since each $a$ permits only $O_J(1)$ integer outputs. This is $o(W_A(x))$ since $r<\tau$ and $W_A(x)\ge A(x)/\log x$. The remaining errors sum to $o(W_A(x))$ by the relative estimates just proved, ignoring a fixed finite initial range. This proves (S1) off a Hausdorff exceptional set of dimension at most $2\sigma-r$. Taking $r\uparrow\tau$ and in the unconditional case $\sigma\downarrow25/32$ proves the first assertion.

## 4. Packing dimension for eventual failure

Fix $\sigma,r$ as in Section 2 and a rational open interval $J$. On a sufficiently small neighborhood $W$ of each positive slope, with compact closure in $(0,\infty)$, one can cover the slopes there with no pair $a\in D_Y$, $q-\alpha a\in J$ at a chosen scale $Y$ by
$$
O\left(\frac{Y^{2\sigma}}{m_Y}(\log Y)^4\right)
\quad\text{intervals of length }O(1/Y) \tag{S4}
$$
as long as $m_Y\ge Y^r$ and $Y$ is large. To verify this without any assumption on where the inputs cluster, take $D_Y=A\cap(Y,2Y]$. For every $u_0\in[1,2]$ and a fixed central slope $\alpha_0$, choose $w_0$ with $-\alpha_0u_0w_0\in J$. Choose nonnegative smooth bumps $f,\psi$ positive at $u_0,w_0$, respectively, with supports so small that $-\alpha u w$ stays in a compact subinterval of $J$ throughout their product support when $\alpha$ is sufficiently close to $\alpha_0$. Use finitely many such pairs with the positive sets of $f$ covering $[1,2]$, a common sufficiently small $W$ and cutoffs $g$ as in Section 2. At large $Y$ any nonzero summand forces $q-\alpha a\in J$. The sum of the finitely many main terms is bounded below by a positive constant on $W$ uniformly over all empirical distributions of $u=a/Y$, by compactness. Thus the absence of a pair forces failure of at least one test with fixed positive tolerance. Apply (S2) and the local Lipschitz bound for the exponential map to obtain (S4).

Fix an input threshold $a_0$. We bound the upper box dimension of the slopes in $W$ with no such pair for any $a>a_0$. For every sufficiently large dyadic $X$ there exists a dyadic block $(Y,2Y]\subset [2,X]$ with $Y>a_0$ containing $m_Y\ge X^r$ inputs. Indeed $A(X)\ge X^{r'}$ eventually for any $r<r'<\tau$, and there are only $O(\log X)$ blocks. Necessarily $Y\to\infty$ by separation. Apply (S4) at that $Y$, refining each covering interval to $O(X/Y)$ intervals of length $1/X$. This costs at most
$$
O\left(\frac{X\,Y^{2\sigma-1}}{m_Y}(\log X)^4\right)
=O\left(X^{2\sigma-r}(\log X)^4\right),
$$
since $2\sigma-1\ge0$. This bound is valid at **every** sufficiently fine dyadic scale $1/X$, even when the sequence has large gaps. The upper box dimension is at most $2\sigma-r$.

Take a countable subcover in $W$, integer thresholds $a_0$, and rational open intervals $J$. Any interval of positive length contains such a rational interval. Countable stability and the upper box bound give packing dimension at most $2\sigma-r$, and taking the same limits as above finishes the proof.
