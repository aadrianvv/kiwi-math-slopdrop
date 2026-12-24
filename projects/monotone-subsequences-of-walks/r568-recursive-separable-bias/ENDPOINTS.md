# Bias endpoints for increasing subsequences in the recursive separable model

The rare-positive bound uses only the two-sided exponent theorem in R056 §§1–2. The second-order near-all-positive expansion uses the stationary normalized Yule limit supplied by R013. See also the [sharper rare-positive asymptotic](RARE-POSITIVE.md).

**Proposition.** Let $`\beta(p)`$ be the exponent for the recursive separable permutations of Féray–Rivera-Lopez, with probability $`p`$ of a direct sum and $`1-p`$ of a skew sum. As $`p\downarrow0`$, with $`L=\log(1/p)`$,
```math
 \beta(p)=\frac{\log2}{L}+O\!\left(\frac{\log L}{L^2}\right).
```
In fact $`\beta(p)\ge(1-p)\log2/L`$ for every $`0<p<1`$. As $`q=1-p\downarrow0`$,
```math
 \beta(1-q)=1-\frac q2-\frac{\log(3/2)}4q^2+o(q^2).
```
The notation $`q`$ is used only for the negative-sign probability, not for a tree or queue size.

## 1. Positive signs rare

Use a continuous-time Yule tree starting from one leaf, each leaf performing an independent rate-one binary split, with independent signs. Score leaves with initial unit weight by combining subtrees by sum at a positive split and maximum at a negative split. If $`L_p(t)`$ is the score, then $`N_t`$ is positive geometric of parameter $`e^{-t}`$, independent of the embedded chain of uniform-leaf choices and signs. The two-sided exponent theorem of [R056/P5f, §2](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/d91c67acd3553d9cb7e016c872d8412f7b0e637d/projects/monotone-subsequences-of-walks/p5f-ultra-fat-tails.md) gives $`\mathbf E L_p(t)\asymp_p e^{\beta(p)t}`$. One can see the lower bound using a fixed positive probability $`N_t\ge e^t`$, and the upper by concavity of $`x^{\beta(p)}`$.

For each fixed real $`r\ge1`$, let $`M_r(t)=\mathbf E L_p(t)^r`$. Conditioning on the first split gives the derivative
```math
 M_r'(t)=p\mathbf E(X+Y)^r+(1-p)\mathbf E\max(X,Y)^r-M_r(t)
 \le[1+p(2^r-2)] M_r(t)
```
for independent $`X,Y`$ of law $`L_p(t)`$. Continuity and differentiation follow from the first-split convolution, since on compact time intervals the total leaf count has uniformly bounded moments of every fixed order. Here $`(X+Y)^r\le2^{r-1}(X^r+Y^r)`$ and $`\max(X,Y)^r\le X^r+Y^r`$. Jensen then gives
```math
 \beta(p)\le [1+p(2^r-2)]/r .
 \tag{1}
```
For $`L\to\infty`$ take $`r=(L-\log L)/\log2`$, eventually $`r\ge1`$. This gives the asserted upper estimate.

For a lower bound, for each new retained root search its entire actual subtree until the very first positive split, at age $`\tau`$. No earlier split in that search is positive. Retain the path to the first positive split, choosing the corresponding single branch at each of its negative ancestors, and retain both freshly born children at that positive split. Restart independently at those children. This defines a binary renewal branching process whose lifetimes are iid copies of $`\tau`$: at the first marked split both child processes are fresh by independence of the Yule clocks and marks (equivalently the strong Markov property of each finite Yule history). Its live particles at time $`t`$ give a legitimate increasing subsequence in the actual tree: in each not-yet-replaced retained root choose any one descendant leaf at time $`t`$, and across already replaced roots concatenate the resulting chains at their designated positive splits. Lost siblings at negative splits are never reused.

Given the physical leaf count $`N_t`$, the probability that every split up to $`t`$ is negative is $`(1-p)^{N_t-1}`$. Thus
```math
 \Pr(\tau>t)=\frac1{1-p+pe^t},\qquad
 \mathbf E\tau=\frac{\log(1/p)}{1-p}.
```
Let $`Z(t)`$ be the number of live retained particles and $`m(t)=\mathbf E Z(t)`$. The independence just described gives the renewal equation
```math
 m(t)=\Pr(\tau>t)+2\int_{[0,t]}m(t-u)\,dF_\tau(u).
```
For $`s>\beta(p)`$, $`m(t)\le\mathbf E L_p(t)\le C_p e^{\beta(p)t}`$, so its Laplace transform at $`s`$ is finite. The renewal equation by Tonelli then forces $`2\mathbf E e^{-s\tau}<1`$ because its additive term has strictly positive transform. Letting $`s`$ decrease, $`\beta(p)`$ is at least the unique positive $`\lambda`$ with $`2\mathbf E e^{-\lambda\tau}=1`$. Jensen at $`s=(\log2)/\mathbf E\tau`$ shows $`\lambda\ge(\log2)/\mathbf E\tau`$, proving the claimed nonasymptotic lower bound.

## 2. All-positive limit and uniform distance of normalized laws

Let $`T_t^{(p)}`$ denote the Yule weighted score operator, iid leaf weights with specified law. By [R013/P5g](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/d91c67acd3553d9cb7e016c872d8412f7b0e637d/projects/monotone-subsequences-of-walks/p5g-separable-permutations.md), $`e^{-\beta(p)t}L_p(t)`$ converges in law and moments to a positive finite variable. Write $`X_p`$ for that law normalized to mean one. The branching law on each fixed top Yule tree and passage to the limit in its finitely many iid descendant scores yield
```math
 T_t^{(p)}X_p\overset d=e^{\beta(p)t}X_p
 \tag{2}
```
for each fixed $`t\ge0`$. The second moments of $`X_p`$ are bounded uniformly in $`p`$: the R056 positive geometric horizon NBU inequality gives
```math
 \Pr(L_p(t)\ge k)\le 2^{-\lfloor k/\lceil2\mathbf E L_p(t)\rceil\rfloor},
```
with $`\mathbf E L_p(t)\ge1`$. Normalizing by this mean, it gives a uniform exponential upper tail (for example $`2^{1-x/3}`$ at $`x\ge0`$); pass to the limiting law using open tails. In particular all fixed moments are uniformly bounded.

Define $`h_p=\mathbf E\min(X_p,X_p')`$, where the prime means an iid copy. Differentiating the mean in (2) at $`t=0`$ by the one-split formula gives exactly
```math
 \beta(p)=1-q h_p,\qquad 0\le h_p\le1,\qquad q=1-p.
 \tag{3}
```
The derivative uses $`\mathbf E N_t1_{N_t\ge3}=O(t^2)`$ and the finite input mean, so later splits contribute no first-order term.

Let $`E`$ be a unit exponential law. Couple $`T_t^{(p)}X_p`$ and $`T_t^{(1)}X_p`$ with the same random physical tree and leaf weights. The all-positive operator gives the sum of all leaf weights and dominates the former pathwise. Putting
$`A=e^{-t}T_t^{(p)}X_p`$ and $`B=e^{-t}T_t^{(1)}X_p`$, we have $`A\le B`$, $`\mathbf E A=e^{-(1-\beta(p))t}`$, $`\mathbf E B=1`$, and $`e^{(1-\beta(p))t}A`$ has law $`X_p`$. Thus
```math
 W_1(X_p,B)\le2(1-e^{-(1-\beta(p))t})\le2qt.
```
Also $`e^{-t}T_t^{(1)}E`$ has law $`E`$, by the positive geometric mixture of sums of iid exponential variables. Couple the $`X_p`$- and $`E`$-inputs independently at each leaf, with the same physical tree. Each paired difference has mean zero, so the squared norm of their scaled sum has expectation $`e^{-t}\mathbf E(X_p-E)^2\le C e^{-t}`$. It follows that
```math
 W_1(X_p,E)\le2qt+C e^{-t/2}=O(q\log(1/q))
 \tag{4}
```
on choosing $`t=2\log(1/q)`$. No matching of $`X_p`$ to $`E`$ with a special finite-dimensional density is required. In particular $`h_p\to1/2`$, either by the Lipschitz bound for $`\min`$ under iid pairs of couplings or by uniform integrability.

Write $`\Delta_p(x)=\Pr(X_p>x)-e^{-x}`$ for $`x\ge0`$. The one-dimensional quantile formula gives $`\int|\Delta_p|=W_1(X_p,E)`$. If $`\Delta_p(x)>a>0`$, then $`a<x`$, because $`1-e^{-x}\le x`$. On the interval of length $`a/2`$ just to the left of $`x`$, its value remains at least $`a/2`$ by monotonicity of the first survival function and the Lipschitz bound on the exponential. If $`\Delta_p(x)<-a`$, use the interval just to the right. Thus $`\|\Delta_p\|_\infty\le2W_1^{1/2}`$ and
```math
 \int_0^\infty\Delta_p(x)^2\,dx=O((q\log(1/q))^{3/2})=o(q).
 \tag{5}
```

## 3. Exact Laplace linear response

Let $`G_p(s)=\mathbf E e^{-sX_p}`$ and $`H_p(s)=\mathbf E e^{-s\max(X_p,X_p')}`$. The all-positive limiting functions are
```math
 G_*(s)=\frac1{1+s},\qquad H_*(s)=\frac2{(1+s)(2+s)}.
```
Differentiate (2) at $`t=0`$ for this bounded test to get
```math
 \beta(p)sG_p'(s)=G_p(s)^2-G_p(s)+q(H_p(s)-G_p(s)^2).
```
Subtract the all-positive equation, writing $`d_p=(G_p-G_*)/q`$:
```math
 \beta(p)s d_p'=(G_p+G_*-1)d_p+B_p(s),\qquad
 B_p(s)=H_p(s)-G_p(s)^2+h_p\,sG_*'(s).
 \tag{6}
```
For $`0\le u\le1`$, $`B_p(u)=O(u^2)`$ uniformly as $`p\uparrow1`$. Indeed the linear term in $`H_p-G_p^2`$ is $`h_p u`$ because the expected maximum is $`2-h_p`$, and $`uG_*'(u)=-u+O(u^2)`$. All remainder terms are bounded by uniform second moments. For each fixed $`p`$, $`d_p(u)=O_p(u^2)`$ by unit means. This latter bound is important: just using $`d_p(0)=0`$ does not fix the homogeneous solution at the regular-singular point $`s=0`$.

For $`0<s\le1`$ and $`\beta(p)\ge3/4`$, integrating (6) from a positive cutoff and taking it to zero gives
```math
 d_p(s)=\int_0^s\frac{B_p(u)}{\beta(p)u}
   \exp\left\{\int_u^s\frac{G_p(v)+G_*(v)-1}{\beta(p)v}\,dv\right\}du .
 \tag{7}
```
The initial term is $`O_p(u^2)(s/u)^{1/\beta(p)}`$ and vanishes. The integrand is bounded in absolute value by $`C u(s/u)^{4/3}`$, since $`G_p,G_*\le1`$; this is integrable with a uniform constant. Equations (3)–(4) give $`\beta(p)\to1`$, $`G_p\to G_*`$, $`H_p\to H_*`$, $`h_p\to1/2`$. Dominated convergence in (7) therefore gives $`d_p(s)\to A(s)`$, solving
```math
 s A'(s)=(2G_*(s)-1)A(s)-\frac{s^2}{2(1+s)^2(s+2)}
```
with the zero-cutoff integral in (7). Its homogeneous solution is a constant multiple of $`J(s)=s/(1+s)^2`$, and direct integration gives
```math
 A(s)=-\frac{s}{2(1+s)^2}\log(1+s/2).
```
In particular $`A(1)=-\log(3/2)/8`$. Finally
```math
 \begin{aligned}
 h_p &=\int_0^\infty (e^{-x}+\Delta_p(x))^2\,dx\\
     &=\frac12-2(G_p(1)-G_*(1))+\int_0^\infty\Delta_p(x)^2\,dx\\
     &=\frac12+\frac{\log(3/2)}4q+o(q),
 \end{aligned}
```
where $`\int e^{-x}\Pr(X_p>x)\,dx=1-G_p(1)`$. Substitution into (3) gives the stated second-order expansion.

## Source and priority scope

The model is [Féray–Rivera-Lopez](https://arxiv.org/abs/2306.04278), especially their Proposition 4.2 (uniform root split). [Pemantle–Peres, 2017, §7](https://alea.math.cnrs.fr/articles/v14/14-18.pdf#page=9) asks for the exponent in the fixed **fair-sign** walk, not these bias endpoints. [Adhikari–Borga–Budzinski–Da Silva–Sénizergues, Theorem 1.1](https://arxiv.org/abs/2506.19123) derive a different bias-dependent exponent for **Brownian** separable permutons (their $`\alpha(p)\to1/2`$ as $`p\downarrow0`$), and name the recursive separable model in §1.3 only as a possible future application. Bounded primary/preprint search did not locate these endpoint formulas for the recursive model. The near-all-positive expansion is conditional only on the already reviewed R013 result as an input; it needs no unproven hypothesis about a real stable-increment model or any numerical certificate.
