# Rare fixed-size deficits near the all-positive endpoint

Let $`q=1-p\downarrow0`$ after taking the large-size limit. In the recursive separable model let $`Z_p=D_p/\mathbf E D_p`$, where $`D_p`$ is the fixed-size longest-subsequence limit from [P5g](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/d91c67acd3553d9cb7e016c872d8412f7b0e637d/projects/monotone-subsequences-of-walks/p5g-separable-permutations.md).

**Theorem.** The finite measures $`q^{-1}(x-1)^2\operatorname{Law}(Z_p)(dx)`$ converge weakly to $`\tfrac12\,dx`$ restricted to $`[1/2,1]`$. In particular $`\operatorname{Var}(Z_p)\sim q/4`$. For a continuous compactly supported test function $`f`$ vanishing in a neighborhood of 1,
```math
 \frac{\mathbf E f(Z_p)}{q}\ \longrightarrow\
 \frac12\int_{1/2}^1\frac{f(x)}{(1-x)^2}\,dx .
```
This describes rare order-one deficits, not typical fluctuations or a uniform-in-size limit.

## Proof

Write $`X_p`$ for the unit-mean Yule stationary score, $`m_k=\mathbf E X_p^k`$, and $`h_k=\mathbf E\min(X_p,X'_p)^k`$ for independent copies. From the [endpoint proof](ENDPOINTS.md), $`X_p`$ tends in law to a mean-one exponential with a uniform exponential upper tail and $`\beta=1-q/2+o(q)`$. Therefore $`h_k\to k!/2^k`$. Independently, conditioning on the positive-geometric leaf count as in [the rare-positive proof, §4](RARE-POSITIVE.md) gives $`X_p\overset d=E_0^\beta Z_p/\Gamma(1+\beta)`$, with $`E_0`$ a unit exponential independent of $`Z_p`$. All moments below are finite by the upper tail and this product identity.

Differentiate stationarity on one Yule split. The event $`N_t\ge3`$ is $`O(t^2)`$ even weighted by $`N_t^k`$, which controls the $`k`$-th moment of the sum of iid leaf weights by convexity. Using $`\max(x,y)^k=x^k+y^k-\min(x,y)^k`$, the derivative gives, for integer $`k\ge2`$,
```math
 (k\beta-1)m_k=(1-q)\sum_{j=1}^{k-1}\binom{k}{j}m_jm_{k-j}-q h_k .
```
Since $`k\beta-1\to k-1`$, inductively $`m_k/k!=1+q u_k+o(q)`$, with $`u_1=0`$ and
```math
 (k-1)u_k=2\sum_{j=1}^{k-1}u_j+1-k/2-2^{-k}.
```
The unique solution is $`u_k=-\tfrac12\sum_{j=1}^{k-1}(k-j)/(j2^j)`$. To check it, $`u_2=-1/4`$; subtracting neighboring recurrence equations gives $`k(u_{k+1}-u_k)=u_k-\tfrac12+2^{-k-1}`$. For the proposed formula, writing $`S_k=\sum_{j=1}^{k-1}1/(j2^j)`$ yields $`u_k=-kS_k/2+(1-2^{1-k})/2`$ and $`u_{k+1}-u_k=-(S_k+1/(k2^k))/2`$, as required.

The gamma product identity and $`\psi(k+1)-\psi(2)=H_k-1`$, for the digamma function and the harmonic numbers, imply
```math
\begin{aligned}
 \mathbf E Z_p^k&=1+q c_k+o(q),\\
 c_k&=u_k+(k/2)(H_k-1)\\
    &=\frac12\sum_{j=1}^{k-1}(k-j)(1-2^{-j})/j
     =\frac12\int_{1/2}^1\frac{x^k-1-k(x-1)}{(1-x)^2}\,dx .
\end{aligned}
```
The last identity is the finite geometric-sum formula, with $`c_0=c_1=0`$ given by the same integral. Thus moment $`k`$ of $`q^{-1}(x-1)^2\operatorname{Law}(Z_p)(dx)`$ tends to $`c_{k+2}-2c_{k+1}+c_k=\tfrac12\int_{1/2}^1 x^k\,dx`$ for every integer $`k\ge0`$. Bounded masses and first moments imply tightness. The next higher moment bounds the tails in each moment limit uniformly. Any subsequential limit therefore has the displayed moments, which force support in $`[0,1]`$ by Markov's inequality as $`k\to\infty`$. Polynomial density then identifies it as the asserted measure. Testing by $`f(x)/(x-1)^2`$ proves the final claim.

See the [overview](README.md) for the model, equivalent network formulation, and literature comparison.
