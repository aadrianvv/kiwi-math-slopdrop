# Sharp adaptive partial coverage at and above the square scale

Companion to [INTERNAL-SPLIT](INTERNAL-SPLIT.md). This strengthens the covering result. The proof uses the fixed-precision good-sample property and occupancy comparison (31) of that manuscript.

## 1. The optimum

Let $L$ be any deterministic Latin square of order $n$, and $S$ a uniform $k$-subset of its rows. Put $m=n/k$. For an integer budget $t$ write
\[
    A_t(S)=\max_{T:\,|T|\le t} \frac{|L(S,T)|}{n}.
\]
The choice of columns $T$ may depend on the whole sample. Fix any ordering of the columns before sampling, and let $T_t$ be its first $t$ columns.

**Theorem.** For any fixed $K>0,\ \epsilon>0$ there exists $\delta=\delta(K,\epsilon)>0$ such that whenever
\[
              k^2/\log k\le n\le k^{2+\delta},
\]
with probability $1-O_{K,\epsilon,A}(k^{-A})$ for every fixed $A>0$, simultaneously for every integer $0\le t\le K m$,
\[
  1-e^{-t/m}-\epsilon
    \ \le\ \frac{|L(S,T_t)|}{n}
    \ \le\ A_t(S)
    \ \le\ 1-e^{-t/m}+\epsilon .                                  \tag{A}
\]
All bounds are uniform over the indicated orders, the fixed square and the predetermined ordering, not simultaneous over choices of squares or orderings after sampling. In particular, if $n\ge k^2/\log k$ and $n\le k^{2+o(1)}$, then
\[
   \sup_{0\le u\le K}
       |A_{\lfloor um\rfloor}(S)-(1-e^{-u})|
                        \longrightarrow0
\]
in probability and in mean. Indeed $m\to\infty$ and the limiting function is 1-Lipschitz. The positive power interval for a fixed tolerance in (A) is **not** asserted independent of that tolerance.

There is also a capped-multiplicity version in §4. Write $f_{S,T}(y)$ for the number of witnesses to $y$ in $S\times T$, $\mathbb E_y$ for the average over all symbols, and $P_a$ for a Poisson variable of mean $a$. Then (A) remains true simultaneously for the replacements
\[
   \frac{|L(S,T)|}{n}\ \mapsto\ \mathbb E_y\min(f_{S,T}(y),r),
       \qquad 1-e^{-t/m}\ \mapsto\ \Phi_r(t/m),
       \qquad \Phi_r(a)=\mathbb E\min(P_a,r),
\]
for every integer $r\ge1$, with the maximum taken for the corresponding score. Here $r=1$ is exactly (A). These are averages of capped multiplicities, not assertions that every post-selected set has Poisson occupancy.

## 2. Sharp upper bound for coverage

We spell out what is used from the companion. One can enlarge $K$ to at least 1. Choose the odd $J_0$ in (9) so large that
\[
       \sum_{i=0}^{J_0}(-z)^i/i!\ \ge\ e^{-z}-\epsilon/4
                           \qquad (0\le z\le K)                \tag{B}
\]
as well as (9), and put $h=J_0+1$. For the capped conclusion we will further increase $J_0$ by a fixed amount before starting. Take the associated good-sample property of §5 at precision $D\ge h+2$.

If no fixed $D$ suffices for the sharp upper bound on good samples for all sufficiently large $k$ throughout that precision's range, take the diagonal sequence of good-sample counterexamples in §6, with $D\to\infty$ and $k$ arbitrarily large at each $D$. Choose the witnessing set $T$ of size at most $K m$ and put $\lambda_k=|T|/m$. We may assume its actual covered fraction exceeds $1-e^{-\lambda_k}+\epsilon$, since the proposed upper bound is increasing in the budget.

**No covering assumption is needed through (31).** In §5 start with any $T$ of size at most $K m$; the selection and every test use only this size bound and the sample properties. In (21) omit the single inference $X+Y\ge1$. The factorial comparisons, tail bounds, nested deletions and reduced-incidence identity through (31) are unchanged. Thus on a subsequence the captured and residual occupancies $(X_k,Y_k)$ at a uniform symbol converge in law to $(X,Y)$, with $\lambda_k\to q+v$, and
\[
   \mathbb E(X)_i=q^i\quad(1\le i\le J_0),\qquad
   \nu_{k,0}\Rightarrow v\,\mathcal L(X,Y).
\]
The finite measures $\nu_{k,0}$ are those of (30), with weight $c^{X_k+Y_k}$ and $c\to1$.

For every bounded nonnegative function $\phi(x,y)$ decreasing weakly in each coordinate, this implies
\[
           v\,\mathbb E\phi(X,Y)
            \ \ge\ \mathbb E[Y\,\phi(X,Y-1)].                  \tag{C}
\]
The term at $Y=0$ means zero. In fact each of the $Y_k$ residual incidences at a symbol has a mark $(X^-_x,Y^-_{x,0})\le(X_k,Y_k-1)$ coordinatewise. Therefore the integral of $\phi$ against (30) for $r=0$ is at least
$\mathbb E_y[Y_k c^{X_k+Y_k}\phi(X_k,Y_k-1)]$.
Restrict this lower bound first to $X_k+Y_k\le M$, pass to the limit on the finite range, and let $M\to\infty$. No moment convergence of the original uncapped residual incidences is being assumed.

Set $g(z)=\mathbb E[\mathbf1_{\{X=0\}}z^Y]$ for $0\le z\le1$, with $0^0=1$. In (C) take $\phi(x,y)=\mathbf1_{\{x=0\}}z^y$ for $0<z<1$. Then $g'(z)\le v g(z)$, so $e^{-vz}g(z)$ is nonincreasing. Continuity at the endpoints gives, using odd inclusion-exclusion and (B),
\[
  \Pr(X+Y=0)=g(0)\ \ge\ e^{-v}g(1)
             \ \ge\ e^{-v}(e^{-q}-\epsilon/4)
             \ \ge\ e^{-(q+v)}-\epsilon/4.
\]
This contradicts the counterexamples by convergence on the discrete state space. Some fixed $D$ therefore suffices, with exponent $\delta_D>0$ as in the companion. The negligible failure probability is precisely that of the good-sample property. This proof does not require independent limiting occupancies or a common set of deleted rows.

## 3. Matching predetermined columns

For fixed $t,y$, $F=f_{S,T_t}(y)$ is hypergeometric with population $n$, $t$ marked items and $k$ draws, by the Latin property. In particular,
\[
      \Pr(F=0)=\frac{\binom{n-t}k}{\binom nk}
                    =e^{-t/m}+o(1)
\]
uniformly for $t\le Km$, by the product formula and $t/n\le K/k,\ k/n=o(1)$. More generally for every fixed $j$,
\[
     \mathbb E(F)_j
        =\frac{(k)_j(t)_j}{(n)_j}
        =(t/m)^j+o(1),\qquad
     \mathbb E(F)_j\le K^j .
\]
For $j>n$ use zero for the factorial moment. The estimates are uniform by expanding the fixed falling factorials, or separating bounded $t$ and $t\to\infty$. Binomial inversion now gives convergence in total variation to the law of $P_{t/m}$ uniformly: the series for the probability of value $i$ uses terms $(-1)^{j-i}\binom ji\mathbb E(F)_j/j!$ for $j\ge i$, and summing the absolute majorants over $i,j$ gives at most $e^{2K}$. In particular the expected capped scores are $\Phi_r(t/m)+o(1)$ for every fixed $r$.

Expose a uniform ordered list of the $k$ distinct rows. Replacing one row changes any one capped score by at most $2t/n$ since the function $a\mapsto\min(a,r)$ is 1-Lipschitz. Conditional on a fixed prefix, completions from two possible next values can be coupled by transposing those two row labels in the unexposed part including the next row. The final row sets differ by at most one replacement. Thus each Doob martingale increment has conditional range of length at most $2t/n$. The variance is at most $k(t/n)^2\le K^2/k$ and the tail at any fixed positive tolerance is $\exp(-\Omega_K(k))$ with the implicit constant also depending on the tolerance, by the bounded-differences martingale inequality. This allows a union over every $t$ and any fixed number of caps. The zero budget is deterministic. For fixed $K$ these statements also hold when $\delta\le1$ is arbitrary, independently of the upper-bound proof.

## 4. Simultaneous capped scores

Fix an integer $R$ with $K^2/R<\epsilon/4$. For $r\ge R$ the adaptive upper bound is automatic:
\[
  \mathbb E_y\min(f_{S,T},r)\le |T|/m,\qquad
  a-\Phi_r(a)=\mathbb E(P_a-r)_+\le a^2/r \quad (0\le a\le K).
\]
For predetermined columns the matching lower bound at cap $R$ therefore implies that for all larger caps with an extra loss of at most $\epsilon/4$; use tolerance $\epsilon/2$ for the finitely many predetermined caps in §3.

For $1\le r\le R$, suppose the adaptive bound fails on good samples in the same manner as in §2. We may pass to a subsequence with $r$ fixed. Enlarge the odd $J_0>R$ beforehand to satisfy also
\[
                    R(2K)^{J_0}/J_0!<\epsilon/4.
\]
Run the same compactness argument to obtain (C). Write $a_r(u)=\min(u,r)$ and define, with independent auxiliary draws conditional on $(X,Y)$,
\[
       H(s)=\mathbb E\,a_r(X+\operatorname{Bin}(Y,s)+P_{v(1-s)}),
                        \qquad 0\le s\le1.
\]
Let $\phi_s(x,y)=\Pr\{x+\operatorname{Bin}(y,s)+P_{v(1-s)}<r\}$. This function is nonnegative, bounded and decreasing weakly in each coordinate by coupling the Bernoulli trials. Differentiating the finite binomial expansion for each $Y$ and the Poisson series gives
\[
             H'(s)=\mathbb E[Y\phi_s(X,Y-1)]
                       - v\,\mathbb E\phi_s(X,Y)\ \le\ 0
                              \qquad (0<s<1).
\]
Indeed the forward difference of $a_r$ is the indicator of values below $r$. The derivative under the outer expectation is bounded by $Y+v$, integrable by (21) and the original first moment bound. Endpoint continuity follows by bounded convergence. Thus
\[
             \mathbb E\min(X+Y,r)\le\mathbb E\min(X+P_v,r).
\]

To compare $X$ with $P_q$, for each $0\le i<R$ the two probabilities of value $i$ lie between the same two consecutive alternating sums ending at $J_0-1,J_0$ in the inversion formula of §3. This follows pointwise by multiplying the usual alternating binomial bounds for $\mathbf1_{\{x-i=0\}}$ by $\binom xi$ when $x\ge i$, and taking expectations using the matching factorial moments. The gap is $\binom{J_0}i q^{J_0}/J_0!$. Conditional on $X=i$, the deficit $r-\min(i+P_v,r)$ vanishes for $i\ge r$ and is at most $R$. Consequently
\[
   \mathbb E\min(X+P_v,r)
        \le \mathbb E\min(P_q+P_v,r)+R(2K)^{J_0}/J_0!
        \le \Phi_r(q+v)+\epsilon/4
\]
with independent Poisson variables. Boundedness of the capped score and continuity of $\Phi_r$ give the contradiction. This proves the simultaneous assertion by the same fixed-precision argument: the score bound for each actual size also holds with any larger budget $t$ since $\Phi_r$ is nondecreasing.

Equivalently, simultaneous optimality up to $\epsilon$ holds for all scores $\mathbb E_y a(f_{S,T}(y))$ with $a(0)=0$ and increments $b_j=a(j)-a(j-1)$ nonincreasing in $[0,1]$. Replace $\Phi_r(\lambda)$ by $\mathbb E a(P_\lambda)$. Indeed
\[
              a(x)=b_\infty x+\sum_{r\ge1}(b_r-b_{r+1})\min(x,r)
\]
with nonnegative coefficients of sum $b_1\le1$, and the linear score is deterministic at each budget. The same predetermined nested column sets attain the matching lower bounds, so taking suprema of the individual terms loses nothing at the stated error scale.

## 5. Relation to earlier results

[Bollobás–Janson–Riordan, Question 7.4](https://arxiv.org/pdf/0910.3815#page=21) and [Green, Problem 39](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=20) ask about full covering by translates. At the prime square-root scale, [OMA PR 205595](https://github.com/lefttosolve2/open-math-agents/pull/205595), building on Jordan, already rules out every fixed covering budget and its proof gives a [positive uniform hole fraction](https://github.com/lefttosolve2/open-math-agents/blob/c70e741b19106c9e4910a52525dc00bef7933e9f/proofs/Green39.green_39.variant_theta.lean#L9671-L9694) depending on the budget. The new comparison here is the sharp value $e^{-t/m}$ of that hole fraction, including optimality simultaneously over concave scores with bounded increments and validity for arbitrary fixed Latin squares in the stated range. Predetermined columns have the elementary Poisson limit in §3; the main point is that adapting to the random rows cannot improve it at this scale. This does not resolve the logarithmic-order question for the minimum budget for full coverage.

Two related tools are known. [Barman–Fawzi–Fermé, Theorem 1](https://arxiv.org/pdf/2010.00970#page=2) use the Poisson concavity ratio for worst-case approximation, not the conditional adaptive optimum for a fixed square. [Daly, Lemma 1.1 and Theorem 2.2](https://arxiv.org/pdf/1504.06493#page=2) use binomial thinning and Poisson immigration for a one-variable comparison in a different dependence regime. The new input here is the marked inequality (C).

## 6. The dense regime and the hypergeometric benchmark

For all $k\le n\le k^{2+\delta(K,\epsilon)}$, the same simultaneous assertion holds with the benchmark $\mathbb E a(F_{n,k,t})$, where $F_{n,k,t}$ is hypergeometric with population $n$, $t$ marked and $k$ draws. Thus in the sparse case $n/k\to\infty$ the sharp Poisson profile needs no lower endpoint. For clarity, this gives the additive-error optimum of each score at each budget, matched by the same nested predetermined column sets, **not** a two-sided assertion for every adaptive choice.

Indeed, enlarge $K$ to at least 1 and fix $C>100K^3(1+\epsilon^{-2})$. On the range $n\ge k^2/(C\log k)$, the companion proofs apply with tolerance $\epsilon/2$ and an arbitrary fixed multiplier $C$ of the logarithm: distinctness costs at most $k^C$, the bound on the mean number of repeats in §3.2 becomes $C\log k$, the matching tail in (3) uses $k^2/n\le C\log k$, and $m\ge k/(C\log k)$ suffices for all listed positive-power estimates. These replacements leave negligible failure probabilities negligible; no exponent condition changes. In §3 the hypergeometric-to-Poisson comparison is uniform for all caps as well: for large $R$, both uniform losses at caps $r\ge R$ compared with the common mean $t/m$ are at most $K^2/R$ by their second falling factorial moments. Thus the stated benchmark change costs at most $\epsilon/2$ eventually.

When $n\le k^2/(C\log k)$, for each fixed $T$ of size $t\le Km$ and each cap $1\le r\le k$, §3's transposition coupling gives tails at tolerance $\epsilon$ about the exact hypergeometric mean at most $2\exp(-\epsilon^2 k/(2K^2))$. The log-count of all these tests is at most $(Km+1)\log n+O(\log k)\le (2K/C+o(1))k$. The union bound now suffices even for **every** $T$; larger caps simply give a linear score. Nondecreasing concave scores follow from the same mixture of caps and the benchmark increases with $t$ by nested marking. This proves the corollary. In particular, whenever $n/k\to\infty$, §3's factorial-moment proof and the second-moment cap bound give uniform Poisson replacement throughout both ranges. For dense $k/n$ the hypergeometric benchmark generally cannot be replaced by Poisson. For $n=k$, every symbol occurs exactly $t$ times and the hypergeometric benchmark is the point mass at $t$.
