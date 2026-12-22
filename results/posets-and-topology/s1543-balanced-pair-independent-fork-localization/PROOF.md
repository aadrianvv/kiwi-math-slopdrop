# An actual balanced pair after a fork: independent head components

This is a localization theorem for a strict balanced pair in the stated width-free fork subclass. The global strictness conclusion is not claimed new: Andres Aguilera, arXiv:2612.27594 (submitted 16 December 2026), proves the full equality classification and a uniform gap above 1/3, with Lean proof. The distinct content here is an explicit choice set of at most the initial vertices, heads and two immediate contenders, and the head-only counterexample. The input is a structural condition on the continuation, not a width cut or an upper bound on the number of potential competing minima. For the collective first-hit gap with no independence assumption see the [companion fork note](supporting/balance-equality-fork.md).

Let a finite poset begin with three elements $x,y,z$ inducing $x\prec z$ and $y$ isolated. On the other elements suppose
\[
           T=T_0\sqcup T_1\sqcup\cdots\sqcup T_h
\]
is a disjoint sum, with no restriction on $T_0$ (possibly empty). For $1\le i\le h$ take $T_i$ with a unique minimum called its head. Partition these $h>0$ heads into classes $A,B$. Heads in $A$ lie above $x,y$ and not $z$; heads in $B$ above $x,z$ and not $y$. Every other element of $T$ lies above all three. No element of $T$ lies below any of the three. The $T_i$ for $i>0$ can have arbitrary interiors subject to one local condition: after its head is removed, a component of largest size among $T_1,\ldots,T_h$ has at most two minimal points. It suffices to assume this for **one** largest component.

**Theorem.** Under these hypotheses there is a fixed pair whose two orientations each have probability strictly greater than $1/3$ in a uniformly random linear extension. A pair can be found among the three initial points, the heads, and the at most two contenders immediately after the chosen largest head in its own component.

The two-contender condition may also be dropped **conditional on** the near-threshold minima theorem of [Heilman, Appendix B.1.1](https://hexagonmath.org/pdf/2612.02085v2#page=55): internal extensions after a head retain their uniform law, so if that residual has three or more minima, the cited theorem supplies a strict pair in the residual. In this conditional statement the final pair need not be among the listed contenders.

## 1. Independent merge and the tilt

Assume no indicated strict comparison exists. Let $N=|T|$. Use a uniform extension of $T$ and let $U,V$ be the initial lengths consisting only of $A$ and only of $B$ respectively. Write $u=\mathbb E U,v=\mathbb E V$. There are $1+U$ ways to start $yx$, the same number for $xy$, and $1+V$ ways to start $xz$. These exhaust all extensions. The starts $yx$ and $xz$ respectively realize $y$ before $x$ and $z$ before $y$. The former has probability strictly below $1/2$. The full law on $T$ is tilted by $(3+2U+V)/(3+2u+v)$.

Before using either of the two comparisons, we record a general consequence of this tilt. The uniform $T$ order is a uniform shuffle of component indices with their respective sizes; each component's internal order is independently uniform. A run in either class means a succession of distinct components in that class. In particular, the tilt is independent of every internal order. Within each class the component sizes decrease, in descending order, by a factor **strictly greater than two** at each step. Indeed for any two same-class sizes $i\ge j$ the uniform head comparison probability is $p=i/(i+j)$. Under the tilt, decompose each run by the indicators of length at least $k$. Conditional on a prescribed class-run of length at least $k$, the probability is a mixture of $p$ and $1/2$: neither component used gives $p$, both used gives $1/2$ by symmetry of the prefix order, and with exactly one used the respective chances are proportional to $i,j$ by the shuffle rule, whenever that event is possible. The $1/2$ weight is positive for two heads in the same class by the two-step event. Hence $i\le2j$ would give a strict comparison.

It follows that $v<3$. This is immediate with at most one $B$-head. Otherwise ignore every component outside the $B$-side; this can only lengthen its initial run. Let $n_B$ be the remaining size, and $b_1>n_B/2$ the largest size, with $b_1\ge2$. The initial run stops before the second occurrence of that component. The expected rank of this occurrence is $2(n_B+1)/(b_1+1)<4$, by the uniform shuffle (the $b_1+1$ gaps between and outside its index occurrences have equal means). Thus $\Pr(xz)=(1+v)/(3+2u+v)<2/3$. With no strict comparison, the starts $yx$ and $xz$ each have probability at most $1/3$, as does the start $xy$ by symmetry with $yx$. They are equal, and $u=v=r$. Since $h>0$, both groups are nonempty. The law of the restricted $T$ order under the original poset is its uniform law tilted by $(3+2U+V)/(3+3r)$.

If $\rho$ is the total size of some subfamily of marked components divided by $N$, the expected initial run using only its heads lies between $\rho$ and $\rho/(1-\rho)$. Indeed the first success has probability $\rho$ and the remaining eligible fraction can only decrease after a success. Thus the group fractions $\alpha,\beta$ satisfy
\[
  \alpha,\beta\le r\le\min\{\alpha/(1-\alpha),\beta/(1-\beta)\},
   \quad r\le1,\quad \alpha,\beta\le(\sqrt5-1)/2.
\]
Use $\alpha+\beta\le1$ for the last two estimates.

## 2. Two largest heads

Choose the stipulated largest marked component, size $i$, and the largest from the opposite class, size $j$. For this comparison write $\alpha$ for the fraction of the $i$-side and $\beta$ for the other. Put $t=j/i$, so
\[
             t>\frac{\beta}{2\alpha}\ \ge\ \frac{1}{2(1+\alpha)}>3/10.
\]
Let $u_0,v_0$ be the expected initial runs in the respective classes after forbidding the chosen heads, still shuffling the full population. Thus $c=r-u_0$ and $d=r-v_0$ are the respective sums over $k$ of the probability of a successful $k$-prefix including the designated head. For $p=1/(1+t)$ the tilted probability $P$ that the $i$-head wins is
\[
         P=p+\frac{\lambda(1-p)c-\mu p d}{3(1+r)},                 \tag{1}
\]
where $\lambda,\mu$ are $2,1$ in some order. This follows by conditioning on each run-prefix, which either determines the comparison or leaves both components untouched. In particular
\[
       P>p(1-2r/(3(1+r)))\ge1/3,\qquad P\le p+(1-p)/3 .
\]
Thus $P\ge2/3$. Using the more favorable coefficients $2,1$ in (1) gives
\[
                    2t(1+u_0)\le 1+v_0.                          \tag{2}
\]

In fact $t<5/8$. To see this suppose otherwise. Writing $a,b$ for the fractions in each class outside the chosen head components, we have $a,b<(\sqrt5-1)/4$. Thus $v_0\le b/(1-b)<1/\sqrt5$. From (2),
\[
 v_0\ge1/4+(5/4)u_0,\qquad 0\le u_0<4/25,\qquad b\ge1/5 .
\]
Consequently $i/N\le32/65$ and $N\ge4$ (there is a smaller component on the $j$-side, so $j\ge2$).

For each head, express the chance of a successful $k$-prefix containing it as $k$ times the chance of such a prefix with this head first. The remaining $k-1$ draws in the latter event use the other components of its side, leaving population $N-1$. The geometric bound for the $i$-side and the unchanged-or-increased chances for any prescribed successful word on the $j$-side give
\[
  c\le \frac{i}N (1-4u_0/3)^{-2},\qquad
  d\ge \frac{j}N (1+2v_0).
\]
Here $a\le u_0$ and $N/(N-1)\le4/3$. For the lower bound use $k\ge2$ on all nonempty remaining words. Hence
\[
 c-d\le {32\over65}\left[(1-4u_0/3)^{-2}-
                   {5\over8}\left({3\over2}+{5\over2}u_0\right)\right]<1/4 .
\]
For the last inequality check the two endpoints $0,4/25$ by convexity (the bracket is positive). This contradicts $c-d=v_0-u_0\ge1/4$, giving the claim.

## 3. Crossing the threshold with a single contender

We have $i>j$, so the $i$-component after its head is nonempty. Choose a remaining minimal point $v$ with first probability at least $2/3$ in that residual. Such a point exists: if there are two minima their mutual comparison gives the first probability and, by independence, either this is already a strict pair or one wins with probability at least $2/3$.

Write $L$ for the rank of $v$ in this residual. Then $\Pr(L>k)\le(1/3)^k$: the probability of choosing a still-available minimum next cannot decrease after deleting a different minimum. For example this follows from $e(R)e(R-\{u,v\})\ge e(R-u)e(R-v)$ for minima $u,v$, by positive association in the exponential order cone as in the collective first-hit note or [Heilman, §2.1](https://hexagonmath.org/pdf/2612.02085v2#page=4). The rank $L$ is independent of the shuffle. Conditioning as in (1) gives the tilted probability of $v$ before the $j$-head as
\[
       P\ \mathbb E\prod_{\ell=1}^{L}{i-\ell\over i+j-\ell}.        \tag{3}
\]
Indeed a tested run including the $j$-head gives zero, and one including the $i$-head leaves $i-1$ against $j$ in uniform shuffle; if neither was included, first require the $i$-head win and apply the same rule. Formula (3) is strictly below
\[
                  {1+t/3\over(1+t)^2}<2/3\qquad(t>3/10).
\]

The expectation in (3) is strictly above $1/2$. Here is an exact small arithmetic check. By the geometric domination it is bounded below by
\[
       G(i,j)=\sum_{k=1}^{\min(8,i-1)}
                  {2\over3^k}\prod_{\ell=1}^k {i-\ell\over i+j-\ell}.
\]
For $i\ge21$ compare termwise to $G(21,105/8)>1/2$, using $j/i<5/8$. For $2\le i\le20$ the only failures of $G(i,j)>1/2$ with $3/10<j/i<5/8$ are
\[
         (2,1), (4,2), (5,3), (7,4), (10,6), (13,8).
\]
The following integer-rational check reproduces the list.

```python
from fractions import Fraction as F
def G(i,j):
    q = 0
    for k in range(min(i-1,8),0,-1):
        q = F(i-k)/(i+j-k)*(2+q)/3
    return q
assert G(21,F(105,8))>F(1,2)
print([(i,j) for i in range(2,21) for j in range(1,i+1)
       if 3*i<10*j and 8*j<5*i and G(i,j)<=F(1,2)])
```

For $j=1,2$ the $j$-side has no smaller component, so $r=j/N<i/N$, impossible. In the last four cases the possible other sizes on the $j$-side are bounded coordinatewise by $(1),(1),(2),(3,1)$, respectively. Their total sizes are thus at most $s=1,1,2,4$. Therefore $v_0\le b/(1-b)\le s/(i+j)<2t-1$ in each case, contrary to (2). Thus (3) exceeds $1/3$ and supplies the strict pair.

## 4. Why the extra contender matters

Take disjoint chains of sizes $37,21,10,3$. Use the first head for $A$, the next two heads for $B$, and the last chain as $T_0$. Here $u=37/71=v$ since $21+10+2\cdot21\cdot10/70=37$. Thus the two prescribed comparisons are each exactly $1/3$. The six probabilities that the smaller head precedes the larger, in the order $(21,37),(10,37),(10,21),(3,37),(3,21),(3,10)$, are
\[
 \frac{2083}{6264},\ \frac{773}{3807},\ \frac{1091}{3348},\
 \frac{25}{432},\ \frac{11}{96},\ \frac{77}{351},
\]
all below $1/3$. Yet the first $B$ precedes the first $A$ with probability $9119/22032$, and the 21-head precedes the **second** point of the 37-chain with probability $5737/9918$. To reproduce these values, use the unconditioned shuffle with weight $3$, the five additionally weighted beginnings $(37),(21),(10),(21,10),(10,21)$ with their respective probabilities times coefficients $2,1,1,1,1$, and divide by $3(1+r)$. Unprescribed suffixes are uniform shuffles. Thus the minimum-head-only approach fails, not the strict-pair conjecture.


## Reviewed companion from the December campaign

# K1136: scoped PASS as methodological support to K1135 only  Source pinned 3354ebe balance/balance-equality-fork.md.  ## Scope Collective first-hit comparison for the specific unique-child fork with two minima, exact 1/3 hypotheses or epsilon≤1e-8 with bounded mean ranks. Does not by itself prove a pair unless both downsets have unique minima (or stated majority-order consequence).  ## Proof Prefix counting tilts uniform T extensions by 3+2U+V, initial-run expectation bounded using FKG deletion monotonicity. Rank-tail move-to-front injection and mean≤700 force two nonempty downsets together under quantitative hypotheses. For any two downsets first-hit minimum exponential times G(s,t), represent positive-part expectation by extra floor variable, yielding log-supermodular joint integrand and marginal; right derivative comparison gives Laplace first-rank bound; move-first-to-front injective and mass cap yields exponential interpolation. Exact rational Bernstein recheck gave coefficients 0.058372175075..., 0.044227397111..., 0.031357414001..., 0.018265056130..., 0.003799344937..., all above stated bounds; tilt gives strict gap 0.0007. The near-extremal reduction using prefix theorem remains conditional on its cited theorem.  ## Prior and revised significance Heilman 2612.02085v2 and Bai–Chan 2612.01981v2 prior prefix and insertion techniques. Crucially https://hexagonmath.org/2612.03278v1 (Aires–Bai–Chan–Heilman, Dec17) now formally verifies the general Brightwell–Sah theorem δ(P)>1/3+11/30000 except ordinal sums of singletons and C1+C2. The existing text's "strict improvement/equality question" should not imply that general problem is open. Retain only the distinct direct collective sets comparison and proof as a local lemma, not general conjecture progress. No new ranked entry, no claim of historical priority. See [balance-equality-fork](supporting/balance-equality-fork.md).
