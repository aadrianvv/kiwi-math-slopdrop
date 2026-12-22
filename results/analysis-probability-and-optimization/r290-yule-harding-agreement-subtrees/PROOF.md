# A computable growth exponent for Yule–Harding agreement subtrees

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r290.md)

Proposed proof. The review is internal, not peer review or formal verification.

## Statement and scope

Take two independent rooted Yule–Harding trees on the same $n$ distinct leaf labels. A restriction keeps a set of labels and takes the induced rooted tree, suppressing unary steps, with unordered children. Let $M_n$ be the maximum size of a set inducing the same labeled rooted tree in both inputs.

**Theorem.** There is a computable constant $\alpha$ with
$$ \boxed{\quad 0.477<\alpha<0.494\quad} $$
such that
$$ c\,n^\alpha/(1+\log n)^4\ \le\ E M_n\ \le\ C\, n^\alpha(1+\log n)^3 . \tag{1}$$
In the sampling-consistent coupling below, almost surely $M_n=n^\alpha(\log n)^{O(1)}$, meaning upper and lower bounds by fixed powers of the logarithm times $n^\alpha$ for all sufficiently large $n$. In particular the logarithmic growth exponent exists almost surely and in expectation. The same exponent holds for agreement after forgetting the roots of these inputs.

Bernstein, Ho, Long, Steel, St. John and Sullivant, [SIAM J. Discrete Math. 29 (2015), 2065–2074](https://doi.org/10.1137/140997750), ask for tight bounds and give polynomial lower and square-root upper bounds for the Yule–Harding model. Budzinski and Sénizergues, [J. Éc. polytech. Math. 11 (2024), §5.2](https://www.numdam.org/item/10.5802/jep.256.pdf#page=33), summarize the earlier Yule bounds as $n^{0.344}$ and $\sqrt n$ and suggest that a strict upper exponent below $1/2$ should also hold here, as in their theorem for uniform trees. The present result proves that strict improvement and identifies the Yule power up to polylogarithmic factors. It does not give a constant-factor order or an asymptotic equivalent. The [uniform-tree result](../r212-uniform-binary-agreement-subtrees/PROOF.md) treats a different distribution on labelled binary trees; its exponent is not used here.

## 1. A mass tree and an optimization independent of the labels

Use an infinite ordered binary tree with independent $U_v\sim\mathrm{Unif}(0,1)$ at its vertices. The root has mass 1 and each split sends fractions $U_v,1-U_v$ to the children. Let $m(v)$ be the resulting mass and write $\ell(v)=-\log m(v)$. Generate a second independent such tree. Conditional on the mass trees, each label chooses an independent ray in each tree using the split probabilities. Use one infinite i.i.d. list of label pairs and restrict to the first $n$ for every $n$.

The sample trees, forgetting left/right, have the required law. The first split at which $n$ rays occupy both sides has left count uniform on $\{1,\ldots,n-1\}$: before conditioning on separation, the binomial count mixed by a uniform split is uniform on $\{0,\ldots,n\}$. An unsuccessful split leads to a fresh cascade. Labels are exchangeable, and given the two sets of labels the descendant trees are independent with the same rule. This is the Yule–Harding recursion: in the uniform-leaf splitting process the two root populations evolve as a Pólya urn starting at $(1,1)$, yielding that same uniform count; conditional on which side splits, the within-side leaf choices are independent uniform choices. An independent uniform labeling gives the required exchangeability. The expected sum of squared masses at depth $d$ is $(2/3)^d$, so all finite samples separate almost surely.

A **pairing** is a collection of vertex pairs $(v_i,w_i)$, with the $v_i$ forming an antichain and the $w_i$ forming an antichain, such that the rooted trees induced by these two lists are isomorphic respecting the pair identifiers. We allow a singleton and the empty pairing. Replacing an endpoint by a descendant preserves compatibility with other pairs. Likewise a pairing in each of the paired subtrees can be substituted for its pair, with empty blocks deleted. Both facts follow by restricting the induced rooted tree, then suppressing unary vertices.

For $x,y\ge0$ let $B(x,y)$ be the maximum size of such a pairing with $\ell(v_i)\le x,\ \ell(w_i)\le y$ for all $i$. For $t\ge0$ let $A(t)$ impose instead $\ell(v_i)+\ell(w_i)\le t$. Negative budgets give zero. These optima are measurable and finite: the expected number of nodes of cost at most $t$ at depth $d$ is at most $e^{2t}(2/3)^d$. Also
$$ B(x,y)\le e^{\min(x,y)},\qquad A(t)\le e^{t/2}, $$
the latter by summing $\sqrt{m(v_i)m(w_i)}$ and applying Cauchy–Schwarz. Define
$$ R(t)=\sup_{x+y=t,\ x,y\ge0} E B(x,y). $$
This is nondecreasing. By rounding the first cost in each pair up to an integer and grouping, we have
$$ R(t)\le E A(t)\le(\lceil t\rceil+1)R(t+1). \tag{2}$$

## 2. Supermultiplication and the exponent

Put $d_0=2\log 2$. We claim that
$$ R(s+t+d_0)\ \ge\ R(s) R(t). \tag{3}$$
Fix rectangular budgets adding to $s$. In each tree explore the splits at **all** eligible nodes, without examining any split below an ineligible node. The selected pairing may be optimized using this entire exploration. Move each endpoint down to an eligible node with no eligible child; this preserves the pairing. From each such terminal choose its heavier child, of additional cost at most $\log 2$. All these children lie just outside the exploration. Their descendant cascades, including the splits at the children themselves, are conditionally fresh and independent. This follows by conditioning on each possible finite explored shape and its split data: membership was determined only by the explored splits. Thus with any fixed finer budgets adding to $t$, independent optimal finer pairings of mean $E B(x',y')$ can be substituted below the paired children. Take expectations and suprema to obtain (3). In particular no independence of subtrees selected by an unrestricted adaptive optimum is presumed.

Define
$$ \alpha=\sup_{u\ge0}\frac{\log R(u)}{u+d_0}. \tag{4}$$
Iterating (3) with one fixed $u$ and using monotonicity gives $\liminf_{t\to\infty}t^{-1}\log R(t)\ge\log R(u)/(u+d_0)$. Thus $t^{-1}\log R(t)\to\alpha$ and $R(t)\le e^{\alpha(t+d_0)}$. By (2) the same limit holds for $E A(t)$.

## 3. Explicit numerical separation from $1/2$

### 3.1. A lower policy

In each tree independently, while the larger child fraction $X$ is above $u=15/16$, skip to that child. At the first accepted split, pair the two larger children and pair the two smaller children. Each side eventually accepts, and all four descendant cascades are fresh. Write $Z_1,Z_2$ for the two resulting products of relative masses, including the skipped factors.

For $b>0$, set $h=1+b$ and
$$ a=\frac{2(u^h-2^{-h})}{h},\qquad
 q=\frac{2(2^{-h}-(1-u)^h)}{h},\qquad
 z=\frac{2(1-u^h)}{h}. $$
As the larger child fraction has density 2 on $[1/2,1]$, summing the geometric series of rejected splits gives
$$ E[Z_1^b+Z_2^b]=\frac{a^2+q^2}{(1-z)^2}. $$
This is strictly greater than 1 at $b=477/1000$ (see the rational checks below), hence also for some larger $b$. For that $b$, restrict to $Z_i$ with $-\log Z_i\in[\delta,L]$ for fixed $0<\delta<L$ retaining a weighted expectation greater than 1. Writing $F(t)=E A(t)$, the compatible substitution rule gives
$$ F(t)\ge E\sum_{i:\,\delta\le-\log Z_i\le L} F(t+\log Z_i).$$
For $0\le t\le L$ we have $F(t)\ge1\ge e^{b(t-L)}$. For $t>L$ the same lower bound follows successively on intervals of length $\delta$ from this recursion. This proves $\alpha>0.477$.

### 3.2. An upper kernel

A nontrivial pairing in two binary trees either lies on one side of at least one root split (four possible skips), or meets both sides in both trees, in which case the induced root partition agrees up to the two possible permutations. The latter case splits the pairing into two child pairings. In particular with $X,Y$ independent uniform split fractions and $p\ge1$, the normalized moment multiplier is bounded using
$$ W_p(b)=\frac{4}{1+pb}
 +2 E\left[(XY)^b+((1-X)(1-Y))^b\right]^p, \tag{5} $$
where the notation for the second term means twice the expectation of the $p$th power.

For completeness let $L_T=\sup_{0\le t\le T}e^{-pbt}E A(t)^p<\infty$. Bound the maximum to the power $p$ by 1 plus the sum of the $p$th powers over the six possibilities. A skip through the left split of the first tree has remaining budget $t+\log X$, and its expectation is bounded by integrating $L_T e^{pbt}X^{pb}$. **Condition only on the split in the tree actually skipped**, leaving the other root unexposed. For each pairing of children condition on both splits, then apply Minkowski to the two terms with budgets reduced by their respective negative log products. No independence across competing actions is needed. This gives
$$ L_T\le 1+W_p(b)L_T.$$

Use $p=80$, $b=247/500$, $r=2b$. Substitute $X=\cos^2\theta$, $Y=\cos^2\psi$ on $[0,\pi/2]$. Concavity gives
$$ (XY)^b+((1-X)(1-Y))^b\le 2^{1-r}\cos^r(\theta-\psi). $$
Each angle has density $f(\theta)=\sin 2\theta$ on that interval, zero elsewhere. The density of the difference is bounded by $\int f^2=\pi/4$ by Cauchy–Schwarz, and $\cos v\le e^{-v^2/2}$ for $|v|\le\pi/2$. Integrating the Gaussian on the whole line gives
$$ W_p(b)\le\frac{4}{1+pb}+2^{p(1-r)}\frac{\pi}{2}\sqrt{\frac{2\pi}{pr}}<1. $$
Indeed $\pi<22/7$, $2^{24/25}<1.95$ and the square root is below $0.283$. By continuity the strict inequality persists for some $b<0.494$. Hence $E A(t)\le C e^{bt}$ for all $t$, proving $\alpha<0.494$.

Here is the exact arithmetic, also implemented in [check.py](check.py). For $s=15/16,1/2,1/16$, respectively, the integers $k=90907889,35923504,1665385$ satisfy
$$
 k^{1000}<10^{8000}s^{1477}<(k+1)^{1000}.
$$
Use the resulting lower endpoints for positive terms and upper endpoints for negative terms in $a,q,z$ of §3.1; all three lower bounds are positive. This bounds the gain below by $209845056638069/209679215862605>1$. The upper substitutions for (5) give $136985291/141820000<1$. These checks require only integer powers and rational arithmetic.

## 4. A moment estimate at the unknown scale

For quantitative control we prove, for every positive integer $p$,
$$ \|B(x,y)\|_p\le 2^{211} p^2 R(x+y). \tag{6}$$
Large constants simplify the effectiveness statement.

First $R(2\log 4)\ge5/4$ since the root splits are both in $[1/4,3/4]$ with probability $1/4$. Thus $R(t+6\log2)\ge(5/4)R(t)$ by (3). For $\eta=1/25$ put
$$ S(t)=\sup_{0\le u\le t} e^{\eta(t-u)}R(u).$$
Since $6\eta\log2<\log(5/4)$, iteration gives
$$ R(t)\le S(t)\le (5/4)R(t),\qquad S(t-d)\le e^{-\eta d}S(t)\quad(0\le d\le t).$$

For fixed $T$ let $H_p=\sup_{x+y\le T}E B(x,y)^p/S(x+y)^p$, with nonnegative budgets. It is finite and $H_1\le1$. Use the same skip and paired-root expansion as in (5), now for $B$ and using the binomial theorem in each two-child term. Conditional on the two splits, the two matched child pairs have independent descendant environments. The contribution from single-child powers is bounded by
$$ w_p H_p,\qquad w_p=\frac{4}{1+p\eta}+\frac{4}{(1+p\eta)^2}.$$
Here the first four terms are skips with only one split revealed, and the next four are the single-child powers from the two paired-root options. For mixed powers we may discard the exponential decay factors because $S$ is nondecreasing. Hence
$$ H_p\le1+w_p H_p+2\sum_{j=1}^{p-1}\binom pj H_j H_{p-j}. \tag{7}$$

At $p=200$ we have $w_p<1/2$. Interpolating between moments 1 and $p$ gives $H_j\le H_p^{(j-1)/(p-1)}$. If $H_p\ge1$, (7) now implies $H_p^{1/(p-1)}\le 2^{203}$. This bounds $H_j^{1/j}\le2^{203}$ for $1\le j\le200$ by monotonicity of norms, also when $H_p<1$. For $p>200$ induction gives $H_p\le 2^{210p}(p!)^2$: divide (7) by this proposed bound and use
$$ 2\sum_{j=1}^{p-1}\binom pj^{-1}\le 8/p,\qquad w_p<1/2 .$$
For the sum, separate $j=1,p-1$ and bound each remaining binomial below by $\binom p2$. This proves (6) uniformly in $T$.

## 5. Cutting a matching at a product budget

A compatible matching can be represented by a recursion starting at the two roots. A step descends in one tree when all endpoints on that side are below one child, or branches into two paired children when both splits are used in both trees. For a singleton pair one can simply continue to its endpoints by single-coordinate steps. Consequently at any two incomparable positions of the recursion, the vertex pairs are separated in both coordinates by a common branching step, and any antichain of recursion positions gives a compatible pairing. In particular positions with the same sum of coordinate depths form such an antichain.

Fix a coarse budget $t$. Call a vertex pair coarse when its total cost is at most $t$. Stop a recursion at each first noncoarse pair, keeping also any final pair reached while still coarse. Call the former crossings and the latter early terminals. The following bound is uniform even if the matching was chosen using additional information:
$$ E[\#\text{crossings}+\#\text{early terminals}]\le 100(t+1)^2 R(t+1). \tag{8}$$
Indeed, for each sum of depths the coarse recursion positions number at most $A(t)$, and each can give at most two outputs (a crossing child or an early terminal). For total depth $d$ the expected number of *all* coarse vertex pairs is at most
$$ e^{2t}(d+1)(2/3)^d $$
by independence of the two trees and the second mass moment. Up to $D=\lceil20(t+1)\rceil$ use (2), and above it the last bound sums to less than 1. For example its tail equals $e^{2t}(3D+12)(2/3)^{D+1}$, bounded using $\log(3/2)>0.4$ and $D\le20(t+1)+1$. This gives (8). The expected number of all candidate crossing children, including every choice at all coarse parents, is at most $8\cdot9 e^{2t}=72e^{2t}$ by summing the same series over all depths.

Now take rectangular budgets $x+y=t+s$. Below any crossing $(v,w)$ the residual budgets are $x-\ell(v), y-\ell(w)$, adding to less than $s$. For each **fixed candidate** the two environments below it are independent of its own ancestor split data determining whether it crosses and what the residual budgets are. A negative budget allows no matched descendant. Otherwise the available count $Z$ is bounded using (6) for the corresponding fresh rectangular optimum. This does not condition on being selected by the original matching.

Choose $p=\lceil8(t+1)\rceil$ and $L=2^{213} p^2 R(s)$. For a fixed crossing candidate, conditionally on that ancestor data,
$$ E[ Z\,\mathbf1_{\{Z>L\}}]\le L\,4^{-p}.$$
Counting the part up to $L$ only at selected positions by (8), and the excess over **all** candidates, gives
$$ R(t+s)\le 2^{227}(t+1)^4 R(t+1) R(s). \tag{9}$$
Indeed $72e^{2t}4^{-p}<1$ and $p\le9(t+1)$. Iterating (9) with $t>0$ fixed and letting the number of iterations tend to infinity proves
$$ \boxed{\quad \frac{\log R(u)}{u+d_0}\le\alpha
 \le\frac{\log R(u)+227\log2+4\log u}{u-1}\quad (u>1). \quad} \tag{10}$$
In particular $R(u)\ge 2^{-227}u^{-4}e^{\alpha(u-1)}$ for $u>1$.

These bounds make the exponent computable. For fixed rational $u$ one can compute $R(u)$ to arbitrary precision. Truncating at depth $D$ loses in expectation at most $2e^{2u}\sum_{d>D}(2/3)^d$ by deleting affected pairs. The finite optimization is by enumeration with finitely many uniform split variables. For rational budgets its integral can be enclosed by rational boxes, refining until the indeterminate volume is small: only finitely many mass equalities at positive depths cause boundaries, each of measure zero. The deterministic root is handled directly. Finally, a budget increase from $x$ to $x+\delta$ can add at most the number of newly eligible endpoints. Its expectation is
$$ \sum_{d\ge1} 2^d\Pr(\mathrm{Gamma}(d,1)\in(x,x+\delta]) =\int_x^{x+\delta}2e^v\,dv ,$$
since a fixed path has independent uniform factors. This provides a mesh modulus for the supremum along $x+y=u$. The interval in (10) shrinks to zero by $0\le\log R(u)\le u/2$. No efficient computation is asserted.

## 6. Sampling labels

For the lower bound choose any rectangular optimum with $x+y=\log n$ using only the two environments. Each of its pairs has probability at least $1/n$ for a single label's two rays, so is occupied with probability at least $1-e^{-1}$. The cells are disjoint, and taking one label per occupied pair gives a common rooted restriction. Consequently
$$ E M_n\ge(1-e^{-1})R(\log n).$$

For the upper bound on the sample optimum, follow the same matching recursion down the chosen rays, stopping at first crossings with $t=\log n$. Even for a singleton continue down the rays to cross; all sampled rays have vanishing mass almost surely. The agreement condition ensures compatible branching at every nonskipped split. Each selected crossing cell supplies at most its label count. Conditional on the environments, a fixed candidate crossing has binomial count of mean at most 1. With $L_0=8(1+\log n)$, the expected contribution of its count $Z$ above $L_0$ is at most $e\exp(e-1-L_0)$ by bounding $E[Ze^Z]$. Count this excess over all candidates, and the capped counts by (8). This gives $E M_n\le C(1+\log n)^3 R(1+\log n)+O(1)$. Equation (1) follows from (4) and (10).

### Almost sure bounds

For $n=2^m$, Markov's inequality and the upper bound in (1) give $M_n\le n^\alpha(1+\log n)^6$ eventually almost surely. For the lower bound take $l=\lceil 2\log\log n\rceil$. With probability at least $1-2(4e^{-5})^l$, every depth-$l$ vertex in either tree has mass at least $e^{-10l}$: use $E[m(v)^{-1/2}]=2^l$ and a union bound. Pair depth-$l$ vertices in identical address order. Their descendant environments are mutually independent. For
$$ s=\log n-20l-\log(3\log n), $$
choose fixed nonnegative rectangular budgets summing to $s$ with mean optimum at least $R(s)/2$ (for large $n$). By (6) at $p=2$ and the second-moment inequality, each of the $2^l$ fresh pairs independently has probability at least an absolute constant of a pairing of size at least $R(s)/4$. Thus failure everywhere has probability at most $\exp(-c2^l)$.

In the first successful pair choose an optimum by the environments alone. On the good mass event each matched cell has single-label probability at least $3\log n/n$, so by a union bound the probability that any such cell is empty is at most $n^{-2}$ (there are at most $n$ cells). All three failure bounds are summable on $n=2^m$. By (10), eventually along the dyadics almost surely $M_n\ge n^\alpha/(1+\log n)^C$ for some absolute $C$. Monotonicity under adding labels in the stated coupling extends both bounds to all $n$.

### Forgetting the roots

For the sample trees, their heights are at most $C\log n$ outside an event of probability $O(n^{-3})$, by the union bound on pairs of labels agreeing for $d$ levels, at most $n^2(2/3)^d$ for each tree. Any unrooted common restriction with at least three leaves has two induced root positions on its edges. Cut along the path between the two positions, after subdividing their edges. If the positions can be chosen equal, the restriction is already rooted-compatible. Otherwise the groups of leaves hanging off this path each have a common rooted restriction, oriented from the attachment. There are at most the diameter plus a constant many such groups, thus $O(\log n)$ on the height event, since restriction and suppression do not increase distances. The unrooted optimum is therefore at most $O(\log n)$ times the rooted one there, and always dominates the rooted optimum. This proves the claimed exponent also for the unrooted comparison of these same Yule inputs.

## Reviewed companion from the December campaign

# K1414 — PASS upgrade R290, no second placement. Adaptive agreements all deterministic ray instruction words used in union 8^h 2^h(2^-10)^(h/2)=2^-h; weighted frontier mass contraction, local binomial and independent suffix agreement union over deterministic prefix pairs. Root forgetting loses O(log n) through side branch decomposition. Sorted algorithm corrected-power induction and independent side trials sound. Bernstein et al 2015 lower ~0.344 and square-root upper prior; Budzinski–Sénizergues 2024 OP specifically asks Yule extension; R290 already sharper Yule optimum .477-.494. However arbitrary atomless split-law extension is not in R290 and worth unranked companion.  **Scope:** For arbitrary iid split laws in (0,1) with at least one atomless, strict sub-square-root upper exponent; for Yule sorted-root algorithm exact n^β_Y and lower-tail, dominated by R290 optimal exponent only in Yule case.  Targeted latest literature search found no matching new residual result; no first-priority certification. See [budzinski-senizergues-yule-harding-agreement-subtrees-below-square-root](supporting/budzinski-senizergues-yule-harding-agreement-subtrees-below-square-root.md).
