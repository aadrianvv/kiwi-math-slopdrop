> **ID:** `Wave 46.6` · **Category:** Self-Posed Follow-Up
> **Field:** Permutations, words and enumeration · **Source Year:** —
> **Target / Source:** [Self-posed research target](https://mathoverflow.net/q/496514)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check-universal-fringe-coverage.py`](checks/check-universal-fringe-coverage.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# The smallest missing fringe subtree in a uniform unordered tree

**Exact self-posed quantitative follow-up to [MathOverflow 496514](https://mathoverflow.net/questions/496514/does-a-random-rooted-tree-with-sufficiently-many-leaves-almost-surely-contain-a?r=31).** Consider unordered, unlabeled rooted trees without unary vertices, sampled uniformly given $`n`$ leaves. A fringe subtree contains a vertex and all its descendants. Let $`L_n`$ be the largest $`k`$ for which every shape on at most $`k`$ leaves occurs. There are model constants $`\rho\in(0,1)`$ and $`\alpha>0`$ given below. Put

```math
b_n=\log_{1/\rho}(\alpha n/\ln n).
```

For every fixed $`0<\epsilon<1/2`$, with probability tending to one,

```math
\lfloor b_n-\epsilon\rfloor\le L_n<\lceil b_n+\epsilon\rceil .
```

Thus at most two consecutive values are needed, centered on a threshold with the negative $`\log_{1/\rho}\ln n`$ correction. The original fixed-shape convergence is already represented by a public Lean proof and is not counted.

## Counting and unperturbed singularity

Let $`T(z)=\sum_{j\ge1}t_jz^j`$ be the ordinary generating function by leaves, and set $`h(z)=\sum_{i\ge2}T(z^i)/i`$. The root is a leaf or has a multiset of at least two children. The multiset generating function is $`\exp(T+h)`$, since the product over all child shapes is $`\prod_j(1-z^j)^{-t_j}`$. Consequently

```math
2T=z-1+\exp(T+h).
```

Its radius $`\rho`$ is positive (there are at most $`2n-1`$ vertices, and plane trees bound the number of shapes from above). Also $`\rho<1`$: adding two roots below a new root gives $`t_{m+n}\ge t_m t_n/2`$; with $`t_4=5`$ this supplies exponential growth along multiples of four. The tail $`h`$ is analytic on $`|z|<\sqrt\rho`$; the series converges locally uniformly there, using $`T(w)=O(w)`$ near zero.

For $`0<z<\rho`$, differentiation gives $`(2-e^{T+h})T'=1+e^{T+h}h'>0`$, so $`e^{T+h}<2`$ and $`\tau=T(\rho)`$ is finite. At $`\rho`$ the implicit derivative must vanish by Pringsheim and the analytic implicit function theorem, so $`\tau=\ln 2-h(\rho)`$. Put

```math
G(z)=z+1+2h(z)-2\ln 2,\qquad
\alpha=(\rho G'(\rho))^{-1}.
```

Then $`G(\rho)=0`$ and $`G'(\rho)=1+2h'(\rho)>0`$. For $`z`$ on the circle $`|z|=\rho`$ other than $`\rho`$, the strict inequality $`\Re T(z)<T(\rho)`$ holds because $`t_1>0`$, so the implicit derivative does not vanish there. At the positive point the derivative with respect to the value vanishes simply, with second value derivative 2 and nonzero $`z`$ derivative $`G'(\rho)`$. The local branch therefore has a square-root expansion in a slit neighborhood, with leading term

```math
T(z)=\tau-\sqrt{\rho G'(\rho)}\sqrt{1-z/\rho}+O(1-z/\rho).
```

These continuations and square-root transfer give $`t_j\sim C\rho^{-j}j^{-3/2}`$ with $`C=\sqrt{\rho G'(\rho)}/(2\sqrt\pi)`$.

## Uniform probability of missing one or two prescribed shapes

Fix $`t\in\{1,2\}`$ distinct forbidden $`k`$-leaf shapes, and let $`A(z)`$ count their avoiders. The series depends only on $`t`$ and $`k`$: all proper fringe subtrees of each forbidden tree have fewer than $`k`$ leaves, so exactly $`t z^k`$ must be subtracted at the root and there is no correction involving its children. The equation is

```math
2A=z-1-tz^k+e^{A+h_A},\qquad h_A(z)=\sum_{i\ge2}A(z^i)/i.
```

Write $`D=T-A`$. Its coefficients are nonnegative and begin at degree $`k`$. Fix $`\rho^2<U<\rho`$. Subtracting the two equations at $`U`$ and using $`1-e^{-x}\le x`$ for $`x\ge0`$ gives

```math
(2-e^{T(U)+h(U)})D(U)\le t U^k+e^{T(U)+h(U)}
\sum_{i\ge2}D(U^i)/i .
```

The sum is at most $`D(U)\sum_{i\ge2}U^{(i-1)k}/i=O(U^k)D(U)`$. Absorb it for large $`k`$ to get $`D(U)=O(tU^k)`$. By nonnegativity this implies $`|D(w)|\le C t |w|^k`$ for $`|w|\le U`$. In a fixed disk $`|z|\le r_0`$ with $`\rho<r_0<\sqrt U`$, it follows that

```math
H(z):=h(z)-h_A(z)=O(t|z|^{2k}).
```

The perturbation of the implicit equation thus tends to zero uniformly and analytically on that disk.

The perturbed critical equation is

```math
G(R)=tR^k+2H(R).
```

Its positive root $`R`$ near $`\rho`$ is unique and equals the radius of $`A`$: the derivative of the left-minus-right side is uniformly close to $`G'`$ near $`\rho`$; its sign changes between $`\rho`$ and $`\rho+C_1\rho^k`$ for a sufficiently large constant $`C_1`$. On that interval the minimum over real $`Y`$ of $`z-1-tz^k+e^{Y+h_A(z)}-2Y`$ is exactly $`G(z)-t z^k-2H(z)`$. A radius strictly larger than $`R`$ is impossible, since just to the right of $`R`$ no real solution exists. A radius strictly smaller than $`R`$ is also impossible: it would be at least $`\rho`$ by domination, its value $`A`$ stays bounded by the exponential equation, and Pringsheim requires a zero implicit derivative at that point, hence the critical equation there. Expansion now yields

```math
R=\rho+\frac{t\rho^k}{G'(\rho)}+O(k\rho^{2k}),
\qquad
\ln(R/\rho)=t\alpha\rho^k+O(k\rho^{2k}).
```

For clarity, the singularity transfer in this perturbation is uniform in $`k`$. On a fixed annular neighborhood of $`|z|=\rho`$ outside a small disk about $`\rho`$, the unperturbed branch has nonzero implicit derivative and the perturbations $`t z^k`$ and $`H(z)`$ tend to zero uniformly on a slightly larger region. Local Rouché discs in the value variable, with a finite cover of this compact region, therefore give its nearby analytic continuation, and the branches agree on overlaps by local uniqueness and continuation from the inner disk. In the small disk the square root is given explicitly by the local inverse of $`w\mapsto we^{-w}`$: writing $`J=(z-1-tz^k)/2`$ gives $`(A-J)e^{-(A-J)}=\frac12 e^{J+h_A(z)}`$. The right side crosses $`e^{-1}`$ simply at $`R`$, with derivative tending to the nonzero unperturbed derivative. Factoring $`1-\frac12 e^{1+J+h_A(z)}=(1-z/R)L(z)`$ gives an analytic nonvanishing factor $`L`$ on the small disk with uniform bounds, so this local branch has a uniformly bounded Puiseux expansion and its leading square-root coefficient tends to the one for $`T`$. Together the continuations give a common transfer domain after rescaling by $`R`$, with a uniform $`O(n^{-1})`$ relative error by keeping the analytic linear term and the $`O((1-z/R)^{3/2})`$ remainder (standard square-root transfer). Hence for $`k=b_n+O(1)`$,

```math
p_t(n,k):=\mathbb P(\text{all }t\text{ prescribed shapes are absent})
=(1+o(1))\exp(-t\alpha n\rho^k).
```

Indeed $`nk\rho^{2k}=O((\ln n)^3/n)=o(1)`$, and the two leading amplitudes have ratio tending to 1. The error is uniform over the chosen shapes, because the coefficient sequence is identical for any $`t`$-set of $`k`$-leaf shapes.

## Coupon threshold

Take $`k_-=\lfloor b_n-\epsilon\rfloor`$. Then $`\alpha n\rho^{k_-}\ge\rho^{-\epsilon}\ln n`$, and $`t_{k_-}=O(n/(\ln n)^{5/2})`$. The expected number of missing $`k_-`$-leaf shapes tends to zero by the one-shape bound. If every shape of size $`k_-`$ occurs then all smaller ones occur, since any smaller shape can be made a fringe subtree of a tree of size $`k_-`$ by attaching enough additional leaves to a new root. Thus $`L_n\ge k_-`$ with high probability.

For $`k_+=\lceil b_n+\epsilon\rceil`$, $`\alpha n\rho^{k_+}\le\rho^\epsilon\ln n`$, so the expected missing count $`t_{k_+}p_1`$ tends to infinity. Its variance divided by the square of its mean tends to zero: the diagonal contributes at most $`1/(t_{k_+}p_1)`$, and the off-diagonal terms use $`p_2/p_1^2\to1`$. Hence there is a missing shape of size $`k_+`$ with high probability. This proves the claimed localized threshold.

The recurrence replay gives numerical values ρ ≈ 0.2808326669842 and α ≈ 1.8683095764801. These approximations are not needed in the proof.

## Prior and scope

[Left to Solve PR 223844](https://lefttosolve.com/p/mo-496514) is the indexed prior proof of fixed-shape convergence for this model; its displayed Lean statement is not the growing-size universal threshold. [Ralaivaosaona–Wagner](https://epubs.siam.org/doi/abs/10.1137/1.9781611973761.7) and [Cai–Devroye](https://arxiv.org/abs/1602.03850) study closely related thresholds for simply generated or conditioned Galton–Watson trees. Those are different sampling laws from uniform unordered, unlabeled no-unary trees at a fixed number of leaves. The multiset functional equation and singularity transfer are standard (see [Flajolet–Sedgewick](https://algo.inria.fr/flajolet/Publications/book.pdf)). The contribution is the quantitative threshold for this leaf-counted unordered law, where equal-size sets of forbidden shapes have exactly the same enumeration regardless of internal symmetry. No matching model-specific prior result found in the internal ledger or indexed literature and public proof sources.
