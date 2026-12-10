# Quadratic diameter for arbitrary signed races of iterated integer sumsets

**Source and scope.** [Fox–Kravitz–Zhang, Finer Control on Relative Sizes of Iterated Sumsets, §4](https://arxiv.org/html/2506.05691#S4) (2025/26) ask for sharper bounds on the diameter $`\nu(H)`$ needed to realize every length-H sign pattern of $`|hA|-|hB|`$. Their published bounds are $`H+1\le\nu(H)\ll H^3`$; they also show $`\kappa(H)\ll H`$ for cardinality without imposing the improved diameter. The result here improves the upper bound to $`O(H^2)`$, **simultaneously** with $`O(H)`$ cardinality. The exact asymptotic remains open. The signed second-difference gap encoding and thin additive-basis buffers are theirs; the new step is allowing the higher layers to touch/overlap rather than separating all of them.

## Theorem

For any integers $`m_1,\ldots,m_H`$, put $`K=\sum_{h=1}^H |m_h|`$. There exist finite $`A,B\subseteq[0,24(H+1)(K+1)]\cap\mathbb Z`$ with $`|hA|-|hB|=m_h`$ for $`1\le h\le H`$, and $`|A|,|B|=O(K+1+\sqrt{(H+1)(K+1)})`$. In particular all sign patterns can be realized by sets of $`O(H)`$ elements in an interval of length $`O(H^2)`$.

### Shared buffers and the encoded gaps

Set $`m_{H+1}=m_{H+2}=0`$ and $`\gamma_r=m_r-2m_{r+1}+m_{r+2}`$. Then $`\sum|\gamma_r|\le4K`$ and by telescoping

```math
m_h=\sum_{r=h}^{H}(r-h+1)\gamma_r.
```

Let $`L_1`$ and $`L_2`$ be finite subsets of $`[0,D]`$ containing both endpoints, with $`\max(0,-\gamma_r)`$ and $`\max(0,\gamma_r)`$ gaps of r missing integers, respectively, and no other positive-length gaps. To construct them take consecutive steps of size $`r+1`$, one for each desired gap, and then fill the remaining tail consecutively. Choose D to be the larger of the two cumulative step lengths and 1, so $`D\le4(H+1)(K+1)`$. The tail fill does not blow up the size: the two cumulative step lengths differ in absolute value by $`|\sum(r+1)\gamma_r|=|2m_1-m_2|\le2K`$, taking $`m_2=0`$ if H=1. Thus each middle set has $`O(K+1)`$ points.

Pick a common set $`X\subseteq[0,D]`$ of $`O(\sqrt D)`$ points with $`0,D\in X`$ and $`2X=[0,2D]`$. For example take $`\{0,\ldots,t-1\}\cup\{jt:0\le jt\le D\}`$ and its reflection through $`D/2`$, for $`t=\lceil\sqrt D\rceil`$. Quotient-remainder representations cover [0,D] using two terms, and reflection covers [D,2D]. Define $`C_i=X\cup(D+L_i)\cup(2D+X)`$ and $`M=3D`$. Each $`C_i`$ contains 0 and M. Its two common buffers alone give $`2C_i=[0,2M]`$, because the three pairs of buffers cover [0,2D], [2D,4D], [4D,6D]. For $`j\ge2`$ induction gives $`jC_i=[0,jM]`$ (adding 0 and M fills the whole next interval). Except for the known difference in positive gap counts within the middle, the gaps of the two $`C_i`$ are the same.

### Allow the dense layers to overlap

Put $`A_i=\{0,1\}\cup(M+C_i)`$, with $`A=A_1,B=A_2`$. For all $`h`$ the layer with zero terms from $`M+C_i`$ is [0,h], that with one term is $`M+C_i+[0,h-1]`$, and a layer with $`j\ge2`$ terms is

```math
[jM,\,2jM+h-j].
```

The latter layers now intentionally overlap (or touch) and form the common solid interval [2M,2hM] when $`h\ge2`$. The one-term layer is allowed to meet this interval: every hole that **differs** between $`C_1+[0,h-1]`$ and $`C_2+[0,h-1]`$ is inside the middle strip $`[D,2D]`$, since the gaps at either end are common and the endpoints D,2D are fixed. After adding M all such holes are strictly below $`2M`$, so their differences are untouched by the higher layers. Nor can the base [0,h] touch them: if $`h> D`$, all the middle gaps, which have length at most $`D-1`$, are already filled by [0,h−1]. If $`h\le D`$, the base ends well before M. This argument also covers $`h=1`$, where there is no higher layer. Expanding by [0,h−1] leaves $`\max(0,r-h+1)`$ missing cells in a gap of length r. Thus the size difference is exactly $`\sum_{r\ge h}(r-h+1)\gamma_r=m_h`$. Both sets are contained in [0,2M], hence their diameter is ≤$`6\max(1,\sum (r+1)|\gamma_r|)\le24(H+1)(K+1)`$.

## Prior-art boundary

The cited paper writes the starting offset as a factor proportional to H times the full gap-carrier width, in order to separate every layer. Its construction from §3 uses the same additive-basis buffers employed here. This proof instead exploits already-solid layers after the first constrained layer, shows they do not erase the asymmetric middle gaps, and saves the factor H in diameter. Further work should look for a matching lower bound or smaller-diameter gadgets. Exact-title and diameter-bound searches did not locate an intervening identical improvement; certify priority only after deeper audit.
