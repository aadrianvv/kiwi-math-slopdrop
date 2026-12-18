# The matching logarithmic lower bound for sums of two palindromes

For an integer base $g\ge2$, let $A_g(X)$ count positive integers at most $X$ that are sums of two **positive** base-$g$ palindromes. We prove
$$
 A_g(X)\gg_g \frac{X}{\sqrt{\log X}}. \tag{1}
$$
Together with [the companion upper bound](zakharov-two-palindrome-sharper-upper.md) $A_g(X)\ll_g X/\sqrt{\log X}$, this determines the asymptotic order up to base-dependent constants. It does not assert an asymptotic equivalent.

**Exact earlier question.** Cilleruelo–Luca–Baxter, [Theorem 1.3 and §5.1 of *Every positive integer is a sum of three palindromes*](https://arxiv.org/pdf/1602.06208#page=39), prove a lower bound $X\exp(-C_g\sqrt{\log X})$ for all bases $g\ge2$ using a worst-case enumeration of block carry vectors. Zakharov, [*Most integers are not a sum of two palindromes*, Theorem 1 and the sentence following](https://doi.org/10.1017/S0305004124000276), proves the upper bound $X/(\log X)^c$ and explicitly asks to close the gap with their lower bound. He already settles the original zero-density problem; the claim here is the sharp order within the logarithmic scale, from the new lower proof and the stronger upper in the companion. The shorter prefix-tree lower bound $X/\log X$ is superseded; it is not an additional result counted here. Targeted primary research and direct Cinna repository searches did not reveal the matching lower bound or the unsigned-digit run obstruction below.

## 1. A collision forces a long run in the longer palindrome

Fix lengths $n>m\ge1$ and put $d=n-m$. Suppose $p+q=p'+q'$ are two distinct representations with $p,p'$ of length $n$ and $q,q'$ of length $m$. Then $p$ and $p'$ each contain a run of $d-1$ equal digits, all 0 or all $g-1$. This is vacuous for $d=1$, and useful for $d$ of logarithmic size.

Let $\alpha_j=p'_j-p_j$ and $\beta_j=q'_j-q_j$, counting digits from the least significant, with the shorter word zero-padded for $j\ge m$. Let $i$ be the first index for which either difference is nonzero. Both must be nonzero at $i$: modulo $g^{i+1}$ their sum must vanish, whereas a single nonzero digit difference lies strictly between $-g$ and $g$. By palindromic symmetry the highest nonzero $\alpha$ is at $h=n-1-i$, and the highest nonzero $\beta$ is at $m-1-i=h-d$. Thus the $d$ highest possibly affected places $h,h-1,\ldots,h-d+1$ have $\beta_j=0$.

Define the signed carries
$$
 c_j=g^{-j}\sum_{k<j}(\alpha_k+\beta_k)g^k\qquad(0\le j\le n).
$$
The full digit difference is zero, so all $c_j$ are integers with $c_0=c_n=0$, and $\alpha_j+\beta_j=g c_{j+1}-c_j$. Also $|c_j|\le2(1-g^{-j})<2$, by bounding each digit difference in absolute value by $g-1$. Hence $c_j\in\{-1,0,1\}$. Starting from the top, all differences above $h$ are zero, so $c_{h+1}=0$. At $h$ we have $\alpha_h=-c_h\ne0$, so $c_h$ is a sign. At each of the next $d-1$ positions downwards, if $c_{j+1}=s\in\{-1,1\}$ then $g s-c_j=\alpha_j$ with $|\alpha_j|\le g-1$. This forces $c_j=s$ and $\alpha_j=(g-1)s$. Thus throughout this consecutive block the digits of $p$ must all be 0 when $s=1$, or all be $g-1$ when $s=-1$, with the opposite run in $p'$. The lemma is proved. In particular if the longer summand has no such run, its sum with every palindrome of the prescribed shorter length has a singleton fiber **within that length pair**.

## 2. A positive fraction avoid the forbidden runs, at every scale

Take $n$ large and $d=\lceil\log_g(C_g n)\rceil$ for a sufficiently large fixed $C_g$, with $m=n-d$ and $b=d-1$. Uniformly select an $n$-digit palindrome. Its independent first-half digits (including the middle digit when present) are uniform, except for the extreme digit which is uniform on $\{1,\ldots,g-1\}$. A specified constant extreme run on an interval determined by $k$ independent digits has probability at most $(g/(g-1))g^{-k}$. A block staying wholly on one side of the central reflection seam is determined by $b$ independent digits, and any block of length $b$ is determined by at least $\lceil b/2\rceil$ independent digits. There are at most $n$ starting positions of blocks of the first kind and at most $2b$ that touch or cross the seam (this bound absorbs either parity convention). The union bound for either extreme digit is therefore
$$
 O_g\!\big(n g^{-b}+b g^{-b/2}\big).
$$
The first term is made arbitrarily small by $C_g$, and the second tends to zero. Thus at least half the $n$-digit palindromes have all their fibers singleton at the chosen $m$. In particular all sums from those longer palindromes and **all** shorter palindromes are distinct. Their number is at least
$$
 \tfrac12 (g-1)^2 g^{\lceil n/2\rceil+\lceil m/2\rceil-2}
 \gg_g g^{n-d/2}\gg_g \frac{g^n}{\sqrt n}.
$$
For a given sufficiently large $X$, take $n=\lfloor\log_g(X/2)\rfloor$. Every constructed sum is below $2g^n\le X$, and $g^n>X/(2g)$, so (1) follows at every scale. No mixed-length overlap estimates are needed. The longer and shorter lengths differ by $O_g(\log\log X)$.

As an independent exact diagnostic, enumeration of all prescribed length pairs with $g\in\{2,3,4,5\}$, $3\le n\le12$, $1\le m\le n-2$, and at most 200,000 input pairs per length pair checked the singleton conclusion for 191 length pairs, comprising 2,541,950 input pairs in total. No exception occurred. The carry argument above, not this finite check, proves the result.
