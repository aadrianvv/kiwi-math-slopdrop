# The extremal tanglegram deficit has linear order along powers of two

Write $M_n$ for the largest crossing number of any size $n$ tanglegram and $d_n=\binom n2/2-M_n$. [Czabarka, Liu and Székely (2023)](https://arxiv.org/abs/2307.04309) prove $d_n\ge n/4$ and $d_{2^h}\le h2^h/4$ using bit reversal. We show
$$
                       d_{2^h}=\Theta(2^h).
$$
Consequently the uniform lower bound on $d_n$ has the best possible order, and $\liminf d_n/n$ is positive and finite. We do not obtain the optimal constant. See the [general construction](PROOF.md) for all sizes.

Take two complete binary trees of height $h$. At each pair of binary prefixes $(u,v)$ with $|u|+|v|=h-1$, independently prescribe a sign $\epsilon_{uv}$. We can implement all signs simultaneously in the determinant matrix of [the switching formula](../r067-random-tanglegram-crossing-number/PROOF.md#1-signs-and-sizes), with every other entry zero.

Indeed, at stage $i$ there is exactly one path at every state $(u,v)$ with $|u|=i$ and $|v|=h-i$. Start at $i=h$ with one path per left leaf. To pass from stage $i+1$ to stage $i$, map the two states $(u0,v),(u1,v)$ bijectively to $(u,v0),(u,v1)$, preserving the displayed order for positive sign and reversing it for negative sign. This is a bijection of the entire stage. Ending at stage zero gives the required perfect matching. A path at a state has starting leaf extending its left prefix and ending leaf extending its right prefix. Therefore every rectangle of prefix depths summing to $h$ contains exactly one point, and the prescribed determinants are the signs of the two-state permutations. For depths summing to more than $h-1$ there is at most one matching edge inside the rectangle. For depths summing to less than $h-1$ the four child rectangles have equal counts, by partition into rectangles of depth sum $h$. Both cases give determinant zero.

For $i+j=h-1$ the nonzero block has size $a\times b$ with $a=2^i$, $b=2^j$. We may take the entries of this block from the first $\min(a,b)$ rows of the Walsh matrix of order $\max(a,b)$, transposing if necessary. Its operator norm is $\sqrt{\max(a,b)}$ by orthogonality. Hence its bilinear form on signs is bounded by
$$
              \sqrt{ab\max(a,b)}=\frac{2^{h-1}}{\sqrt{\min(a,b)}}.
$$
Summing over the blocks costs at most $2^h\sum_{k\ge0}2^{-k/2}$, so by the switching formula
$$
               \frac n4\le d_n\le \frac{n}{2(1-2^{-1/2})},
                    \qquad n=2^h.
$$
