# A secondary term for counting square complements

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Companion to [Ten square slopes and the excess of representations by squares](PROOF.md). This is a consequence of its positive-excess estimate, not a second problem or an answer to the optimal-constant question in [Erdős #33](https://www.erdosproblems.com/33).

Write $B(X)=|B\cap[0,X]|$ for $B\subseteq\mathbb Z_{\ge0}$. Take either positive or nonnegative squares throughout. Let $R$ be the number of integers in $[1,X]$ not represented as a sum of a square and a member of $B$.

**Corollary.** For absolute constants $c,C>0$, all sufficiently large integers $X$ and every such $B$ (even finite),
$$
 B(X)\ \ge\ \frac4\pi\sqrt X+cX^{7/24}-C\sqrt R. \tag{1}
$$
In particular, for any additive complement, for all sufficiently large $X$,
$$
 B(X)-\frac4\pi\sqrt X\gg X^{7/24}.
$$
If the elements of such a complement are $b_1<b_2<\cdots$, then for all sufficiently large $m$,
$$
 \frac{\pi^2}{16}m^2-b_m\gg m^{19/12}. \tag{2}
$$

The leading lower bound $4/\pi$ goes back independently to J. Cilleruelo, *The additive completion of $k$th powers*, J. Number Theory (1993), 237–243, and L. Habsieger, *On the additive completion of polynomial sets*, J. Number Theory (1995), 130–135. Compare also the limsup estimates for the deficit in (2) in [Ding, *Green's problem on additive complements of the squares*](https://doi.org/10.5802/crmath.107) and [Ding, Sun, Wang and Xia, *A note on additive complements of the squares*](https://arxiv.org/abs/2211.16810). The point of the argument here is that the exponent $19/24$ for excess is **strictly** above $3/4$: after weighting, the gain dominates the endpoint discretization error even at a prescribed cutoff.

**Proof.** Put $\epsilon=2^{-240}$ as in the companion. We may assume $R\le\epsilon X/4$, since (1) is otherwise trivial on taking $C$ sufficiently large. At least $\lfloor\epsilon X\rfloor-R$ positive integers through $\epsilon X$ are represented, with at most $\sqrt{\epsilon X}+1$ possible squares per summand. Hence
$$
 B(\epsilon X)\ge\lfloor \sqrt{\epsilon X}/2\rfloor
$$
for $X$ sufficiently large. By §§3–4 of the companion, writing $f(n)$ for the number of representations,
$$
 E:=\sum_{n=1}^X(f(n)-1)_+\gg X^{19/24}. \tag{3}
$$

For $0\le x\le X$ set $K(x)=\min((X-x)^{-1/2}, X^{-1/4})$, taking the second value at $X$. By monotonicity,
$$
 \sum_{n=1}^X K(n)\ \ge\ \int_0^X K(x)\,dx
   =2\sqrt X-X^{1/4}.
$$
The $R$ missing terms cost at most $3\sqrt R$, by comparison with the last $R$ terms (for $R\ge1$ these sum to at most $X^{-1/4}+\sum_{j=1}^{R-1} j^{-1/2}$). Since $K\ge X^{-1/2}$, we thus have
$$
 \sum_{n=1}^X f(n)K(n)
 \ \ge\ 2\sqrt X-X^{1/4}-3\sqrt R+X^{-1/2}E. \tag{4}
$$
On the other hand, each $b\in B\cap[0,X]$ contributes at most $\pi/2+X^{-1/4}$. Indeed, let $T=X-b$. The case $T=0$ is immediate. Otherwise, even including the root zero, monotonicity and the cap on the final summand give
$$
 \sum_{i=0}^{\lfloor\sqrt T\rfloor}K(b+i^2)
 \le X^{-1/4}+\int_0^{\sqrt T}\frac{dt}{\sqrt{T-t^2}}
 =X^{-1/4}+\frac{\pi}{2}.
$$
Combining this upper bound with (3) and (4), and subtracting $(\pi/2+X^{-1/4})(4/\pi)\sqrt X$, gives
$$
 (\pi/2+X^{-1/4})\left(B(X)-\frac4\pi\sqrt X\right)
 \ge c_0 X^{7/24}-(1+4/\pi)X^{1/4}-3\sqrt R
$$
with $c_0>0$ absolute. Since $7/24>1/4$, this proves (1).

For a complement, $R$ stays bounded; monotonicity extends the assertion to real $X$ by rounding down. To see (2), put $X=b_m$, so $B(X)=m$. If $X\le(\pi^2/32)m^2$ the conclusion is immediate. Otherwise $\pi m/4-\sqrt X\gg X^{7/24}\gg m^{7/12}$, and multiplication by $\pi m/4+\sqrt X$ gives (2).
