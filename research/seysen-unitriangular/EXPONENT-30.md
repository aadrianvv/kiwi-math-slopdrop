# An explicit exponent of 30 for polynomial simultaneous lattice reduction

*Research draft, pending independent review.* This note sharpens the constants of [the polynomial reduction draft](FULL-REDUCTION.md), not the qualitative conclusion. In its notation, every rank-$n$ lattice has a basis satisfying
$$
 \max_i\|b_i\|\,\|b_i^*\|\le C n^{30}
$$
for an absolute $C$. This remains existential. The estimates below record every change needed in the linked proof.

## Peeling with a smaller radius loss

Keep (4) and take $4\sigma^{-3}\le B\le 200\sigma^{-3}$, $s=\sigma e^{-2/h}$, $g=B\sqrt{h/(2\pi)}$. The Jensen bound (8), winding identity (9), expectation bound (10), and two-dimensional change of coordinates (11) apply unchanged. The shell estimates in §2.1 still give exponentially small failure: in the final bound one now uses $g/\sigma=O(\sqrt h\,\sigma^{-4})$ and $B\sigma\ge4\sigma^{-2}$; the other shell terms are unchanged.

For the noncentral interval the minimizing $X$ obeys $\sqrt 2\le X\le \sqrt{2B/s}$. Hence $X/B\le \sigma e^{1/h}/\sqrt2\le\sigma$ in large rank. The rest of §2.3 applies verbatim with $B/s=O(\sigma^{-4})$ in the large-$X$ bound. In the central interval take $a=e^{4/h}$ in (12). There again $\theta_{X/B}(L^*)=1+O(e^{-ch})$ by (5), since $X\le\sqrt2$, and the $l_z>0.4h$ bound needs only $a\ge1$.

It remains to revisit the extension to the real line for $l=l_z\le0.4h$. Retain the same gamma normalization $\sqrt{h/(h-2)}$ and the same beta moment argument. For $x=l/h\in[0,0.4]$, after dividing by $e^{-l}$ the bound is
$$
 \exp\big[-(a-1)l-\tfrac12\log(1-2a x)\big]\le \exp\big[\phi(x)\big],
 \qquad \phi(x)=-4x-\tfrac12\log(1-2.002x),
$$
because $1+4/h\le a\le1.001$ for sufficiently large $h$. On $[0,0.02]$ the derivative of $\phi$ is at most $-2.95$. On $[0.02,0.4]$, convexity bounds it above by the larger of its endpoint values, which is at most $-0.059$ (at $0.02$ use the derivative bound). For $z\ne0$, $l_z\ge\log 2$, so both ranges give $\exp[\phi(x)]\le 2^{-2.95/h}$ in sufficiently large rank. The term $z=0$ has ratio one. The expectation is therefore at most
$$
 \sqrt{\frac{h}{h-2}}\left(1+2^{-2.95/h}\right)+O(e^{-ch})
 =2-\frac{2.95\log 2-2}{h}+O(h^{-2}).
$$
Since $2.95\log 2>2$, this is at most $2-1/(100h)$ eventually. As in §2.4, the probability of value strictly below two dominates shell failure, so the new peeling statement follows.

## Recursion and the final bound

Use $B=32\sigma^{-3}$ for the first peel of each pair. The same choice $B'=(a_v/D)\sqrt{2\pi/(h-1)}$ for the second satisfies $B/4\le B'\le 5B$ in large rank. With $\sigma'=\sigma e^{-2/h}$, this places $B'$ in $[4(\sigma')^{-3},200(\sigma')^{-3}]$. The determinant, dual mass and projection invariants, and the bounded-rank stop, are unchanged.

For each stable factor start at $\sigma_0=(n+1)^{-1}$ instead of $(n+1)^{-2}$. The normalized factor and its dual still have mass at most two: the shell estimate in §4 is bounded by $1+\sum_{j\ge1} 5^{nj}e^{-\pi j^2(n+1)^2}\le2$. Thus the recursive radius is at least $(n+1)^{-1}\exp(-2\sum_{j=1}^n1/j)\gg n^{-3}$. At a paired step $a_v\asymp \sigma^{-3}\sqrt h\ll n^{19/2}$ and $a_w\asymp a_v$, while the bounded-rank steps give lengths between constants times $\sigma$ and $\sigma^{-1}$. It follows that all lengths in each normalized stable factor lie in $[c n^{-19/2},C n^{19/2}]$.

The stable-factor scales are nondecreasing. As in (15) the concatenated Gram–Schmidt lengths consequently have $\max_{a\le b}g_a/g_b\ll n^{19}$. The [same integer-shear construction](PROOF.md) multiplies the bound by at most $4n(n+1)^{10}$, giving the asserted exponent $30$. $\square$


## A further bound using the reverse Minkowski theorem

One can sharpen the conclusion to
$$
 \max_i\|b_i\|\,\|b_i^*\|\ll n^{23}(\log(n+2))^6 .
$$
For this version cite [Regev–Stephens-Davidowitz, Theorem 1.2 and Proposition 2.5(i)](https://arxiv.org/abs/1611.05979). A normalized stable factor and its dual are both stable, so both Gaussian mass bounds hold at the common starting radius
$\sigma_0=\min\{2^{-13},1/[10(\log(n+2)+2)]\}$.

In the modified peeling lemma, replace $\sigma\le1/h$ by $\sigma\le\min\{2^{-13},1/\log(h+2)\}$. The cutoff $2^{-13}$ ensures that the log-convex interpolation (6) has $M\ge52$ and the exponent $0.51h$ still works. The shell estimates, lower bound on $Z$, noncentral interval and changes of basis remain as above: they used only that $\sigma$ is bounded by a sufficiently small absolute constant there. In the central interval the error from $\theta_{X/B}(L^*)$ is now $O(\exp[-c\sigma^{-4}])$ by (5), which is $O(h^{-2})$ since $\sigma\le1/\log(h+2)$. This suffices in the displayed expectation bound. Both caps on $\sigma$ are preserved as rank decreases, since the radius decreases and the permitted upper bound increases.

The smallest radius over the recursion is then $\gg n^{-2}/\log(n+2)$. Replace the normalized bounds on Gram–Schmidt lengths by $[c n^{-13/2}(\log(n+2))^{-3}, C n^{13/2}(\log(n+2))^{3}]$, since the large peeled lengths are $O(\sigma^{-3}\sqrt h)$ and the matched lengths contribute their reciprocals. Thus the ratio bound is $O(n^{13}(\log(n+2))^{6})$, and the same integer shears give the conclusion. This is a refinement in the same proof, not another conjecture resolution.
