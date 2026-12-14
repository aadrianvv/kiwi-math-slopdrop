# A smaller Gaussian peel for simultaneous lattice reduction

*Research draft, pending independent review.* In the setting of [the polynomial reduction](FULL-REDUCTION.md), for every $\epsilon>0$ the present companion gives
$$
 \max_i\|b_i\|\|b_i^*\|\le C_\epsilon n^{16+\epsilon}.
$$
For example an intermediate explicit estimate is $O(n^{82/5}(\log(n+2))^{22})$. These are existential refinements, not guarantees about the output exponent or running time in [the algorithmic companion](ALGORITHM.md). We use the notation and equations (1)–(12) of the full-reduction proof and the loss $s=\sigma e^{-2/h}$ of [the first quantitative companion](EXPONENT-30.md).

## 1. Both masses in the winding bound

Fix $0<\beta\le1/10$. Retain determinant $D\ge1/10$ and the two small mass assumptions, but require $\sigma\le\min(2^{-13},(\log(h+2))^{-1/\beta})$, and take
$$
 4\sigma^{-1-\beta}\le B\le 200\sigma^{-1-\beta}.
$$
Put $L_0=\log_2(1/\sigma)$ and $M=\lceil4L_0\rceil$. Use log-convex interpolation (3) without discarding the determinant. At the final grid radius $2^{M/2}\sigma$ use Poisson summation and the opposite small-mass bound. For $1\le Y\le \sigma^{-2}$ we obtain
$$
 \theta_{\sigma Y}(L)\le C^hY^{p_+},\qquad
 \theta_{\sigma Y}(L^*)\le C^hY^q,
$$
where
$$
 p=h(1-2L_0/M)-(2/M)\log_2 D,\quad
 q=h(1-2L_0/M)+(2/M)\log_2 D,\quad
 p_+=\max(p,0).
$$
Indeed, the bounds hold with a factor $2$ on the $\sqrt 2$ grid for these exponents, and rounding up uses monotonicity and $p_+,q=O(h)$. From $1/10\le D\le2\sigma^{-h}$, we have $p\ge-2/M$, $q\ge0.49h$ for large $h$, and
$$
 p_++q-h\le(h+2)/M.
$$

Off the central interval take the minimizing binary pair as before, so $\sqrt2\le X\le \sqrt{2B/s}\le\sigma^{-2}$ for sufficiently large $h$. If $X\le B\sigma$, the opposite mass is at most two and §2.3 of the full proof applies to this range. In the dyadic measure bound, even the rounded upper endpoint satisfies $Y\le2B\sigma$, so $Ys/B<1$. If $X>B\sigma$, both $X$ and $X/(B\sigma)$ are in $[1,\sigma^{-2}]$. Substitute the two interpolations into (11), bounding $s$ by $\sigma$ in the primal mass:
$$
 \frac{E(\tau)}{Z}
 \le C^{2h}X^{p_++q-h}(B\sigma)^{-q}
 \le C_1^h\sigma^{0.49\beta h}.
$$
For the last step use $\log_2 X\le M/2$. This controls its contribution to (10) even by interval length one. Its prefactor is $O(\sqrt h\,\sigma^{-2-\beta})$; the shrinking cap on $\sigma$ absorbs $C_1^h$, and for each fixed $\beta$ the whole contribution is $O(e^{-c_\beta h})$ uniformly in $\sigma$.

On the central interval $X\le\sqrt2$. Equation (5) now bounds the opposite mass by
$$
 1+O\big(\exp[-c\sigma^{-2\beta}]\big)=1+O(h^{-2}).
$$
This suffices for the beta-integral estimate with $a=e^{4/h}$ in [the quantitative companion](EXPONENT-30.md). The larger tail of the shell estimate is unchanged; in the small-vector remainder of §2.1, the bounds $g/\sigma=O(\sqrt h\,\sigma^{-2-\beta})$ and $B\sigma\ge4\sigma^{-\beta}$ still make the error exponentially small as $h\to\infty$ at fixed $\beta$. Jensen's lower bound (8) and the all-windings identity (9) are unchanged; in particular the error in using (8) is exponentially small since $Z\ge (B\sigma)^h/2$. Thus the same shell and projection conclusion (7) holds with the new radius and peel scale.

## 2. Matched recursion

In front of each pair choose $B=32\sigma^{-1-\beta}$. The scalar $B'$ of the matched dual peel lies between $B/4$ and $5B$, hence between $4(\sigma')^{-1-\beta}$ and $200(\sigma')^{-1-\beta}$ in sufficiently large rank. The determinant and two-mass invariants are unchanged.

Start each normalized stable factor at
$$
 \sigma_0=\min\{2^{-13},[10(\log(n+2)+2)]^{-1/\beta}\}.
$$
The [reverse Minkowski theorem](https://arxiv.org/abs/1611.05979), Theorem 1.2 and Proposition 2.5(i), gives the two initial mass bounds. The cap for the recursive ranks is preserved, and all radii are $\gg_\beta n^{-2}(\log(n+2))^{-1/\beta}$. The lengths of all paired peels, and the reciprocals of those lengths, are at most
$$
 O_\beta\big(n^{5/2+2\beta}(\log(n+2))^{(1+\beta)/\beta}\big),
$$
since a large peel has length comparable to $\sigma^{-1-\beta}\sqrt h$. The same bound holds at the bounded-rank stop. The stable-factor scales are nondecreasing. Hence their concatenated Gram–Schmidt list has ratio bound given by the square of this estimate. The integer-shear theorem adds the same factor $O(n^{11})$, yielding
$$
 O_\beta\big(n^{16+4\beta}(\log(n+2))^{2(1+\beta)/\beta}\big).
$$
Take $\beta=1/10$ for the explicit example, or $\beta=\min(1/10,\epsilon/8)$ and absorb the fixed logarithmic power into $O_\epsilon(n^{\epsilon/2})$ for the asserted bound. No uniformity of constants as $\epsilon\downarrow0$ is claimed. $\square$
