# A two-constant Markov–Newman inequality on finite intervals

Research manuscript, 14 December 2026. Companion to [the sharp half-line bound](SHARP.md), not independently refereed. The new coefficients compare with [Benkő–Erdélyi–Szabados, Theorem 2.1](https://people.tamu.edu/~terdelyi/papers-online/newman3.pdf#page=2), whose upper estimate on $[a,b]\subset(0,\infty)$ is $11\sum|\lambda_j|+128m^2/\log(b/a)$ for $m$ distinct real frequencies. We use two earlier exact results of Borwein–Erdélyi: the [opposite-endpoint inequality, Theorem 1](https://people.tamu.edu/~terdelyi/papers-online/upper.pdf#page=2) and the [interior Bernstein inequality](https://people.tamu.edu/~terdelyi/papers-online/crelle2.pdf#page=1).

Let $L>0$, let $\Lambda$ consist of $n$ distinct **nonzero real** numbers and the number zero, and put
$$
S_+=\sum_{\lambda\in\Lambda}\max(\lambda,0),\qquad
S_-=\sum_{\lambda\in\Lambda}\max(-\lambda,0),\qquad A=\max(S_+,S_-).
$$
For $P(t)=\sum_{\lambda\in\Lambda} c_\lambda e^{-\lambda t}$ on $[0,L]$ we claim
$$
\|P'\|_\infty \le \left(4A+\frac{2n^2}{L}\right)\|P\|_\infty. \tag{1}
$$
Zero may be adjoined to a set omitting it. Thus for $m$ arbitrary distinct real powers on $[a,b]$, $L=\log(b/a)$, the $x\,d/dx$ inequality has $n=m-1$ if zero occurs and $n=m$ otherwise. Both constants in (1) are sharp independently: let $L\to\infty$ in the ordinary shifted Chebyshev examples from the half-line proof to force $4$, and take $C_n(1-2(1-e^{-\varepsilon t})/(1-e^{-\varepsilon L}))$ as $\varepsilon\downarrow0$ to force $2$.

## Endpoint tools

First take a **nonnegative** spectrum with zero, and let $T$ denote its unit alternating exponential polynomial on $[0,l]$, normalized to start at $1$. The proof in the half-line note gives all alternation sites $0=t_0<\cdots<t_n=l$ and the optimal left-end derivative $B=-T'(0)$, unchanged on this compact interval. The same level-set proof works without modification except that $\int_0^l(|T'|)'=|T'(l)|-B$. Thus $B\le4S_++|T'(l)|$. Reflecting the variable and applying the opposite-endpoint theorem of Borwein–Erdélyi gives
$$
B\le 4S_++2n^2/l . \tag{2}
$$

Let $\ell_j$ be the cardinal functions at these sites in the full space. Write $w=-\ell_0'(0)$. We will use
$$
w\ \ge\ (B+1/l)/3. \tag{3}
$$
Here are details of the determinant comparison needed for this step.

Write $U$ for the exponential space. For $n$ fixed real nodes $Z$ with repetitions allowed and one marked variable $x$, let
$$
D(x,Z)=\log\left|
\frac{\det(e^{-\lambda_j u_i})_{0\le i,j\le n}}
{\prod_{i<j}(u_j-u_i)}\right|,\quad u=(x,Z),\qquad a(x;Z)=-\partial_xD(x,Z).
$$
The ratio has an analytic nowhere-zero extension on real tuples by divided differences and the zero bound with multiplicities. We claim that $a(x;Z)$ is increasing (nonstrictly) in each coordinate of $Z$. Fix $n-1$ distinct real sites $Y$ and let $W\subset U$ be the two-dimensional space vanishing there. At any $u\notin Y$ choose $f,h\in W$ with $h(u)=1$, $f(u)=0$, $f'(u)=1$, and $(f/h)''(u)=0$: the value and first derivative determine a member of $W$ by the zero bound, and the condition on $h'$ is $h'(u)=f''(u)/2$. Then
$$
F(t)=f(t)-(t-u)h(t)
$$
has at least $n+2$ real zeros counting the sites and a triple zero at $u$. It is nonzero by independence of the exponential blocks.

The coefficient list of $h$ has at least $n-1$ sign variations, so at least $n$ active frequencies. If there are $n+1$, the paired signs for $F$ have $n+1$ internal variations and at most one further variation between pairs, since a variation in $h$ gives **no** transition between the corresponding pairs. If there are $n$ active frequencies, their signs alternate, giving $n$ variations in the paired list; the one possible extra constant block from $f$ adds at most two. Thus $F$ has exactly $n+2$ zeros, and $h$ has exactly $n-1$ sign variations (in the first case $n$ variations would make the bound too small). In particular the only zeros of $h$ are the prescribed simple ones, and those are simple for $F$ as well. Consequently $F/h$ extends through them without vanishing and has just the triple zero at $u$. At at least one of the two infinite ends the extreme frequency is active in $h$, so $f/h$ stays bounded there. Hence $F/h$ is positive to the left of $u$ and negative to the right. We conclude $(f/h)'''(u)<0$.

For any fixed quotient $g=f/h$ constructed this way, $g$ extends smoothly across $Y$, is strictly increasing with $g'>0$ everywhere by the zero bound (a zero derivative at a prescribed site would give a triple zero there for $f-g(t)h$), and has nonpositive Schwarzian
$$
\mathcal Sg=g'''/g'-\tfrac32(g''/g')^2\le0 .
$$
Indeed at any point off $Y$ a normalized quotient as above differs by a fractional linear transformation, which leaves the Schwarzian unchanged. Use continuity at the sites. Thus $v=(g')^{-1/2}$ is positive and convex since $v''=-v\mathcal Sg/2$. For $p<q$, integrating the inverse square of its chord gives
$$
g(q)-g(p)=\int_p^q v(t)^{-2}dt\ge\frac{q-p}{v(p)v(q)} .
$$

Now keep the coordinates $Y$ fixed and vary the last two $p,q$. Up to a nonzero constant the determinant numerator is $h(p)h(q)(g(q)-g(p))$, using a basis adapted to $W$. Off collisions the mixed derivative of $D$ is therefore
$$
\partial_p\partial_q D
=\frac{g'(p)g'(q)}{(g(q)-g(p))^2}-\frac1{(q-p)^2}\le0 .
$$
By continuity this holds on all tuples, including arbitrary repetitions.

A nonzero element $Q$ of $U$ vanishing at all $n$ prescribed nodes $Z$ with their multiplicities is proportional to the determinant numerator as a function of the variable row, with derivative rows at repetitions. Thus away from its zeros
$$
(\log |Q|)'(x)=\sum_{z\in Z}1/(x-z)-a(x;Z).
$$
A final node at infinity denotes a zero of the constant coefficient: the same formula holds by row convergence to $(1,0,\ldots,0)$, omitting that reciprocal term. Apply this to the lists for
* $\ell_0$: $Z_0=(t_1,\ldots,t_n)$;
* $T'$: $Z_D=(t_1,\ldots,t_{n-1},\infty)$;
* $1\pm T$: $Z_\pm$ consisting of the opposite-sign contact sites, counted twice in the interior and once at an endpoint (i.e. the actual zeros of $1\pm T$).

Each $Z_\pm$ has $n$ entries. In increasing order $Z_D\ge Z_0\ge Z_\pm$ coordinatewise: the two latter opposite-sign lists start $t_0,t_2,t_2,t_4,\ldots$ and $t_1,t_1,t_3,t_3,\ldots$, truncated with endpoint multiplicity one. Set $d=T''(0)/B$. Subtracting the logarithmic derivatives of $\ell_0$ and $T'$ gives $d\ge w-1/l$. Also the logarithmic derivative of
$$
\sqrt{\frac{x}{l-x}}\,\frac{\ell_0(x)}{\sqrt{1-T(x)^2}}
$$
just to the right of zero is $-a(x;Z_0)+(a(x;Z_+)+a(x;Z_-))/2\le0$ by cancellation of the pole terms. Its limit there by Taylor expansion is $1/(2l)-w+(B+d)/4$. Combining gives (3).

## Comparison on a fixed grid

For an arbitrary real ordered spectrum $\mu_0<\dots<\mu_n$ and a fixed ordered grid starting at zero, put $w_\mu=-\ell_{0,\mu}'(0)$ and $b_{i,\mu}=|\ell_{i,\mu}'(0)|$ for $i>0$, using cardinal functions for that spectrum. We have
$$
w_\mu\ge \mu_0,\qquad w_\mu,\ b_{i,\mu}\text{ are nondecreasing in every frequency}. \tag{4}
$$
Indeed $e^{\mu_0t}\ell_{0,\mu}(t)$ is 1 at zero and has the $n$ positive grid sites as zeros; its derivative has at most $n-1$ zeros, exhausted between them. For monotonicity increase a single frequency while preserving strict order. A cardinal has $n$ zeros, so all its coefficients alternate, and its leading sign as $t\to-\infty$ is $(-1)^i$ (there are $i$ zeros to the left of site $i$). The difference of new and old cardinals is nonzero and vanishes at all $n+1$ sites. Its $n+2$ possible coefficients must therefore alternate. In descending frequency order the new frequency has the same position as in the new cardinal, so the leading sign of the difference equals that of the new cardinal. Its derivative at zero thus has sign $(-1)^{i+1}$ since that zero is simple. This proves the claim, since for $i>0$ the same derivative sign holds for the old cardinal. To compare two ordered spectra componentwise increase the highest frequency first and proceed downward.

Orient the interval of length $l$ in either direction and let $S_+$ and $S_-$ refer to this orientation. Replace the nonpositive exponents by zero and arbitrarily small distinct positive exponents so that the new sorted list dominates the original, has exactly one zero, and its sum is at most $S_++\epsilon$. Choose the alternating grid for this new space and use $w,B$ as in (2)–(3) for that grid, with $S_++\epsilon$ in (2). Then $B=w+\sum_{i>0}b_{i,\text{new}}$ by the signs. For any original $P$ bounded by one on the interval with absolute value $\le1-\delta$ at its start, $0\le\delta\le1$, cardinal interpolation and (4) give
$$
|P'(\mathrm{start})|
\le B-w+(1-\delta)\max(w,S_-)
\le\max(B-\delta w, B-w+S_-). \tag{5}
$$
Reflection swaps $S_+,S_-$ and keeps $A$ unchanged. Thus substituting (2) and (3) and sending $\epsilon\downarrow0$ yields the convenient inequality
$$
|P'(\mathrm{start})|
\le 4A+\frac{2n^2}{l}(1-\delta/3). \tag{6}
$$
Indeed the second alternative of (5) contributes at most $(8/3+1)A+(2/3)(2n^2/l)$.

## Interior maxima

Take real functions first and let $M$ be the operator norm for the supremum of the derivative on the whole interval. Suppose $M>4A+2n^2/L$. It is attained by a real unit polynomial $P$ at some point $s$, necessarily interior by (6). By reflection and an overall sign let $0<s\le L/2$, $P'(s)=-M$. Write $u=s/L$, $l=L-s$. Differentiation preserves the space, so $P''(s)=0$ and $\|P'''\|_\infty\le M^3$. Integrate the Taylor bound $-P'(s\pm h)\ge M-M^3 h^2/2$ up to $h=\min(s,\sqrt{2}/M)$ on both sides. Since $|P|\le1$,
$$
|P(s)|\le1-\delta,\qquad \delta=v-v^3/6,\quad v=\min(Ms,\sqrt{2}).
$$
Apply (6) to $[s,L]$. The hypothesized violation implies $\delta<3u$. But Borwein–Erdélyi’s interior inequality gives $M\le (2n-1)/s$, so $u<(2n-1)/(2n^2)$. For $n\ge3$ this is at most $5/18$. If $v=\sqrt2$, then $\delta=2\sqrt2/3>5/6\ge3u$; otherwise $\delta\ge2Ms/3>4n^2u/3>3u$. Both are impossible.

For $n=1$ the derivative magnitude is largest at an endpoint. For $n=2$ of opposite signs, a stationary point of the nonzero derivative $z=P'$ satisfies $z''=-\lambda_1\lambda_2 z$ there, so cannot maximize its absolute value. For two exponents of the same sign orient the interval so that $0<\lambda_1<\lambda_2$, and take the derivative positive at its maximum $s$ (no restriction on which half includes $s$). Then
$$
z(s+h)=M\frac{\lambda_2e^{-\lambda_1h}-\lambda_1e^{-\lambda_2h}}{\lambda_2-\lambda_1}.
$$
If $s\le L/2$, integrating $z(s+h)\ge M e^{-\lambda_1h}$ to the right gives $M\le 2\lambda_1/(1-e^{-\lambda_1(L-s)})\le 2\lambda_1+4/L$. If $s>L/2$, the first zero to the left lies at distance $d=\log(\lambda_2/\lambda_1)/(\lambda_2-\lambda_1)\ge 1/\lambda_2$. On the segment of length $\min(s,d)$ just to the left of $s$, $z$ is nonnegative and concave by the formula. Hence $M\min(s,d)/2\le2$, so $M\le\max(8/L,4\lambda_2)$. These bounds preclude the violation in (1).

This proves (1); rotate and take real parts to include complex coefficients.
