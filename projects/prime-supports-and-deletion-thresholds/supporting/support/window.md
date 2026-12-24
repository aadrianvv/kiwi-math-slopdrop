# Two explicit bounds across the inner window

Use the notation of [the alteration proof](alteration.md). Suppose $U\sim 2M=\sqrt{2LJ}$ and $g=(2M-U)/H=o(J)$. The lower estimate there extends further than the upper one. With $x_+=\max(x,0)$ and $d$ from [tilted sampling](tilted.md),
$$
 \frac{e^d}{d}+\frac M{1+(g+\tfrac32\log J)_+}
 \ \ll\ f\ \ll\
 e^d+\frac M{1+(g+\tfrac12\log J)_+}.
 \tag{1}
$$
In the second term on the lower side one can take the leading coefficient $1-o(1)$ whenever $B=g+\tfrac32\log J\to+\infty$, even if $A=g+\tfrac12\log J$ tends to $-\infty$. More precisely $f\ge(1-o(1))M/B$ under this hypothesis alone. Indeed the lower proof of (2) in the alteration estimate uses only $B\to\infty$ and $B=o(J)$.

For the other comparisons note
$$
 d=U^2/(4L)+o(1)=J/2-g+g^2/(2J)+o(1),
$$
by rounding as in the tilted proof. Put $D_0=(J+\log J)/2$. For $d\ge D_0$, the tilted bound applies directly to the first terms of (1). For $d<D_0$ it gives $f\ll M$ by monotonicity at $U'=2\sqrt{L(D_0+1)}$ after rounding $ne^{-U'}$ down to an integer, and $e^d/d\ll H\ll f$ by the second construction in [the dense proof](dense.md).

If $B$ stays bounded above, then $d\ge J/2+\tfrac32\log J-O(1)$ and the tilted lower bound already gives $f\gg M$. If $A$ stays bounded above and $d<D_0$, the bound $f\ll M$ suffices for (1). In the remaining case $A\to+\infty$ use the upper bound of (2) in the alteration proof. Taking subsequences gives (1) with absolute constants.

For example, when $g=-\lambda\log J+O(1)$ for fixed $1/2\le\lambda<3/2$, the bounds become
$$
 \left(\frac1{3/2-\lambda}-o(1)\right)\frac M{\log J}
 \le f\ll M J^{\lambda-1/2}.
$$
With the bound on the $O(1)$ error fixed, the ratio is $O_\lambda(J^{\lambda-1/2}\log J)=o(J)$. In particular the ratio at $g=-\frac12\log J+O(1)$ is $O(\log J)$.
