# The exact barrier for the interval-entropy inequality

Write $h$ for binary entropy in bits and
$$
 K(p,q)=\max_{\max(p,q)\le u\le\min(1,p+q)} h(u),\qquad
 C=\max_{0\le x\le1}(1-x)h(x).
$$
For independent identically distributed $P,Q$ in $[0,1]$ satisfying $\mathbf E K(P,Q)\le\mathbf E h(P)$ and **positive** $\mathbf E h(P)$, the minimum possible $\mathbf E P$ is $1-C=0.3830513565868\ldots$. Without positive entropy the all-zero example has minimum zero.

Indeed the following pointwise inequality holds.
$$
 \frac{(1-q)h(p)+(1-p)h(q)}2\le C K(p,q).                             \tag{1}
$$
First suppose $p,q\le 1/2$. For fixed $x=(p+q)/2$ the left side is maximized at $p=q=x$. To see this, vary $p=x+t,q=x-t$. The second derivative is half the sum of $(1-q)h''(p)+2h'(p)$ and its counterpart with $p,q$ interchanged. Both are negative since, with $v=\log((1-p)/p)$,
$$
 2p(1-p)v=\frac{v}{1+\cosh v}\le\frac12\le 1-q
$$
by $1+\cosh v\ge2+v^2/2\ge2v$. Use continuity at endpoints and symmetry in $t$.

For $x\ge1/4$ this proves (1) since $K=1$. For $0<x\le1/4$ we have $K=h(2x)$. Put $c=0.61$ and $F(x)=c h(2x)-(1-x)h(x)$. Then
$$
 x(1-x)(\log 2)\,F''(x)
 = 2x(1-x)\log((1-x)/x)-(2c-1+x)-\frac{2cx}{1-2x}.
$$
The first term is at most $2x\log(1/x)\le 0.2+2.61x$ by the tangent at $0.1$. The sum being subtracted is at least $0.22+2.22x+2.44x^2$, which is strictly larger by the negative discriminant of the difference. Thus $F$ is concave, with $F(0)=0$ and $F(1/4)>0$. This gives the claim since $C\ge 0.7h(0.3)>0.61$.

Finally if $p=\max(p,q)\ge1/2$, then $K=h(p)\ge2(1-p)$ by concavity. Thus the left side in (1) is at most $K((1-q)/2+h(q)/4)$, and the multiplier has maximum $\log_2(5)/4<0.61$ at $q=1/5$.

Averaging (1) gives $(1-\mathbf E P)\mathbf E h(P)\le C\mathbf E h(P)$. The unique maximizer $b$ of $(1-x)h(x)$ lies in $(1/4,1/2)$ by the preceding estimates and strict concavity on $[0,1/2]$. It solves $(1-b)h'(b)=h(b)$ and numerically $b=0.296493923569\ldots$. Equality is attained by placing mass $h(b)$ at $b$ and the remaining mass at $1$. Conversely equality in (1) requires either $\max(p,q)=1$, or $p=q=0$, or $p=q=b$. Thus positive entropy and independence force the displayed law at the minimum.
