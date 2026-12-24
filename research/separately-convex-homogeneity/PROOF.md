# A separately convex counterexample near homogeneity one

Research draft. Proposed argument, not externally reviewed.

[Conjecture 20 in Kazaniecki, Stolyarov and Wojciechowski, *Anisotropic Ornstein noninequalities*, Analysis & PDE **10** (2017), p. 365](https://msp.org/apde/2017/10-2/apde-v10-n2-p04-p.pdf#page=17) asks for a dimension-dependent bound
$$
 F(x)\ge -C_d(p-1)|x|^p
$$
for separately convex $F:\mathbb R^d\to\mathbb R$ with $F(\lambda x)=|\lambda|^pF(x)$ and $F(x)\le |x|^p$, as $p\downarrow1$.

**Theorem.** This fails in every $d\ge3$. Already in $\mathbb R^3$, for each $p>1$ sufficiently close to one there is such an $F$ with
$$
 F(e)=-c\sqrt{p-1},\qquad e=(1,1,1)/\sqrt3 ,
$$
for a constant $c>0$ independent of $p$.

This concerns the geometric conjecture, not by itself the accompanying differential-operator Conjecture 19. The one-homogeneous nonnegativity theorem is not contradicted.

## Construction

Write $x=se+y$, $s=e\cdot x$, $y\perp e$, $r=|y|$. Decompose the three coordinate vectors $e_i=\alpha e+v_i$, where $\alpha=1/\sqrt3$. All $|v_i|=\sqrt{2/3}$ and the six points $\pm v_i/|v_i|$ of the unit circle in $e^\perp$ are distinct. Choose a smooth odd degree-one homogeneous function $g$ on $e^\perp\setminus\{0\}$ which near each pair of these rays agrees with
$$
 g(y)=-\alpha\,\frac{v_i\cdot y}{|v_i|^2}.
$$
For example multiply these linear functions by disjoint even angular cutoffs identically one in smaller neighborhoods and add. Thus in a fixed pair of neighborhoods of the $i$th rays the function $s+g(y)$ has zero derivative along $e_i$.

Put $\tau=\sqrt{p-1}$, and choose a smooth $\phi:\mathbb R\to[0,1]$ identically one on $(-\infty,1]$ and zero on $[2,\infty)$. For $r>0$ set
$$
 \gamma=\phi\left(\tau\log\frac{|s|}{r}\right),\qquad
 L=s+\gamma g(y),\qquad
 H=(L^2+\tau^2 r^2)^{p/2},
 \qquad F=r^p-c\tau H.
$$
Use $\gamma=1$ at $s=0$, and $L=s$ when $r=0$. These conventions make $F$ continuous and even, with the required homogeneity, $F\le r^p\le |x|^p$, and $F(e)=-c\tau$. Only separate convexity remains.

## Verifying all three coordinate directions

Work at $r>0$. By homogeneity of the second derivatives it suffices to check points with $r=1$; all derivatives below are ambient directional derivatives, taken **before** normalizing $r$. Write $\partial_i$ for differentiation along $e_i$. Then
$$
 \partial_i^2 r^p=p\left(|v_i|^2-(v_i\cdot y)^2+\tau^2(v_i\cdot y)^2\right).
$$
This is at least $c_1\tau^2$ everywhere and at least $c_1>0$ outside the chosen neighborhoods of the $i$th pair of rays, for fixed $c_1$. With $R=(L^2+\tau^2 r^2)^{1/2}$, differentiating and discarding the nonpositive term containing $p-2$ gives
$$
 \partial_i^2 H \le p R^{p-2}
 \left((\partial_i L)^2+\tau^2|v_i|^2+|L|\,|\partial_i^2 L|\right).
\tag{1}
$$
We show, uniformly as $\tau\downarrow0$, that (1) is bounded by $C\tau$ in the $i$th neighborhoods and by $C/\tau$ elsewhere.

* If $|s|\le \exp(1/\tau)$, the cutoff is flat at one. Then $|\partial_i L|+|\partial_i^2L|\le C$. Since $R\ge\tau$, we have $R^{p-2}\le1/\tau$, and $R^{p-2}|L|\le R^{p-1}\le C$ because $p-1=\tau^2$. This gives the general bound. In the $i$th neighborhoods both derivatives of $L$ vanish, giving $C\tau$.

* If $\exp(1/\tau)<|s|<\exp(2/\tau)$, the first two derivatives of $\log(|s|/r)$ are bounded at $r=1$, so $|\partial_i\gamma|+|\partial_i^2\gamma|\le C\tau$. Thus $|\partial_i L|+|\partial_i^2 L|\le C$, and $|\partial_i^2 L|\le C\tau$ in the $i$th neighborhoods because $g$ is linear there. Here $R\asymp|s|$, so $R^{p-1}\le C$ and $R^{p-2}\le C\exp(-1/(2\tau))$. Apply (1).

* If $|s|\ge\exp(2/\tau)$, $L=s$ with zero second derivatives. The same exponential bound on $R^{p-2}$ proves the desired estimate even without a bound on $R^{p-1}$.

Consequently $c>0$ can be chosen independently of $p$ so that $\partial_i^2F\ge0$ for all $i$ wherever $r>0$. Near any nonzero point of the line $r=0$ the cutoff vanishes, and $F=r^p-c\tau(s^2+\tau^2 r^2)^{p/2}$ is $C^1$ across that line. At the origin the directional derivatives are continuous by homogeneity of order $p>1$ and boundedness of the first derivatives on the unit sphere for fixed $p$. Each coordinate line meets $r=0$ at most once, so its restricted first derivative is nondecreasing on the entire line. This proves separate convexity.

In dimension greater than three take the same function of the first three coordinates, independent of the others. $\square$
