# A quadratic identity for completely multiplicative functions on the Gaussian integers

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r541.md). This is not peer review or formal verification.

Proposed proof; the argument has received a separate internal read, not external peer review.

[Kátai, Khanh and Phong (2025), *On the equation $F(n^2+1)=bF(n^2-1)+c$*, Conjecture 3, p. 188](https://ac.inf.elte.hu/Vol_058_2025/177_58.pdf#page=12) introduce a completely multiplicative function $H$ on $\mathbb Z[i]$, but print $F$ on the right of the second equation. The article's earlier $F$ on positive integers is not defined at general Gaussian arguments. We prove the natural one-function reading ($F=H$), in fact allowing a separate completely multiplicative function on the right. This does not settle the article's smoothness conjectures or remove the hypothesis from its conditional classification over the positive integers. In particular, interpreting the extra symbol as an arbitrary extension of a multiplicative function on positive integers is not sufficient, as the example at the end shows.

**Theorem.** Let $H,F:\mathbb Z[i]\to\mathbb C$ satisfy $G(zw)=G(z)G(w)$ for all Gaussian integers $z,w$ and $G=H,F$. If
$$
 H(z^2+1)=F(z^2-1)+2 \qquad(z\in\mathbb Z[i]),                  \tag{1}
$$
then either $H(z)=F(z)=z$ for every $z$ or $H(z)=F(z)=\overline z$ for every $z$. Both pairs work.

## 1. Initial values

A constant multiplicative function is zero or one. At $z=0$, $H(1)\in\{0,1\}$ and $F(-1)^2=F(1)\in\{0,1\}$ force $H(1)=1$, $F(-1)=-1$, so $F$ is nonconstant and $F(0)=0$. Then $z=1$ gives $H(2)=2$. Thus $H$ is also nonconstant, $H(0)=0$, and $z=i$ gives $F(2)=2$.

Write
$$
 a=H(i),\quad b=F(i),\quad u=H(1+i),\quad v=F(1+i).
$$
We have $a^4=1$, $b^2=-1$, $u^2=2a$, $v^2=2b$. Applying (1) at $iz$ gives
$$
 F(z^2+1)=2-a^2 H(z^2-1).                                      \tag{2}
$$
At $z=2-i$ equation (1) reads $4u/a=2F(1-2i)+2$. Hence at $z=1+i$ it gives
$$
 H(1+2i)=F(-1+2i)+2=3-2u/a.
$$
Using (2) at $z=2+i$ now gives
$$
 4v=2-2a^2 H(1+2i),\qquad v=au+(1-3a^2)/2.
$$
If $a=1$ then $v=u-1$ is real, contrary to $v^2=\pm2i$. If $a=-1$ then $u=\pm i\sqrt2$ and $v=-u-1$ has square with real part $-1$, also impossible. Thus $a=\pm i$, and $u=\pm(1+a)$. The negative choice gives $v=3-a$, incompatible with $v^2=\pm2i$. Therefore $u=v=1+a$ and $b=a$.

Conjugate both output functions if needed so that $a=b=i$. Both now agree with the identity on $0$, the units, $2$ and $1+i$. By unit rotations they agree with it on every $x+iy$ with $|x|+|y|\le2$. Since $a^2=-1$, equations (1) and (2) are symmetric and become
$$
 G(z+i)G(z-i)=G'(z+1)G'(z-1)+2,
 \qquad (G,G')=(H,F),(F,H).                                    \tag{3}
$$

## 2. Propagation by shells

For $s\ge3$, suppose both functions agree with the identity on the shell $|x|+|y|=s-2$ and at one point $x+iy$ with $x,y\ge1$, $x+y=s$. They then agree with it on the entire shell of radius $s$.

Indeed for $x\ge2$, $y\ge1$, $x+y=s$, equation (3) at $z=x-1+iy$ is
$$
 G(x-1+i(y+1))G(x-1+i(y-1))
 =
 G'(x+iy)G'(x-2+iy)+2.
$$
The second factor on each side is a known nonzero value from the smaller shell. Using both ordered pairs $(G,G')$, knowledge of both functions at either outer point determines both at the other. Since the identity satisfies the same equation, propagation along this chain and unit rotations give every non-axis point. Finally (3) at $z=s-1$ determines both values at $s$, using $s-2\ne0$, and rotations give the remaining axes.

Induct in pairs. Suppose the result is known through radius $2m-2$, $m\ge2$. On the shell of radius $2m$ we know the point $m+im=m(1+i)$ by multiplication since $m\le2m-2$. Propagate on that shell first. Its point $(2m-1)+i$ then supplies the missing starting point on the shell of radius $2m-1$, since
$$
 (2m-1)+i=(1+i)\big(m-i(m-1)\big).
$$
Divide by the common nonzero value at $1+i$ and rotate by $i$ to reach $(m-1)+im$. Propagation on the odd shell completes the induction and the proof.

If the extra symbol instead denotes an *arbitrary* extension of a function multiplicative only on positive integers, the assertion would not follow. For instance take $H(0)=0$ and $H(z)=z(-1)^{v_{1+i}(z)}$ for $z\ne0$. This completely multiplicative function fixes rational integers since the valuation at $1+i$ of each nonzero rational integer is even, but does not fix $1+i$ and has $H(i)=i$. Then $F(w)=H(w+2)-2$ fixes rational integers and satisfies (1), without the required Gaussian multiplicativity.
