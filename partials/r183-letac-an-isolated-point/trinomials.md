# The three-point case with a gap of at most three lattice units

*Proposed proof · 12 December 2026 · exact finite check in Section 4*

**Theorem.** Let $X$ have three integer support points. Divide their two
successive gaps by their greatest common divisor. If either reduced gap
is at most three, and $X+Y$ is uniform on its support for some independent
finitely supported integer-valued $Y$, then both $X$ and $Y$ are uniform
on their supports.

[Kenjaev](https://doi.org/10.5281/zenodo.23311094) already treats reduced gap **three** for all lengths. We retain this proof as background for [gap four](../r184-letac-three-points/PROOF.md). The argument
also gives a short proof for reduced gap two, previously treated by
[Ghidelli](https://arxiv.org/abs/2209.09843) and
[Dvorsky](https://arxiv.org/abs/2608.19173v2) with the companion paper he
cites. We claim no priority for that case or for prior finite exclusions.
This is a special case of [Green's Problem 28](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf).
The [progression theorem](PROOF.md) is a separate argument for larger
spacings. Neither theorem covers all three-point supports.

## 1. The forced starts

Normalize as in [Section 1 of the progression proof](PROOF.md).
If the two gaps have common divisor $g$, restrict the cofactor to terms
whose indices are multiples of $g$ and replace $z^g$ by $z$. This still
gives a binary product with constant term one, since the first factor
uses only multiples of $g$. If the first factor is binary, the original
cofactor is binary by division at zero. Thus we need to exclude
$$
F=(1+a z^b+z^n)Q,\qquad 0<a<1,\qquad
f_i=q_i+a q_{i-b}+q_{i-n}, \tag{1}
$$
where $F$ is binary, $Q$ is nonnegative, $f_0=q_0=1$, and the letters
$f_i,q_i$ denote coefficients extended by zero to negative indices.
Reflect both variables if needed to take $b$ as the smaller reduced gap.
Then $n\ge2b$, $\gcd(b,n)=1$ and $b\le3$. All $q_i\le1$.

Before index $n$, each residue class modulo $b$ begins with zeros until
its first product digit one. From there all its digits are ones up to
$n-1$, with strictly positive cofactor coefficients. Indeed the cofactor
starts at one and iterates $t\mapsto1-at$. Also $q_n=q_{n-b}=0$ since
$q_0=1$ consumes $f_n$. This rules out $b=1$ and shows that the class of
$n$ starts exactly at $n$.

For $b=3$ there is one more class, that of $2n$. Its first one must be
at
$$
s=2n+3.
$$
Suppose the first one were at $j\le2n$. Then $q_{j-n}=0$ by the preceding
paragraph, including $q_n=0$ at the endpoint. Thus $q_j=1$. At $n+j$
this forces $q_{n+j-3}=0$. Yet $n+j$ is divisible by three, and for
every positive multiple $i$ of three below it, $q_{i-n}=0$ because
$i-n$ is in the third class and less than $j$. Starting from zero index,
the same iteration gives $q_{n+j-3}>0$, a contradiction. Finally
$q_{n+3}=a>0$ by (1), since $q_3=1-a$. This forces $f_s=1$.
Through index $s$, the class of zero keeps iterating with no contribution
from the third class, and the class of $n$ receives positive contributions
from the class of zero. Thus no started class has dropped a digit by $s$.

Let $T=n$ if $b=2$, and $T=2n+3$ if $b=3$. Take the first $N>T$ with
$f_N=0$, which exists by finiteness. We have
$$
(1-z^b)F=1+z^n+E(z)+\sum_{j\ge N}d_j z^j,\qquad
E(z)=\begin{cases}0&b=2,\\ z^{2n+b}&b=3,\end{cases}
\quad |d_j|\le1. \tag{2}
$$

## 2. A small root in a chosen direction

The coefficient $a$ is an algebraic integer, being a coefficient of a
monic factor of $F$. Its nonzero integer norm and $0<a<1$ imply that
a conjugate $c$ has $|c|>1$. The conjugate trinomial $1+cz^b+z^n$
also divides $F$.

Write $m=n/b$. We show this trinomial has a root $z$ with
$$
|z|\le r=e^{-L/n},\qquad
L=\begin{cases}(\log m)/3&m<20,\\ 2(\log m)/3&m\ge20.\end{cases} \tag{3}
$$
Choose a direction $\theta$ with $ce^{ib\theta}=-|c|$ so that
$e^{in\theta}$ lies within angle $\pi/b$ of $-1$. This is possible
because the $b$ choices give evenly spaced directions after taking
$n$th powers. Conjugating the equation if needed, write
$e^{in\theta}=e^{i\phi}$ with $\pi-\pi/b\le\phi\le\pi$.

For $x\ge L$ put $A=|c|e^{-x/m}$ and $v=e^{-x}$. We seek
$z=e^{i\theta}e^{(-x+iy)/n}$, or equivalently
$$
A e^{iy/m}-v e^{i(\phi+y)}=1.
$$
On $0\le y\le\pi-\phi$ the imaginary part on the left increases strictly
from a nonpositive to a nonnegative value, so there is a unique zero
$y=y(x)$ varying continuously with $x$. This includes the singleton
interval for $\phi=\pi$. At this zero the real part is
$$
A\cos(y/m)+\sqrt{v^2-A^2\sin^2(y/m)}.
$$
It tends to zero as $x\to\infty$. At $x=L$ it is at least one.
Indeed, writing $t=y/m\le\pi/n$, this is immediate if $A\cos t\ge1$.
Otherwise $A\in[e^{-L/m},\sec t]$, so convexity in $A$ gives
$$
|1-A e^{it}|\le
\max\left(\frac{\sqrt{L^2+(\pi/b)^2}}{m},\tan(\pi/n)\right)
\le e^{-L}.
$$
For the first endpoint use $|1-e^w|\le|w|$ for $\Re w\le0$.
This bound makes the square root at least $1-A\cos t$, as required.
Continuity proves (3).

For the last numerical inequality, $m\ge7/3$ and $n\ge5$.
The bound $\sqrt{L^2+(\pi/2)^2}\le m e^{-L}$ holds at the left
endpoint of each range ($7/3$ and $20$), then persists since the
derivative in $\log m$ of the right side exceeds that of the left.
Also $m\tan(\pi/(bm))$ decreases with $m$ for fixed $b$. For $m<20$
check $b=2$ at $m=5/2$ using $\tan(\pi/5)=\sqrt{5-2\sqrt5}<0.73$,
and $b=3$ at $m=7/3$ using $\tan(\pi/7)<1/2$. For $m\ge20$,
$m\tan(\pi/n)\le20\tan(\pi/40)<2$.

## 3. Bounding the first missing digit

Evaluate (2) at the root from (3). Since $1+z^n=-cz^b$, division by
$|z|^b$ gives
$$
1< |c|\le r^{2n}+\frac{r^{N-b}}{1-r}. \tag{4}
$$
For $m\ge20$ we may use the stronger direct bound
$|c|\le r^{2n}/(1-r)$ because all the terms after $1+z^n$ begin
at indices at least $2n+b$. For $b=2$ this follows from
$f_i=1$ for $n\le i<2n+b$: the even class up to $2n-2$ iterates
without a contribution from the odd class, $f_{2n}=1$ follows from
$q_{2n-2}>0$, and the odd class receives positive even coefficients
through $2n-1$. At $2n+1$ it receives $q_{n+1}>0$.
For $b=3$ it follows from (2). Therefore
$$
|c|\le m^{-4/3}(1+n/L)
\le m^{-4/3}+\frac{9}{2m^{1/3}\log m}<1,
$$
a contradiction.

For $m<20$, if $N\ge15n+b$ then (4) gives
$$
|c|\le m^{-2/3}+m^{-5}\left(1+\frac{9m}{\log m}\right)<1.
$$
The last expression decreases and is below $0.95$ already at $m=7/3$.
Thus it remains to exclude $T<N<15n+b$ for $2b<n<20b$.

## 4. Exact finite check

At $N$ nonnegativity in (1) forces $q_{N-b}=q_{N-n}=0$. Below $N$
the digits are known from (2). Generate polynomials
$$
u_i(X)=f_i-Xu_{i-b}(X)-u_{i-n}(X),\qquad u_i=0\quad(i<0),
$$
using the uninterrupted digit pattern. For each candidate $N$, the two
polynomials $u_{N-b},u_{N-n}$ would have a common root $a\in(0,1)$.
[The exact check](checks/trinomials.py) computes their polynomial gcd
over the integers, strips endpoint roots and counts real roots in the
remaining interval. None occur in 5,562 tests for spacing two and 15,408
for spacing three. Run
`python3 partials/r183-letac-an-isolated-point/checks/trinomials.py` from the repository
root with SymPy (tested with 1.14.0). The finite check is part of the proof.
