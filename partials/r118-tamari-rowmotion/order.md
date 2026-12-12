# Exact order on every staircase stack

Let $\nu=(NE)^p$ with $p\ge 1$. For every alt $\nu$-Tamari lattice, including the classical Tamari lattice, the order of piecewise-linear rowmotion on the entire real clique polytope is

$$
d_p=\begin{cases}
1 & p=1,\\
2 & p=2,\\
2p & p\ge 3.
\end{cases}
$$

The same order holds on every denominator grid and for the positive maximal-clique birational action with any fixed numerator $H>0$ from [the stack conjugacy](PROOF.md). Here order means the least positive iterate that fixes every point. Individual orbits may be shorter.

## Proof

By the stack conjugacy it suffices to align all rows at column one. In the coordinates of [the proof](PROOF.md), this gives the poset

$$
P=\{(i,j)\in\mathbb Z_{>0}^2:i+j\le p\}
$$

in coordinatewise order. Every comparable pair spans a full rectangle, so the maximal cliques are exactly the maximal chains. Let $\sigma$ transpose the coordinates. We first show that the $p$th power of the aligned sweep is $\sigma$.

On positive variables the increasing sweep $B_H$ is birational antichain rowmotion in [Joseph and Roby, Definitions 3.1–3.4](https://arxiv.org/abs/1909.09658v3), with $C=H$. Their Theorem 3.6 gives

$$
B_H=D\,O_H\,D^{-1},\qquad
(Df)(v)=\frac{f(v)}{\sum_{u\lessdot v}f(u)}.
$$

Here $O_H$ is birational order rowmotion with bottom and top labels $1,H$, and the sum for a minimal element uses the added bottom label $1$. The map $D$ commutes with $\sigma$ since transposition preserves covers. Our $P$ is precisely $\nabla(p)$ in [Grinberg and Roby, Definition 18.1 and Theorem 18.6](https://arxiv.org/abs/1402.6178v8), which gives $O_H^p=\sigma$. The rational identity specializes to every positive labeling because all denominators in the toggle formulas stay positive. Thus $B_H^p=\sigma$. The inverse sweep has the same $p$th power because $\sigma$ is an involution.

Take $H=t$ and labels $t^{x_v}$, apply base-$t$ logarithms and let $t\to\infty$. The positive toggle formulas then give $T^p=\sigma$ for the PL sweep $T$. In particular both actions have order dividing $2p$.

For $p\ge 2$ let $E_r$ be the indicator of the rank $i+j=r+2$, for $0\le r\le p-2$. The PL orbit of zero is

$$
0\longmapsto E_0\longmapsto E_1\longmapsto\cdots
\longmapsto E_{p-2}\longmapsto 0.
$$

Indeed we can sweep by increasing rank. Every maximal chain meets each rank once. Starting at $E_r$, all earlier ranks are blocked by rank $r$. Its labels then toggle to zero, the next rank fills if present, and that rank blocks every later one. The same rule fills just the minimum when starting at zero. Thus the order is a multiple of $p$ even on the integer grid. For $p\ge3$, $\sigma$ moves the singleton indicator at $(1,2)$, so the order exceeds $p$ on every grid. This proves the claimed PL order there and on the full polytope.

Every maximal chain has $p-1$ elements. Consequently the scaling $X\mapsto H^{1/p}X$ conjugates $B_1$ to $B_H$ toggle by toggle. A power acting identically for any fixed $H>0$ therefore acts identically for all $H>0$ and tropicalizes to the identity for $T$. This gives the matching birational lower bound. For $p=2$ the single toggle is $x\mapsto1-x$ or $X\mapsto H/X$, and for $p=1$ the shape is empty.

## Direct check

For $2\le p\le7$ I checked every one of the 63 distinct stacks using the maximal-clique enumeration in [check.py](check.py). In each case two test points had least period $d_p$, one for each action. The script below uses integer PL labels at a common cap, equivalent to dividing all labels by that cap to obtain a point of the unit polytope. Run it from this directory.

~~~python
from fractions import Fraction
from check import boxes, sweep

for p in range(2, 8):
    d = 2 if p == 2 else 2*p
    for mask in range(1 << (p-2)):
        rows, off = [], 0
        for i in range(p-1):
            rows.append(range(off, off+p-1-i))
            off += (mask >> i) & 1
        cells = boxes(rows)

        def period(x, cap):
            y = x
            for k in range(1, d+1):
                y = sweep(y, cells, cap, Fraction(7, 3))
                if y == x:
                    return k

        pl = {v: 1 << k for k, v in enumerate(cells)}
        positive = {v: Fraction(k+2, k+4) for k, v in enumerate(cells)}
        assert period(pl, 1 + (1 << len(cells))) == d
        assert period(positive, None) == d
~~~
