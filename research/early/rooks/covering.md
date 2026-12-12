# A supplementary bound on two-direction coverings

For Sawhney and Stoner's [Question 23](https://arxiv.org/pdf/1801.10607#page=15) we can improve the upper bound in [the journal version, Theorem 3.7](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p009.pdf#page=12). The explicit small construction gives
$$
 a_{3,2}\le\frac{1748}{2475}=0.706262\ldots<\frac{1}{\sqrt2}.
$$
This is a partial result. The exact constant is still undetermined by this argument.

Use a cube $A\times B\times C$ of side 165. Represent a line by its two fixed coordinates. Lines of different types sharing a fixed coordinate meet in one point, where a two-direction rook covers both lines. Split the coordinate sets into groups of sizes
$$
 A=(37,95,33),\qquad B=(88,77),\qquad C=(40,88,37),
$$
with indices starting at zero. Choose the following complete blocks of lines:
$$
 \begin{array}{c|l}
 AB&A_0 B,\ A_1B_1,\ A_2B_0\\
 AC&A_1(C_0\cup C_2),\ A_2(C_0\cup C_1)\\
 BC&B_0C_1,\ B_1C_2 .
 \end{array}
$$
Every point lies on a chosen line. Indeed if the $AB$ line is absent, its types are $A_1B_0$ or $A_2B_1$. In each case the missing $AC$ lines have their $C$ coordinate in precisely the group covered by the corresponding $BC$ block.

Pair the lines as follows, using arbitrary bijections whenever the counts agree at a shared coordinate. Pair $A_1 B_1$ with $A_1(C_0\cup C_2)$ at $A_1$, and $A_0 B_1$ with $B_1 C_2$ at $B_1$. Split $B_0 C_1$ into three regular bipartite graphs of degrees 37, 18 and 33 by grouping cyclic diagonals modulo 88. Pair the first with $A_0 B_0$ at $B_0$ and the third with $A_2 C_1$ at $C_1$. Split $A_2 B_0$ by whether the difference of indices modulo 11 lies in $\{0,1,2,3,4\}$. The first graph has degrees 40 at $A_2$ and 15 at $B_0$, the second 48 and 18. Pair the first with $A_2 C_0$ at $A_2$ and the second with the remaining degree-18 graph at $B_0$. These pairings use all chosen lines exactly once. Centers cannot coincide, as two rooks through one point would share one of its three lines.

The [explicit check](checkcover.py) constructs
$$
 95\cdot77+37\cdot77+37\cdot88+33\cdot88+33\cdot40+33\cdot48=19228
$$
rooks and checks all $165^3$ points. To scale by an integer factor $h$, replace each coordinate value by $h$ copies. For each original rook place $h^2$ copies in its block indexed by triples summing to zero modulo $h$, with the original directions. Each original covered line thereby covers every point in its enlargement. Taking the limit gives the claim.

## Varying the proportions

One can lower the bound slightly further without a large enumeration. Let $x=53304/100000$, $a=22447/100000$, $d=x(x-a)/(3x+a-1)$ and take proportions
$$
 A=(a,1-a-d,d),\qquad B=(x,1-x),\qquad C=(1-x-a,x,a).
$$
All are positive. Take a side length $n$ sufficiently divisible to clear the denominators below. Use the same blocks. In the $B_0 C_1$ split take degrees $n$ times $a,x-a-d,d$ respectively, all positive. For $A_2 B_0$ take the first graph to occupy a fraction $(1-x-a)/x$ of the edges at every vertex, by using residues of the difference modulo the reduced denominator of this fraction with both part sizes divisible by that denominator. Its degree at $A_2$ matches $C_0$. The second graph has degree at $B_0$ equal to $nd(2x+a-1)/x=n(x-a-d)$, as required. Thus all pairings work. The normalized count is
$$
 (1-d)(1-x)+ax+2dx
 =\frac{24236279383597}{34316250000000}<0.706262468 .
$$
See also the [lower certificate](flags.md). The exact value remains open.
