# Counterexamples to the Freyer–Henk lattice-translation conjecture in every dimension at least three

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Write $G(S)=\#(S\cap\mathbb Z^n)$. In the [remark following (3.3), part (1), of *Bounds on the Lattice Point Enumerator via Slices and Projections*](https://doi.org/10.1007/s00454-021-00310-7), Freyer and Henk conjectured that every origin-symmetric lattice polytope $P\subset\mathbb R^n$ satisfies
$$
 G(P+t)\le 2^{n-2}G(P)\quad(t\in\mathbb R^n).
$$
This is false for every $n\ge3$. The smallest dimension already permits $G(P)=19$ and $G(P+t)=39$.

The target is the **full count for a single polytope**, not the leading nonconstant coefficient of a translation enumerator. Compare [Freyer–Hofstätter, *Counting Lattice Points in Translations: Uniqueness and Existence Results*, p. 5, discussion after Corollary F and Theorem G](https://arxiv.org/pdf/2610.26523v2#page=5). That paper recalls the conjecture and treats, in particular, sufficiently large uniform dilations of each fixed polytope under a condition on the translation. The parameter below changes only the height. The dimension-two result of Wills is unaffected.

## Construction

Set $m=n-3$. Use coordinates $(x,z,r)\in\mathbb R^2\times\mathbb R^m\times\mathbb R$, omitting $z$ if $m=0$. Define
$$
 a=(1,0),\qquad b=(0,1),\qquad c=(-1,-1),\qquad T=\operatorname{conv}\{a,b,c\},
$$
$$
 f(x)=(x_1+x_2)/2,\qquad w_a=w_b=1/2,\qquad w_c=1 .
$$
For an integer $h\ge1$ put
$$
 U_h=\bigcup_{x\in\{a,b,c\}}
 \{x\}\times\left(f(x)\mathbf1+[-w_x,w_x]^m\right)\times\{h\},
 \qquad P_h=\operatorname{conv}(U_h\cup(-U_h)).
$$
The three boxes in $U_h$ have $z$-coordinates in $[0,1]^m,[0,1]^m,[-2,0]^m$, respectively, so $P_h$ is a lattice polytope. It is origin-symmetric and full-dimensional: one has all $m$ directions in the boxes, two further independent directions in their horizontal projection, and both heights $\pm h$.

For $\delta=(1/3,-1/3)$ take $t=(-\delta,0,0)$. We will prove the exact counts
$$
 G(P_h)=2h+3\cdot3^m+4\cdot2^m,\qquad
 G(P_h+t)=(2^{m+1}+1)(2h+1). \tag{1}
$$

## Untranslated count

The $x$-projection is the hexagon
$$
 B=\operatorname{conv}(\pm a,\pm b,\pm c)
 =\{x:|x_1|,|x_2|,|x_1-x_2|\le1\}.
$$
Its integral points are the six vertices and $0$. Above a vertex the fiber is exactly its defining box at one height, since the projection is extreme there. These six fibers contribute $4\cdot2^m+2\cdot3^m$ points.

Throughout $P_h$ the affine residuals $z_j-f(x)$ have absolute value at most one. Equality for even one coordinate forces a convex representation supported entirely above $c$ and $-c$, since over the other four vertices the residuals have absolute value at most $1/2$. In particular such equality at $x=0$ forces equal weights at $c$ and $-c$ and thus height zero. Over $x=0$, the fiber at $r=0$ contains the entire cube $[-1,1]^m$ by averaging the opposite boxes above $c,-c$. At each other integer height between $-h$ and $h$, the only possible integral $z$ is zero, and this occurs: the points $(0,0,\pm h)$ are obtained by taking equal weights on the centers of the three boxes at each height. This proves the first formula in (1).

## Translated count

Count in $P_h$ with $x\in\delta+\mathbb Z^2$ and $z,r$ integral. The hexagon inequalities leave exactly
$$
 x=(1/3,-1/3),\quad(-2/3,-1/3),\quad(1/3,2/3).
$$
All three belong to $T\cap(-T)$: this intersection is given by
$$
 |x_1+x_2|,\ |2x_1-x_2|,\ |2x_2-x_1|\le1
$$
by the barycentric coordinates in $T$. For each of these $x$, the entire box
$$
 \{x\}\times\left(f(x)\mathbf1+[-1/2,1/2]^m\right)\times[-h,h]
$$
lies in $P_h$. Indeed, at height $h$ combine the three defining boxes with the barycentric weights of $x$ in $T$, taking the same residual vector in $[-1/2,1/2]^m$ for all three. Linearity of $f$ gives the stated center. The argument at $-h$ uses $-T$, and convexity fills the interval.

None of the three $x$ lies on the diagonal through $c,-c$, so the equality observation above gives $|z_j-f(x)|<1$ throughout each fiber. The three centers $f(x)$ are $0,-1/2,1/2$, respectively. Thus all integral $z$ already lie in the displayed boxes, contributing $1,2^m,2^m$ choices at each of the $2h+1$ integer heights. This proves (1).

Since $2^{n-2}=2^{m+1}$, the ratio in (1) tends to $2^{n-2}+1$. For a concrete counterexample in every dimension one may take $h=10\cdot6^m$: indeed
$$
 2^{m+1}(3\cdot3^m+4\cdot2^m)\le14\cdot6^m<2h.
$$
In dimension three $h=6$ already gives $39>2\cdot19$. No optimal translation factor is claimed.
