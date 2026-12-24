# A smooth counterexample to the separately subharmonic conjecture

Research draft; not externally reviewed.

[Kazaniecki–Stolyarov–Wojciechowski, *Anisotropic Ornstein noninequalities*, Conjecture 15, p. 362](https://msp.org/apde/2017/10-2/apde-v10-n2-p04-p.pdf#page=14) asks whether an absolutely 1-homogeneous Lipschitz function on $\mathbb R^{2d}$ must be nonnegative if it is subharmonic in each paired plane $(x_j,x_{j+d})$, with the other variables fixed.

**Theorem.** No, already for $d=2$. There is such a counterexample which is smooth off the origin and has strictly positive Laplacian in both paired planes there. Adding dummy variables disproves the nonnegativity assertion for every $d\ge2$.

Let $\eta=1/20$, and put
$$
T x=(x_1+x_2,\ x_3+x_4,\ \eta x_4,\ \eta x_2),\qquad
G(y)=|y|-2y_3^2/|y|\quad(y\ne0),\qquad G(0)=0.
$$
Our counterexample is $F(x)=G(Tx)$. The map $T$ is invertible. Thus $F$ is smooth off the origin, is absolutely 1-homogeneous, and is Lipschitz; boundedness of the gradient of $G$ on the unit sphere gives the global Lipschitz bound by integrating along line segments (split at the origin if necessary). Moreover $F(T^{-1}e_3)=-1$.

Here is the subharmonicity check. For $y\ne0$ write $r=|y|$, $u=y/r$, $t=u_3^2$, and $P=I-uu^\top$. Radial differentiation gives $D^2G(y)u=0$. Differentiation on $u^\perp$ gives, as an identity on the whole space,
$$
H:=rD^2G(y)=(1+2t)P-4(Pe_3)(Pe_3)^\top.
$$
Indeed, for $w\perp u$, the second derivative of $y_3^2/|y|$ in direction $w$ is $(2w_3^2-t|w|^2)/r$. In particular $\|H\|_{\mathrm{op}}\le3$, since the tangential eigenvalues are $1+2t$ and $-3+6t$ (the latter direction is absent when $Pe_3=0$).

Taking the trace on the first paired plane amounts to summing $H[e_1,e_1]+H[e_2,e_2]$. If $s=u_1^2+u_2^2\le1-t$, this trace is
$$
(1+2t)(2-s)-4ts
\ \ge\ 1-t+6t^2
\ \ge\ 23/24 .
$$
For the second paired plane, the directions are $e_1+\eta e_4$ and $e_2+\eta e_3$. The scaled trace differs from the first by at most $6(2\eta+\eta^2)=123/200<23/24$. Both paired Laplacians are therefore strictly positive at every nonzero $x$. A slice that contains the origin is subharmonic on the punctured plane and is continuous and locally bounded above at the missing point, so the standard removable singularity theorem for subharmonic functions extends it across that point. All other slices are everywhere smooth. This proves the theorem.

The source itself gives an example where **ordinary** subharmonicity does not force the desired sign. The calculation above establishes the two **separate** plane inequalities on the very same function. The [affirmative proof of the paper's Conjecture 1](PROOF.md) is not in conflict: the polynomial-symbol circles used there allow a one-dimensional degeneration on successive quotients; arbitrary separate subharmonicity does not.
