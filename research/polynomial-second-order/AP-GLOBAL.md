# Pointwise finite branching, resonance, and the polynomial classification

Research draft. Here the algebro-Painlevé property (AP) means exactly this on a disk $\Omega$ or on the plane: for **each** regular solution germ at **each** base time, its continuations around closed paths in $\Omega$ return only finitely many values there. We impose no uniform bound on branches. Compare [Halburd, Definition 1.1 and Theorems 4.3–4.4](https://arxiv.org/pdf/2502.15103#page=3). The degree restriction and the resonance conditions are already present in that work. We give a direct justification with the stated pointwise quantifiers and combine it with the [quintic result](AP-QUINTIC.md). In particular we do not infer finite branching of a limiting equation merely by rescaling solutions, or assume that a logarithmic formal expansion already contradicts pointwise finiteness.

## 1. Scope

Consider
$$
 y''=L y^n+\sum_{j=0}^{n-2} a_j(z)y^j,\qquad n\ge2,\qquad L\ne0\ \text{constant}.
 \tag{1}
$$
For $n=2,3,5$ take $L=6,2,3/4$ respectively by constant scaling.

**Theorem.**

1. On **any disk** with analytic coefficients, for each of the degrees $2,3,5$, AP holds exactly for the following right sides, with $a$ affine and $\gamma$ constant:
$$
 6y^2+a,\qquad 2y^3+ay+\gamma,\qquad
 \tfrac34 y^5+a y^3+(a^2/4+\gamma)y .
 \tag{2}
$$
2. On the **entire plane** with polynomial coefficients $a_j(z)$ and arbitrary degree $n\ge2$, AP holds exactly for (2). This also treats any extra polynomial $y^{n-1}$ coefficient after translation to (1).

These are not claims about all rational accelerations. Nor do we need a degree-exclusion argument on a bounded disk in the second assertion. For (1) the degree-$2,3$ conclusions are the classical first and second Painlevé forms and their autonomous limits; the additional issue after resonance in degree five is dealt with in [AP-QUINTIC](AP-QUINTIC.md).

## 2. The inverse chart at infinity

Write
$$
 g=\gcd(2,n-1),\quad p=2/g,\quad e=(n-1)/g,\quad
 D=2(p+e)=p(n+1),\qquad C=2L/(n+1),\quad
 b_j=2a_j/(j+1).
$$
In this proof $D$ is an integer, not differentiation. With $v=y'$, put
$$
 E=v^2-C y^{n+1}-\sum b_j y^{j+1}.
$$
Use $y=u^{-p}$, $v=u^{-p-e}\eta$ and the sign chart $\eta\sim\sigma\sqrt C$ at $u=0$, $\sigma=\pm1$. If $p=2$, changing $u$ to $-u$ switches signs, so one can always choose the positive sign. The equations become
$$
 \eta^2=q(u,z)+u^D E,\quad q=C+\sum b_j u^{p(n-j)},\quad
 z_u=-p u^{e-1}/\eta,\quad
 E_u=\frac{p}{\eta}\sum b_j' u^{e-1-p(j+1)} .
 \tag{3}
$$
In the last formula the most negative possible exponent is $-e-1$. Expand it with $\eta$ replaced by $\sigma\sqrt q$ and define
$$
 P(u,z)=\sum_{l=1}^e r_l(z) u^{-l},\qquad
 r_l=\frac1l[u^{-l-1}]\frac{p}{\sigma\sqrt q}\sum b_j' u^{e-1-p(j+1)},\qquad F=E+P.
$$
Thus $P_u$ cancels all powers below $-1$ (here the partial derivative keeps $z$ fixed). The term $P_z z_u$ starts at $-1$. Substituting $E=F-P$ does not change these singular coefficients since $D-e>e$. We have
$$
 \frac{dF}{du}=\frac{R_\sigma(z)}{u}+\text{an analytic function of }(u,z,F)
 \tag{4}
$$
near $u=0$ for bounded $F$, where the residue $R_\sigma$ is the coefficient of $u^{-1}$ in the preceding expansion including $P_z z_u$. For $p=2$ the two residues agree by the coordinate change.

For later use put $u=sw$, $z=z_0+s^e X$, $U=s^p y$, $V=s^{p+e}v$, $k=s^D E$, $f=s^D F$. Then
$$
 X_w=-p w^{e-1}/\eta,\qquad
 \eta^2=q(sw,z)+w^D f-\sum_{l=1}^e s^{D-l} r_l(z) w^{D-l},
$$
$$
 f_w=s^D R_\sigma(z)/w+s^{D-e}G(s,w,X,f).
 \tag{5}
$$
Here $G$ is analytic near $w=0$ for bounded $X,f$, and on this chart
$$
 |G|\le C_0\big(|s|^{e+1}+|w|^{D-e-1}\big).
 \tag{6}
$$
Indeed the part in (4) computed with $1/(\sigma\sqrt q)$ after removing the residue is regular in $u$, giving $O(s^{D+1})$ in $f_w$. Replacing this reciprocal by $1/\eta$ costs at most a constant times $|w|^D|f|+\sum |s|^{D-l}|w|^{D-l}$, multiplied by $O(|s|^{D-e}|w|^{-e-1})$ in the scaled system. This gives (5)–(6). The equations are analytic except for the displayed simple pole also on $|w|\le1$ when $s,f$ are sufficiently small, by the same formulas.

## 3. What a nonzero residue does to actual return maps

We prove that AP forces $R_\sigma=0$ identically for each sign. Suppose otherwise and choose $z_0$ at which every nonidentically-zero residue is nonzero. The arguments below use only loops at times $z=z_0+s^e X$ with uniformly bounded $X$ and $s\to0$.

First consider a sequence of scaled initial phases converging to a finite point on
$$
 V^2=1+C U^{n+1}.
 \tag{7}
$$
In particular $k\to1$. Use phase coordinate $U$ when $V\ne0$ at the limit and $V$ otherwise. At $s=0$ one has $dX=dU/V$, $k$ constant. Take a path on (7) from this limiting point to the infinity of a sign $\sigma$ with $R_\sigma(z_0)\ne0$. Stay away from the other infinities and use a small $w$ disk at the end. For $s\ne0$ follow these coordinate paths to the edge of the small disk, make one positive turn around $w=0$, then reverse the coordinate paths to the **initial phase coordinate**. Nearby starting points are connected by a short segment in the starting chart. In these instructions one integrates (3) in scaled form or (5), using $U$ away from $V=0$, and $V$ near its zeros where $dV/dX$ is nonzero. Solutions along the fixed paths depend analytically on scaled initial data and $s$ by the analytic ODE theorem on finitely many compact arcs. All these paths are genuine analytic continuations in time, since the time projection is locally regular on the paths used.

The change on this return, not yet at the original time, is
$$
 \delta k=s^D B+o(|s|^D),\qquad
 \delta X=-s^D B\,\partial_k T_\infty+o(|s|^D),
 \qquad B=2\pi i R_\sigma(z_0).
 \tag{8}
$$
Here $T_\infty$ is the unperturbed time from the initial coordinate to infinity along the chosen path, differentiated at energy $k=1$ with the starting phase coordinate held fixed. To see (8), first consider only the small circle in (5). Removing the singular term gives a regular analytic system which returns identically: take the disk small enough that solutions through the entering data extend over the disk. On the circle the added term first changes the Taylor expansion in $s$ at order $D$. At that order its effect is computed by the inhomogeneous variational equation of the $s=0$ system, with forcing $(0,R_\sigma(z_0)/w)$ in $(X,f)$. By variation of constants and the residue formula, this is the effect of the vector $(0,B)$ at $w=0$ transported back by the unperturbed linearized flow. In detail the fundamental matrix from $0$ is analytic and invertible in the disk and equals the identity there at $0$; integrating its inverse times the forcing around the circle gives $(0,B)$. The rest of the path simply conjugates by regular transports. At $s=0$ the transport to infinity takes $(X,k)$ to $(X+T_\infty(k),k)$, proving (8), uniformly near the limiting data. Negative or double turns multiply the leading changes by their winding numbers.

At a finite limiting phase, close the time change by a short regular flow. Over this step (3) in the original variables, or $dE/dz=-\sum b_j'y^{j+1}$, gives $dk/dX=O(|s|^{D-e})$ in bounded phase coordinates. Thus the change of **unscaled** $E$ on the full loop is $B+o(1)$. If $U$ is the phase coordinate, the change in $U$ on the last step is $-V\delta X+o(|s|^D)$.

We will need two variants.

* The starting phase may approach an infinity with **identically zero** residue, using $w,f$ as the starting chart and $f\to1$. Transport out in this regular chart and back as before. Formula (8) holds with $f$ in place of $k$. We may require $\partial_k T_\infty\ne0$ here, and also in the finite case $U\to0,V\to\pm1$. Indeed one may add a closed cycle with nonzero period of the holomorphic form $dU/V$ on (7); such a period exists because the form is nonzero. At energy $k$ its continued period scales by $k^{1/(n+1)-1/2}$, so its derivative is nonzero.

  To return to $X=0$ after (8), the regular starting chart has $X(w)=X(0)+\psi(w)^e$ with $\psi(0)=0$ a uniformly invertible analytic coordinate. Here $X(0)$ denotes time at **chart coordinate** zero. At least one of a chosen signed turn and its double returns to a noncritical time, since their critical times differ to leading order by the nonzero time shift in (8). Indeed the derivative of critical time in initial time tends to one and its derivative in energy to zero as the starting $w$ tends to zero. For the noncritical return lift a segment of length $O(|s|^D)$ in time, with a small detour of comparable or smaller length past the critical value if necessary. This gives
$$
 \int |w|^{e-1}|dw|=O(|s|^D),\qquad \int |dw|=O(|s|^{D/e}),
$$
  by the power map (the integral of $|t|^{1/e-1}$ on a segment of length $l$ is $O(l^{1/e})$, and the same bound holds on a semicircular detour). By (5)–(6) the change in $f$ on this last step is $o(|s|^D)$ since $D-e-1\ge e-1$. Thus the change in the unscaled $F$ is $B+o(1)$ times the chosen winding to leading order.
* If instead the starting phase itself is far out in an **incompatible** infinity chart, in the sense that $|y|\to\infty$ and $\eta\to\sigma\sqrt C$ with $R_\sigma(z_0)\ne0$, one can use the starting $u=y^{-1/p}$ as $s$. Then $w=1$ initially and $f\to0$, with the correct choice of root. The unperturbed scaled system with $f=0$ is regular in the inverse chart on $|w|\le1$; the same holds for the regular part at nearby data for small $s$. Make a signed turn starting at $1$ on this circle. The variational calculation in (5) gives $\delta f=s^D B+o(|s|^D)$ for a positive turn, and $\delta X=O(|s|^D)$. Time is regular at $1$, so closing the time shift changes $f$ by $o(|s|^D)$. Again the unscaled $F$ changes by $B+o(1)$ with the chosen sign. This argument does **not** require the unscaled $F$ to stay bounded near a logarithmic singularity.

## 4. A finite orbit contradicts that displacement

First the orbit of any regular germ at $z_0$ is finite in pairs $(y,v)$, not just in $y$. Otherwise infinitely many derivatives occur at a fixed value. If a subsequence is bounded, a common disk of analytic existence gives infinitely many distinct values at a generic nearby point, avoiding the countably many pairwise coincidence sets, contrary to AP there by conjugating the paths. If $|v|\to\infty$, choose $s^D=1/E$; then $U\to0$, $V\to\pm1$ on a subsequence. The finite case of (8), taking $\partial_k T_\infty\ne0$, gives nonzero changes in the returned $y$ tending to zero, of order $|s|^{D-p}$. This contradicts finiteness at $z_0$.

Define a single modified energy $\mathscr H$ equal to $E+P$ near either infinity and $E$ elsewhere, with smooth cutoffs. More explicitly use $E+\chi P$ for $|y|$ large and $\eta$ in disjoint small neighborhoods of $\pm\sqrt C$; the cutoff equals one for sufficiently large $|y|$ and sufficiently close $\eta$, and vanishes outside the indicated regions. For $p=2$ use the sign selected by the choice of $u$ (or use symmetric cutoffs: the correction is unchanged under simultaneous sign changes of $u,\eta$ by (3)). Choose a real linear functional $J$ on $\mathbb C$ nonzero on each nonzero $2\pi i R_\sigma(z_0)$. Start orbits with $y=0$ and $J(v^2)\to+\infty$, and in each orbit maximize $J(\mathscr H)$. At the chosen pairs $|\mathscr H|\to\infty$.

With $s^D=1/\mathscr H$, a subsequence either converges in scaled coordinates to a finite phase of (7), or has $|U|\to\infty$ and $\eta\to\sigma\sqrt C$. Indeed the scaled correction is bounded by a constant times $\sum_{l=1}^e|s|^{D-l}|U|^{l/p}$; use the energy identity, dividing by $U^{n+1}$ in the unbounded case. For a finite limiting phase the cutoff correction alters the **change** of $E$ on the loop by $o(1)$: in scaled coordinates its scaled size and first derivatives are $O(|s|^{D-e})$ near the limiting phase, and the phase changes by $O(|s|^D)$. When $U\to0$ the cutoff vanishes there because $V\to\pm1$. For an unbounded phase $\mathscr H=F$ at both ends of the applicable variant in §3. If its sign is compatible, $f=1$ initially and we go to an incompatible sign; otherwise we use the second variant. In every case one chooses the winding to give a strictly positive limiting change of $J(\mathscr H)$, allowing the double winding in the critical-time case. This contradicts maximality and proves the resonance requirement.

In particular the explicit substitutions in (3)–(4) give:
$$
\begin{array}{c|c|c}
 \text{right side}&P&R_\sigma\\ \hline
 6y^2+a&2\sigma a'/u&-2a''\\
 2y^3+ay+b&\sigma a'/u&2\sigma b'-a''\\
 3y^5/4+ay^3+by^2+cy+d&
 \sigma(a'/(2u^2)+4b'/(3u))&2\sigma(c'-aa'/2)-a''
\end{array}
$$
Thus in degrees two and three (2) follows, and in degree five we are exactly under the hypotheses of [AP-QUINTIC](AP-QUINTIC.md), giving (2) as well. Conversely the equations in (2) have AP by the classical Painlevé property (or elliptic integration in the autonomous cases) and the square substitution of §1 in that companion. This proves assertion 1.

## 5. On the whole plane all solutions are now algebroid

For the remainder take polynomial coefficients on $\mathbb C$. We include the continuation detail; compare the general movable-singularity theorem of Filipuk–Halburd, stated in [Halburd–Kecker, Theorem 2.3](https://pure.port.ac.uk/ws/files/2953593/IL70_Article_Halburd_Kecker.pdf#page=8).

With all $R_\sigma=0$, extend $P$ by a polynomial in $u$ with powers $1,\ldots,e-1$ so that, for the new $F$, on the inverse chart
$$
 \left|dF/du\right|\le C_0\big(|u|^{e-1}+|u|^{D-e-1}|F|\big)
 \tag{9}
$$
on compact time sets for small $u$ and $\eta$ close to the indicated sign. To see this first set $F=0$ in the right side of the chart equation and cancel its Taylor terms of orders $0,\ldots,e-2$ by the ordinary partial $u$-derivative of the added polynomial. The added $z$-derivative times $z_u=O(u^{e-1})$ does not affect these terms, and changing $E=F-P$ by a function $O(u)$ in the square root in (3) affects the right side only by $O(u^{D-e})$. Finally $F$ in that square root costs $O(|u|^D|F|)$ times at most $O(|u|^{-e-1})$, as the reciprocal is uniformly regular near the chosen sign. This proves (9).

Using the same cutoffs as in §4 with this extended $P$, along any regular continuation over compact time sets the modified energy satisfies
$$
 |d\mathscr H|\ \le\ C_1(1+|\mathscr H|)\,|dz|.
$$
Where the cutoff is one this follows from (9) and (3). In the transition at large $|y|$, $|E|\gtrsim |u|^{-D}$, the correction is $O(|u|^{-e})$, and $|d\eta/dz|=O(|u|^{-e})$ by $v'=L y^n+\cdots$ and $u=y^{-1/p}$. Thus differentiating the cutoff costs at most $O(|u|^{-2e})$, as does differentiating the correction there. The uncorrected energy also has derivative $O(1+|y|^{n-1})$. Away from the charts for large $|y|$ the same lower bound on $|E|$ holds, and for bounded $y$ only bounded $v$ is in the cutoff support.

Hence on a curve of finite length the modified energy stays bounded by Gronwall. A continuation failing at the endpoint must have $|y|\to\infty$, since a bounded subsequence gives bounded $v$ and uniform local existence. It therefore lies eventually in a sign chart with bounded $F$. The regular analytic system (3)–(4) in $u$ now extends through zero, and $z-z_*$ has order $e$ there. Indeed analytic existence is uniform near the bounded data for small $u$, so the tail in $u$ lies in a disk of existence from a sufficiently late starting point. This proves that every finite-length obstruction is a convergent Puiseux pole.

For one germ there are at most countably many projected singularities reachable in this manner. For instance the regular analytic elements are covered by countably many disks obtained by continuation through finite chains of rational disks (centers with rational coordinates and rational radii). One may equivalently take all regular elements centered at points with rational coordinates, countable by the same chains, and their maximal Taylor disks. Every reachable Puiseux pole is on the boundary of one such disk: take a rational center sufficiently close inside its punctured local chart. The pole is isolated as a boundary singularity of that disk by the same chart, giving countability.

Off this countable set any two base points can be joined by polygonal paths avoiding the set, and continuation is possible in both directions. Thus the number of reachable regular germs is constant there. It is finite: if infinitely many were distinct at one such point, continue a countable selection along a common short segment missing the countable set. They remain distinct as germs, so their values are pairwise distinct at some point of the segment by avoiding a countable union of discrete coincidence sets. This contradicts AP. At any exceptional point approach along a segment whose interior avoids that set. The finitely many germs all have regular or convergent Puiseux expansions at its end; they account for all germs at nearby nonexceptional points by continuation inside this local punctured disk. Their symmetric polynomial coefficients therefore extend meromorphically across the point (monodromy permutes the germs and the growth is at most polynomial in inverse distance). This argument also gives the coefficients locally at nonexceptional points using their finitely many regular germs. The resulting meromorphic polynomial equation makes the original solution algebroid.

## 6. Degree exclusion without taking a branching bound to the limit

Suppose $n\notin\{2,3,5\}$. By [the single-solution theorem](PROOF.md) with $K=\overline{\mathbb C(z)}$, every solution from §5 satisfies a nonzero polynomial relation among $z,y,v$: algebraic first-order coefficients can be eliminated by a field norm, and solutions algebraic over $\mathbb C(z)$ are included. This gives a nonconstant rational first integral of (1). Indeed take the derivation
$$
 \mathcal D=\partial_z+v\partial_y+\left(Ly^n+\sum a_j y^j\right)\partial_v
$$
on $\mathbb C(z,y,v)$ with independent variables. For each integer $m$ form the Wronskian with respect to $\mathcal D$ of all distinct monomials of total degree at most $m$. At every initial triple some such polynomial Wronskian vanishes by the relation for the corresponding solution. A countable union of proper zero sets cannot cover $\mathbb C^3$, so some Wronskian vanishes identically. The Wronskian criterion over a differential field gives linear dependence over its constants; to recall the proof, divide all entries by a nonzero first function, which scales the determinant by the same power as the number of columns, and expand at the column of ones. Induct on the list of remaining derivatives and integrate the constant-coefficient relation once. The monomials are independent over $\mathbb C$, so the constant field is larger than $\mathbb C$.

**A rational first integral forces autonomy.** Write $M=n+1$. Introduce formal variables $t,U$ by
$$
 E=t^{-2M},\quad y=t^{-2}U,\quad
 v=t^{-M}V,\qquad
 V^2=1+C U^M+\sum b_j(z)t^{2(M-j-1)}U^{j+1}.
$$
Expand $V$ at the square root $V_0$ of $1+C U^M$. This embeds the rational field into $\mathbb C(z,U,V_0)((t))$, since $y,E,z$ are independent in the substitution. By (3), equivalently by the definition of $E$, the scaled derivation on the expansion is
$$
 t^{M-2}\mathcal D=
 V\partial_U+t^{M-2}\left[
 \partial_z+\frac{B}{2M}(t\partial_t+2U\partial_U)\right],
 \qquad B=\sum b_j'(z)t^{2(M-j-1)}U^{j+1}.
 \tag{10}
$$

A nonconstant first integral expands as $t^l\sum_{i\ge0} t^i I_i$ with $I_0\ne0$. Suppose some $b_j$ is nonconstant; choose the largest such $j$ and put $h=2(M-j-1)$. At each relative order $i<M-2+h$, (10) inductively gives
$$
 V_0\partial_U I_i=-\partial_z I_{i-M+2},
$$
with negative indices zero: all earlier $I_i$ are independent of $U,V_0$. Indeed the right side is constant on the curve, and a nonzero multiple of $dU/V_0$ has no rational primitive as a nonzero holomorphic form. This proves the induction and at $i=M-2$ gives $\partial_z I_0=0$. If $l=0$ subtract this constant and restart, so $l\ne0$.

At $i=M-2+h$ we obtain
$$
 V_0\partial_U I_i=-\partial_z I_h-\frac{l}{2M}b_j'(z) I_0 U^{j+1}.
$$
This is impossible. Over the algebraic closure of $\mathbb C(z)$ the indicated differential has no poles in the affine curve, so a primitive's odd part under $V_0\mapsto-V_0$ would have to be $V_0Q(U)$ for a polynomial $Q$. A nonzero such function has $V_0\partial_U(V_0Q)$ of degree $M-1+\deg Q$, while the right side has degree $j+1\le M-2$ and is nonzero. This proves autonomy.

**Autonomous contradiction.** For each small positive $t$ the compact smooth energy curve displayed above carries the time form $dU/V$ up to the fixed nonzero time multiplier $t^{M-2}$. Its period group is discrete: otherwise periods tending to zero, realized by based loops avoiding the infinities and zeros of $V$, would yield infinitely many returning values by closing in time with a short segment from a regular base point with $V\ne0$. The whole plane is available here and the closing values are distinct by local univalence and autonomy.

Choose two real-linearly independent periods at $t=0$, possible for a nonzero holomorphic differential on the compact curve, and transport their cycles continuously for small $t$. For every other continuously transported cycle the coordinates of its period in this real basis must be rational at each small $t>0$ by discreteness. They are continuous, hence constant, and thus rational at zero. But the automorphism $U\mapsto\xi U$ for a primitive $M$-th root $\xi$ multiplies the limiting form by $\xi$. The rational span of periods at zero consequently has dimension at least the degree of $\xi$ over $\mathbb Q$, which exceeds two for $M=n+1\ge5$, $M\ne6$. This is a contradiction. It proves assertion 2. $\square$
