# SI-sequences in the quadratic socle range, with no reducedness assumption

Research companion to [Two generic cuts](TWO-CUTS.md), pending independent review. We use that note's hypotheses, notation and results; in particular (1)–(8) without a letter prefix refer to that note. No conclusion is drawn for all socle degrees.

**Theorem.** In characteristic zero, let $A=S/I$ be standard graded Artinian Gorenstein, presented in four variables, with socle degree $e$ and initial equation degree $m$. If $e\ge m^2$, the Hilbert function of $A$ is an SI-sequence.

Thus for every fixed initial degree the stronger Stanley–Iarrobino property holds for all sufficiently large socle degrees in codimension four. The point is a uniform criterion, not the previously considered case of small $a_4$; see [Migliore–Nagel–Zanello, §4](https://arxiv.org/pdf/math/0703901#page=13). The result also applies to $h$-vectors of standard graded Gorenstein rings of codimension four satisfying the same degree condition on the initial equation and $h$-polynomial: reduce by a general linear system of parameters. It is a regular sequence by Cohen–Macaulayness, the new Hilbert series is the $h$-polynomial, and a nonzero least-degree equation remains nonzero on a general four-variable section while no smaller degree is introduced.

## 1. A second estimate for the high-degree hyperplane section

At a first-half step $i$ let $D=e-i$, $k=D+1$, $q=b_k$, and let $v$ be the dimension of the image of $I_i$ modulo a general linear form $L$. In addition to (6) we need
$$
 kq\le 3iv .
 \tag{A}
$$

Here are details of the Plücker argument. We may assume $q>0$. By (1) the family $\ker(L:A_{i-1}\to A_i)$ has dimension $q$ and identifies by a **fixed** perfect pairing with
$$
 \mathcal W_L=(S/(I,L))_k^*\ \subset\ S_k^*.
$$
View $S_k^*$ as polynomials of degree $k$ in a vector $Y\in S_1$ by evaluation on $Y^k$. Then $\mathcal W_L$ is killed by $L\cdot\partial_Y$. Let $t_0$ be the degree of the primitive Plücker vector of this rational family: clear denominators and divide the homogeneous coordinates by their common factor. Fixed linear embeddings do not change it.

**Upper bound.** Lift the kernel in $A_{i-1}$ to
$$
 B_L=\{w\in S_{i-1}:Lw\in I_i\},\qquad b=\dim B_L.
$$
Its Plücker degree is still $t_0$, since the fixed space $I_{i-1}$ is added to a lift in a fixed complement. Multiplication by $L$ on $S_{i-1}$ sends this vector by its $b$-th exterior power to a primitive vector of degree $t_0+b$ for $LB_L$. Indeed modulo any irreducible polynomial of the coordinates of $L$ the original vector is still nonzero, and over the fraction field of that residue ring the linear form $L$ is still nonzero, hence multiplication in the polynomial ring is injective. There is no new common factor.

Now $LB_L$ is the kernel of restriction from the fixed space $I_i$ to the general plane. On a coordinate chart, substitute for one variable using the linear equation of the plane and clear denominators by the $i$-th power of its coefficient. The resulting matrix has homogeneous entries of degree $i$ and rank $v$. Maximal minors of $v$ independent rows give complementary Plücker coordinates of degree $iv$, so $t_0+b\le iv$.

**Lower bound.** Fix general $L$, and write $W=\mathcal W_L$ as a space of forms on the three-dimensional quotient by $L$. At a general $Y$ let $V_j=\partial_Y^{k-j}W$ in degrees $0\le j\le k$, where $\partial_Y$ now means directional differentiation in the direction $Y$ on this fixed three-variable space of forms. Equivalently $V_j$ is, up to scalar, the space of functionals $s\mapsto \phi(Y^{k-j}s)$ on $S_j$ for $\phi\in W$. Then
$$
 \dim V_j\ \ge\ q\,\binom{j+2}2\big/\binom{k+2}2 .
 \tag{B}
$$
To see this set $E_j=V_j\cap\ker\partial_Y$ and $d_j=\dim E_j$. Since $\partial_Y:V_j\to V_{j-1}$ is surjective, $\dim V_j=\sum_{l\le j}d_l$ (take $V_{-1}=0$). The $E_j$ are binary forms on the further quotient by $Y$, closed under differentiation into the preceding space. Indeed if $\partial_Y^{k-j+1}w=0$, $w\in W$, extend $w$ to a varying solution for changing $Y$ by constant-rank elimination. Differentiate the equation in a direction $Z$ to get
$$
 (k-j+1)\partial_Z\partial_Y^{k-j}w=-\partial_Y^{k-j+1}\dot w .
$$
For $j\ge1$ the left side lies in $\ker\partial_Y$ and the right side belongs to $V_{j-1}$. Thus $d_j$ is the Hilbert function of a truncated binary quotient, by annihilator duality. The normalized values $d_j/(j+1)$ are nonincreasing, by the standard-monomial argument of §3 of [Two generic cuts](TWO-CUTS.md) in two variables. Comparing prefix and full weighted averages proves (B).

Finally
$$
 t_0\ \ge\ \sum_{j=0}^{k-1}\dim V_j .
 \tag{C}
$$
For a general pair $(L,Y)$ choose a basis of functionals on $W$ among the evaluations $\phi\mapsto \phi(Y^{k-j}s)$, $s\in S_j$, successively extending from $j=0$ to $k$. These evaluation spaces are nested and have dimensions $\dim V_j$. Apply the chosen evaluations as slots to the primitive Plücker polynomial, allowing $L,Y$ to vary but fixing the chosen $s$. The result is nonzero of $L$-degree $t_0$ and $Y$-degree $\sum_{j=0}^{k-1}\dim V_j$, by counting each slot with weight $k-j$. It is killed by $L\cdot\partial_Y$, now differentiating the polynomial in the two vector variables: insertion of a factor $L$ in any slot vanishes on $\mathcal W_L$.

For a nonzero bihomogeneous polynomial of degrees $(a,b')$ killed by $E=L\cdot\partial_Y$ one has $a\ge b'$. Indeed for $G=Y\cdot\partial_L$ the commutator $[E,G]$ acts by $a-b'$, so applying $EG^p$ to this polynomial gives $p(a-b'-p+1)$ times $G^{p-1}$ applied to it. Use the first $p\ge1$ for which $G^p$ kills it. This proves (C). Summing (B) now gives $t_0\ge kq/3$, proving (A).

## 2. The high-degree binary section vanishes in the no-common-factor case

Assume $e\ge m^2$. Unimodality follows from part 2 of the theorem in [Two generic cuts](TWO-CUTS.md). We argue for SI by induction on $m$. At an index $1\le i$ with $i+1\le\lfloor e/2\rfloor$, the cases $i<m$ and $I_i$ with a common factor follow just as in §4 there, now using $e-r\ge(m-r)^2$ for a divisor of degree $r$.

Suppose $I_i$ has no common factor. Then
$$
 f_{D+1}=0 .
 \tag{D}
$$
In fact if this number were positive we could apply the two-cut estimate **at $D+1$**; $I_{D+1}$ also has no common factor. Write $P$ for the resulting divisor, $r=\deg P$, $j=r-f_{D+1}$ and $s=D-i$. On the generic line a member of $I_i$ is a unit modulo $P$ in the affine algebra, by basepoint-freeness there. Multiply by all binary forms of degree $s+1$: their affine images modulo the monic degree-$r$ equation have dimension $\min(r,s+2)$. Thus $j\ge\min(r,s+2)$, and $j<r$ forces $r\ge s+3$.

The residual term from $S/(I:P)$ in $a_{D+1}-a_D$ is therefore nonnegative. It is absent when $P\in I$; otherwise its step is $D+1-r\ge1$, and
$$
 2(D+1-r)\le e-r .
$$
The polar has initial degree at most $m-r$ and socle degree $e-r\ge(m-r)^2$, so is unimodal. Consequently, by (4) at $D+1$,
$$
 0\ \ge\ a_{D+1}-a_D
 \ \ge\ T_r(D+1)-\binom{r+1}3\ >\ 0.
$$
The final strict inequality follows from $D+1\ge m^2/2$ and $r\le m$, since $(r^2+3r-10)/6<r^2/2$. This proves (D).

## 3. Excluding an excessive increase

Suppose $d=g_{i+1}-g_i>0$. By (D), $\beta\le0$ in (2). Choose $P,r,j$ now at **$i$**. Then
$$
 1\le d\le f_{i+1}\le r-j-1 .
$$
The bounds (8) apply, using unimodality of the polar with initial degree at most $m-r$. Write $z=i-r\ge0$. Failure of the Macaulay test requires $g_i<T_d(i)$, hence
$$
 \begin{aligned}
 (j+1)z+\frac{(j+1)(j+4)}2
 &\le T_r(i)-T_d(i)<\binom{j+2}3,\\
 j&\ge5,\qquad z<\frac{j^2-j-12}{6},\\
 q=b_i-g_i&> (j+1)(z+2),\\
 v=\binom{i+2}2-b_i&\le\binom{z+2}2+\binom{j+1}2 .
 \end{aligned}
 \tag{E}
$$
Here the bound on $q$ uses $b_i\ge T_r(i)-\binom{j+1}2$. We have $j+2\le r\le m$.

If $z\ge m$, then $j\ge8$ by (E). Use (6) at $D+1$ with $a_{D+1}=a_{i-1}\le m\binom{i+1}2$ and $i\le m+z\le2z$. Then
$$
 \begin{aligned}
 e+4
 &<i+\frac{3mi(i+1)}{2(j+1)(z+2)}
 \ \le\ m+z+\frac{3m(m+z+1)}{j+1}\\
 &<\frac{j(j-1)}6+\frac{mj}2-2+\frac{3m^2}{j+1}
 \ \le\ m^2.
 \end{aligned}
$$
In the second line substitute $z<j(j-1)/6-2$ and use $j(j-1)=(j+1)(j-2)+2$. This is impossible.

If $0\le z<m$, apply (A) and (E) to get
$$
 e+1<i+\frac{3i}{2}\left(\frac{z+1}{j+1}+\frac{j}{z+2}\right).
$$
At $z=0$ the right side is at most $m[1+1/4+3(m-2)/4]\le m^2$. At $z=1$ it is at most $(m+1)[1+1/2+(m-2)/2]=(m+1)^2/2<m^2$. Finally when $2\le z<m$ we have
$$
 \frac{z+1}{j+1}<\frac j6,\qquad
 i\le2m,\qquad \frac{i}{z+2}\le\frac{m+2}{4}.
$$
Therefore $e+1<2m+m(m-2)/2+3(m+2)(m-2)/8\le m^2$ for $m\ge7$, again impossible. This proves SI under the claimed hypothesis.
