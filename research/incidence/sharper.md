# A choice of weights giving more than $2.1936n$ points

**Prior work and withdrawal from the estimates.** [Hara's November supplement](https://github.com/renomu/No-Four-on-a-Circle-Problem-in-the-Grid/blob/2181ef8a1fd85602f7910ef985945ee0d103ab62/JCTA_Supplementary_Code/README.md#L20-L36) reports the limiting coefficient $5/2$. [Guo's November theorem statement](https://github.com/VictorZhenyuGuo/The-No-Four-On-A-Circle-Problem/blob/dd5eb7052b864c34cb562bb41c694db080358fc0/LiteralMainTheorems.lean#L70-L72) gives the stronger lower bound $5n/2-O(n/\log n)$ for the same problem. We have not independently verified these proofs. We retain our matching calculations as method notes only and do not claim a new bound.

This is a refinement of [the third matching](third.md). All the joint moment calculations there work unchanged for any deterministic bounded nonnegative weight $w$ provided $a$ is chosen small enough that $q\le1$. We change only $w$ and the estimates in Sections 1 and 2. In general, if the limiting grid mean of $w$ is $W$ and each inner degree sum in Section 2 is at most $(A_0+o(1))an$, the pruning argument with $\beta=aA_0$ gives
$$
(2+W/A_0-o(1))n
$$
points. As before, this means a bound with any fixed positive loss in the coefficient for sufficiently large $n$.

## Choosing the weights

Use $f(z)=1/4+(z-1/2)^2$ and set
$$
E=[0,1/4]\cup[3/4,1],\qquad A_0=\int_E\frac{dz}{f(z)}=4\arctan(1/3).
$$
Take $m$ such that $\int_0^m dz/f(z)=A_0/4$. Thus $m=(\sqrt{10}-3)/(\sqrt{10}-2)$, since $\int_0^m dz/f(z)=2\arctan(m/(1-m))$. Write $s(z)=1$ when $\min(z,1-z)\le m$ and $s(z)=-1$ otherwise, so $\int_E s/f=0$. Put $\kappa=2/9$ and
$$
w(z,t)={\bf1}_E(z){\bf1}_E(t)(1-\kappa s(z)s(t)).
$$
Evaluate $w$ at $(z,t)=x/n$ and take $a$ to be half the pointwise lower bound for $P$ in the basic proof. The two strips on each side of the square have equal mass under $dz/f(z)$. Shifting weight from pairs of strips with the same sign to those with opposite signs leaves the axis estimates unchanged and reduces the largest diagonal degrees.

The grid mean tends to
$$
W=\frac14-\kappa(4m-1/2)^2.
$$
Since $1/8<m<0.14$ and $1.287<A_0<1.2871$ (use the alternating series for arctangent through powers nine and eleven), we obtain
$$
W/A_0>0.2492/1.2871>0.1936.
$$

## Bounding the degree sums

As in Section 2 of the third matching, divide each inner degree sum by $an$ and allow uniform errors $o(1)$. The Riemann sum errors are uniform in all line positions and partner coordinates. On each segment there are boundedly many discontinuities and all smooth pieces have a common Lipschitz bound. On reversing a grid coordinate the normalized coordinate changes from $z$ to $1+1/n-z$, so reflection symmetry can be used up to an $o(1)$ error in these sums along diagonals or over the whole grid.

* **Axis lines.** At height $t$, the expression to bound for partner coordinates $R,H$ is
$$
\int_0^1 w(z,t)\frac{|z+R-1||z+H-1|}{f(z)^2}\,dz.
$$
By separate convexity, Cauchy–Schwarz and the symmetry $w(1-z,t)=w(z,t)$, its maximum is $\int_0^1 w(z,t)/f(z)\,dz={\bf1}_E(t)A_0$. The vertical case is identical.
* **Bisectors.** Enlarge the domain to all of $G$. For the axis directions the bound is $2\int_0^1\int_0^1 w(z,t)/f(z)\,dz\,dt=A_0$. In other directions $1-b_d\ge5/12-o(1)$, giving a bound $24W/5\le6/5<A_0$.
* **Lines of norm at least two.** Such a line contains at most $n/2+1$ points and $1-b_d\ge3/4-o(1)$. Thus the bound is at most $(1+\kappa)(4/3)^2/2<A_0$.

It remains to check diagonal lines. By symmetry we need only consider $(z,z+u)$ with $0\le u\le1$. Since $1-b_d$ is at least each of $f(z)+1/6$ and $f(z+u)+1/6$ up to $o(1)$, an upper bound is
$$
D(u)=\int_0^{1-u} F(z)F(z+u)(1-\kappa s(z)s(z+u))\,dz,\qquad
F(z)=\frac{{\bf1}_E(z)}{f(z)+1/6}.
$$
Write $J=\int_0^1 F^2$. We use $J<13/8$. Indeed with $c=5/12$ and $v=\sqrt{15}/13$,
$$
J=2\int_{1/4}^{1/2}\frac{dy}{(c+y^2)^2}
=\frac{12}{5}\left(\frac34-\frac{12}{23}\right)+
\frac{72}{65}\frac{\arctan v}{v}<\frac{13}{8},
$$
using $\arctan v/v\le1-v^2/3+v^4/5$.

For $u\ge1/4$, up to endpoints any overlap comes from the first interval shifted into the second. Hence Cauchy–Schwarz gives $D(u)\le(1+\kappa)J/2<A_0$. For $0\le u\le1/4$ only shifts within the same interval contribute. By $2ab\le a^2+b^2$ and reflection symmetry,
$$
\int_0^{1-u}F(z)F(z+u)\,dz
\le J-\int_0^u\big(F(z)^2+F(1/4-z)^2\big)\,dz
\le J-Lu,\qquad L=(3/2)^2+(192/107)^2.
$$
Here $F$ increases on $[0,1/4]$ and one argument is at least $1/8$. On each interval the set where both arguments belong to it but have different signs has length at most $u$, since the sign changes just once. Also $\max F=48/23$. Consequently
$$
D(u)\le (1-\kappa)(J-Lu)+4\kappa u(48/23)^2
\le (1-\kappa)J < A_0,
$$
as $4\kappa(48/23)^2<(1-\kappa)L$. This proves all degree estimates and hence the asserted improvement.
