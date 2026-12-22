# Six-point counterexamples to maximal Tverberg matchings and their quantitative planar form

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

For points \(a,b\) of Euclidean space, let \(B(a,b)\) be the closed ball with diameter \([a,b]\). A **max-sum matching** on an even set of points is a perfect matching maximizing the sum of its ordinary Euclidean edge lengths (not their squares). Call it Tverberg if the balls of its matched pairs have a common point, and open Tverberg if their interiors do.

**Theorem.**
1. In every dimension \(d\ge3\), there are six distinct rational points whose unique max-sum matching is not Tverberg, even with closed balls. Six is the minimum number of points possible. The failure persists in an open neighborhood of the ordered coordinates.
2. In the plane there are six distinct integer points of minimum separation \(1\) for which every max-sum matching has common diametral-disc inradius at most \(1/(2m)\), for any integer \(m\ge30\). Thus there is no positive lower bound on this inradius in terms of minimum separation alone, despite the previously proved open Tverberg property in the plane. The same obstruction embeds in every \(d\ge2\), whereas dimension \(1\) has sharp uniform relative inradius \(1/2\).

Part 1 negatively answers [Polyanskii, *No-dimensional Tverberg-type problems* (2025), Open Problem 14](https://arxiv.org/html/2506.13451#S4.SS2), which uses **closed** diametral balls in Hilbert space, and [Barabanshchikova–Polyanskii, *Intersecting diametral balls induced by a geometric graph II* (2024), Problem 9](https://arxiv.org/html/2303.10706v2#S6), which asks about **open** balls of distinct Euclidean points. It also answers the maximum-matching part of [Pirahmad–Polyanskii–Vasilevskii, §9.3 Problem 21](https://arxiv.org/html/2108.09795v3#S9.SS3) negatively already for the Euclidean unit ball. Part 2 refutes [Barabanshchikova–Polyanskii, Conjecture 10](https://arxiv.org/html/2303.10706v2#S6) in all dimensions \(d\ge2\), in particular in the plane, where they explicitly highlighted it as open. These conclusions do not concern the existence of a different matching with the Tverberg property, the squared-length objective, the already established planar qualitative theorems, or Fingerhut's larger ellipses. Targeted searches for higher-dimensional max-sum counterexamples, planar quantitative counterexamples, and the exact named question numbers did not locate these examples or conclusions in prior work.

## 1. A strict six-point witness in three dimensions

Use the three vectors, all in the horizontal plane,
\[
a_1=(120,0,0),\quad a_2=(-50,100,0),\quad a_3=(-70,-100,0),
\qquad z_1=-2,\ z_2=3,\ z_3=-1.
\]
Define \(b_i=z_i e_3+\varepsilon a_i\) with \(\varepsilon=10^{-8}\). We prove that the unique optimum pairs each \(a_i\) with \(b_i\).

First set \(\varepsilon=0\). The outer squared norms \(x_i=\lVert a_i\rVert^2\) are \(14400,12500,14900\), respectively. The inner squared norms \(y_i=z_i^2\) are \(4,9,1\). A matching using only outer–inner pairs has cost \(\sum_i\sqrt{x_i+y_{\pi(i)}}\) for a permutation \(\pi\). The strict negative mixed derivative of \((x,y)\mapsto\sqrt{x+y}\) implies that the unique maximum matches the increasing \(x_i\) with the decreasing \(y_i\), which is the prescribed matching. More explicitly, any wrong permutation has two rows with \(x_i<x_j\) and assigned \(y_{\pi(i)}<y_{\pi(j)}\), and swapping their inner partners increases the cost by
\[
\int_{x_i}^{x_j}\int_{y_{\pi(i)}}^{y_{\pi(j)}}
 \frac{1}{4(x+y)^{3/2}}\,dy\,dx
 > 500\cdot3/(8{,}000{,}000).
\]
The two gap bounds are the smallest distinct gaps in each list, and \(x+y\le14909<15000\) gives \(4(x+y)^{3/2}<8{,}000{,}000\). Thus every wrong all-cross matching is worse than the prescribed one by more than \(0.0001875\).

Any noncross matching has one outer–outer, one inner–inner and one outer–inner edge, because each side has three vertices. The outer pair distance is at most \(\sqrt{46100}<215\), the inner pair distance at most \(5\), and the remaining edge length less than \(123+3=126\). The total is less than \(346\). The prescribed all-cross total is at least the sum of the outer norms, which exceeds \(350\). This excludes all other matchings at \(\varepsilon=0\).

Passing to positive \(\varepsilon=10^{-8}\) changes the cost of any matching by at most \(\varepsilon\sum_i\lVert a_i\rVert<370\varepsilon\): each moved point is incident to one edge and distance is separately 1-Lipschitz in either endpoint. A cost difference therefore changes by less than \(740\varepsilon<0.0001875\). The unique optimum is still the prescribed one, and all six vertices are distinct.

The test for belonging to \(B(a,b)\) is
\[
(x-a)\mathbin{\cdot}(x-b)\le0.
\]
For the prescribed matching, \(\sum_i a_i=\sum_i b_i=0\) and \(a_i\cdot b_i=\varepsilon\lVert a_i\rVert^2>0\). Thus for every \(x\),
\[
\sum_{i=1}^3(x-a_i)\cdot(x-b_i)
 =3\lVert x\rVert^2+\varepsilon(41800)>0.
\]
No \(x\) can belong to all three balls. Padding with zero coordinates gives the same certificate in every higher dimension, and the strict optimum and infeasibility both persist locally: for nearby coordinates, this sum has global minimum \(\sum_i a_i\cdot b_i-\lVert\sum_i(a_i+b_i)\rVert^2/12\), continuous and strictly positive at the given example. In particular one can avoid incidental affine degeneracies allowed by the point count. At \(\varepsilon=0\) the common intersection of the unique optimum itself is exactly the origin, by the same sum, and the origin is not a city.

For minimality, a two-point matching has one ball. For a max-sum matching \(\{a_1b_1,a_2b_2\}\) on four points, write \(m_i=(a_i+b_i)/2\), \(r_i=\lVert a_i-b_i\rVert/2\). If its two balls do not intersect, then the alternate pairing of the two \(a_i\)'s and of the two \(b_i\)'s has total at least
\[
\lVert(a_1-a_2)+(b_1-b_2)\rVert
=2\lVert m_1-m_2\rVert>2(r_1+r_2),
\]
a contradiction. Thus six is the smallest closed-ball counterexample.

## 2. Arbitrarily thin planar intersections despite separation one

Take \(m\ge30\), \(L=m^3\), \(h=m^2\), and the six points
\[
a_1=(L,h),\quad a_2=(L,-h),\quad a_3=(-2L,0),
\qquad b_z=(0,z)\quad(z=-1,0,1).
\]
Their minimum separation is \(1\), attained between neighboring inner points; all outer–outer distances are at least \(2h\), and all outer–inner distances at least \(L\).

Every all-cross matching (three outer–inner edges) has total at least \(\sum_i\lVert a_i\rVert-2\), by triangle inequality and \(\sum_z\lVert b_z\rVert=2\). Any noncross matching using outer pair \(a_i a_j\) has total at most
\[
\sum_i\lVert a_i\rVert-\big(\lVert a_i\rVert+\lVert a_j\rVert-\lVert a_i-a_j\rVert\big)+3,
\]
using at most \(2\) for the one inner pair and adding at most \(1\) to the remaining outer norm. The expression in parentheses exceeds \(5\) for all three outer pairs. For \(a_1a_2\) it is \(2\sqrt{L^2+h^2}-2h\ge 2(L-h)>5\). For either pair with \(a_3\), with \(R=\sqrt{L^2+h^2}\), it is
\[
R+2L-\sqrt{9L^2+h^2}
 =\frac{4L(R-L)}{R+2L+\sqrt{9L^2+h^2}}
 \ge \frac{4h^2}{21L}
 =\frac{4m}{21}>5,
\]
because \(h\le L\) implies \(R+L\le3L\) and the displayed denominator at most \(7L\). Hence every max-sum matching is all-cross.

Now let \(z_1,z_2,s\) be the inner second coordinates paired respectively with \(a_1,a_2,a_3\) by any all-cross matching; \(z_1+z_2=-s\). If \(x=(x_1,x_2)\) lies in all three balls, then
\[
(a_i+b)\cdot x\ge a_i\cdot b+\lVert x\rVert^2
\]
for every matched pair \(a_ib\). Add the first two inequalities and discard \(2\lVert x\rVert^2\); the third alone gives the other bound. This yields
\[
-2h\le h(z_1-z_2)\le 2Lx_1-sx_2\le0.
\]
The intersection lies in a strip of width \(2h/\sqrt{4L^2+s^2}\le h/L=1/m\), so a ball contained in it has radius at most \(1/(2m)\). The same strip calculation works with \(x\) in a higher ambient dimension after padding all six vertices with zeros. For the matched sets in the plane the intersection does have nonempty interior by [Barabanshchikova–Polyanskii, Theorem 2](https://arxiv.org/html/2303.10706v2#S1); the absence of a separation-controlled radius does not contradict that theorem.

Finally in dimension one, let \(x_1<\cdots<x_{2n}\). Every max-sum matching joins the lower half to the upper half. Indeed, if some pair lies within the lower half, another pair lies within the upper half, and replacing these two by crossing pairs across the middle gap strictly increases the sum. All across-half matchings have the same sum. In each, the diametral intervals have intersection exactly \([x_n,x_{n+1}]\): their largest left endpoint is \(x_n\) and smallest right endpoint is \(x_{n+1}\). Its radius is at least half the minimum separation, and equality is possible, e.g. for equally spaced points.
