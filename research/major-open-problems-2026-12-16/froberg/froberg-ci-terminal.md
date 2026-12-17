# Fröberg above the penultimate complete-intersection degree

This concerns a terminal range of mixed degrees, in any number of variables and with arbitrarily many forms. The field differentiation and stability argument is adapted from [Vojdanovski, *Fröberg's conjecture in four variables*, v3, §4, especially Lemma 4.4 and the proof of Proposition 4.1](https://hexagonmath.org/pdf/2612.00504v3#page=8). We do not assume that paper's four-variable theorem. At the precise boundary we instead use primitivity of a finite field extension, verified directly by a two-point incidence.

Let $S=k[x_1,\ldots,x_n]$, $n\ge2$, over a field of characteristic zero. Start with $n-1$ generic positive-degree forms $G_1,\ldots,G_{n-1}$ of degrees $d_1,\ldots,d_{n-1}$ and write $C=S/(G_1,\ldots,G_{n-1})$. Put
\[
 N=\prod_a d_a,\qquad \sigma=\sum_a(d_a-1),\qquad \tau=\sigma-1,
 \qquad c_j=[z^j]\frac{\prod_a(1-z^{d_a})}{(1-z)^n},
\]
with $c_j=0$ for $j<0$. We impose no comparison between the $d_a$ and a list of positive extra degrees $e_1\le\cdots\le e_q$, $q\ge1$. Let $F_i$ be additional freely generic forms of those degrees.

**Theorem 1.** In every degree $t\ge\max(0,\tau)$ the map
\[
             M_t:\bigoplus_{i=1}^q C_{t-e_i}\longrightarrow C_t,
                        \qquad y\longmapsto\sum_i F_i y_i                \tag{1}
\]
has maximal rank. Moreover, if
\[
                       \sum_i c_{\tau-e_i}\le N-1,                       \tag{2}
\]
then (1) has maximal rank in **all** degrees and Fröberg's conjectured series holds:
\[
 \operatorname{Hilb}_{C/(F_i)}(z)=
      \left[\frac{\prod_a(1-z^{d_a})\prod_i(1-z^{e_i})}{(1-z)^n}
      \right]_+ .
\]
Here the truncation drops the first nonpositive coefficient and everything thereafter. Condition (2) does not require all $e_i\ge\sigma$. For instance in five variables four generic forms of the same degree $d$ and three further generic forms of any degrees $\ge\lceil7d/3\rceil$ suffice. Indeed $\tau=4d-5$ and each deficit $c_{\tau-e_i}$ is at most $\binom{4d-1-e_i}{4}$ when the source is nonnegative, at most $(5d/3)^4/24$. Their sum is strictly below $d^4$.

**Theorem 2 (appending a high degree).** Suppose a list consisting of these $n-1$ forms and any $q\ge1$ extra forms already satisfies Fröberg's series for generic coefficients. Appending a further generic form in degree $b\ge\sigma$ preserves that conclusion, without (2). In fact the new multiplication on the old quotient has maximal rank in every degree without assuming any formula for the old quotient. One can repeat the operation.

All ranks are generic over the original coefficient space. The statements can be tested over the rational function field of its independent coefficients, since nonzero minors give nonempty open conditions; the infinitely many degrees require only finitely many tests, by saturation and eventual surjectivity as made explicit below.

## 1. The finite field extension and its filtration

First work over the rational function field $K_0$ of the coefficients of the $G_a$. Their common zero scheme in $\mathbb P^{n-1}$ is a reduced complete intersection of degree $N$, avoiding $x_n=0$: these are generic open conditions, witnessed for example by the equations $x_a^{d_a}-x_n^{d_a}$. The dehomogenized algebra $D_0$ is a **field**. Indeed the incidence of a coefficient tuple and a common point is a vector bundle over $\mathbb P^{n-1}$, since evaluation of each form imposes one independent condition per coefficient block. It is integral and dominates coefficient space by the generic nonempty complete intersection just described. Its generic fibre is therefore integral and finite, as asserted.

We also need that no field lies strictly between $K_0$ and $D_0$. For $N>1$ take the incidence of a coefficient tuple and an ordered pair of **distinct** common points. It is a vector bundle over the complement of the diagonal in $\mathbb P^{n-1}\times\mathbb P^{n-1}$: positive degree gives two independent evaluations at distinct points, by powers of separating linear forms. Again the incidence is integral and dominates, since the geometric generic fibre has $N(N-1)>0$ points. Consequently the Galois action on ordered distinct geometric points is transitive (the generic incidence is a finite separable field extension). Equivalently it is doubly transitive on the embeddings of $D_0$. An intermediate field would partition these embeddings by equal restrictions, a Galois-invariant equivalence which must be either equality or universal. By separability these are just the two trivial intermediate fields. In particular **each nonscalar element generates $D_0$**. For $N=1$ the conclusion is automatic.

The same proof works after adjoining the coefficients of the extra forms as independent indeterminates: the incidences take a product with affine space, so both generic fibres remain integral. Denote the enlarged coefficient field by $K$ and $D_0\otimes_{K_0}K$ by $D$. The argument uses this generic field, **not** the split algebra over an algebraic closure. The split points are used solely to test separability, degrees and the permutation action.

The projective complete intersection is saturated and $x_n$ is regular on its graded ring: a complete intersection is Cohen–Macaulay of ring dimension one, with no embedded origin, and the chosen hyperplane misses all its points. Thus degree-$j$ dehomogenization identifies $C_j$ with a subspace of $D$, dividing by $x_n^j$ on the scheme. We use this identification from now on. The subspaces are nested, $C_j C_l\subset C_{j+l}$, and $C_1$ contains $1$ and generates $D$ as an algebra. The Hilbert series gives $\dim C_j=c_j$, whose first differences are the coefficients of $\prod_a(1+\cdots+z^{d_a-1})$. These coefficients are symmetric about $\sigma/2$, positive from $0$ through $\sigma$, and sum to $N$. In particular
\[
       C_j=D\quad(j\ge\sigma),\qquad c_j+c_{\tau-j}=N.
\]
Choose a nonzero functional $\eta:D\to K$ vanishing on $C_\tau$, a hyperplane (zero if $N=1$). The pairing $(x,y)\mapsto\eta(xy)$ is perfect since $D$ is a field. The product inclusion and dimensions give
\[
                             C_j^\perp=C_{\tau-j}.                    \tag{3}
\]

## 2. One multiplication map at and above the boundary

Write $u_i\in C_{e_i}$ for the images of $F_i$. Suppose $W=\ker M_t\ne0$ and $M_t$ is not onto. Choose $\beta\in D$ orthogonal to the image under the pairing above, but not to $C_t$. For any $y\in W$, differentiate $\sum_i u_i y_i=0$ with respect to an independent coefficient of $F_j$. The subspaces $C_l$ are defined before adjoining these coefficients, so $y_i'$ stays in $C_{t-e_i}$. The derivative term $M_t y'$ is killed by $\eta(\beta\,\cdot)$, and the possible derivatives of $u_j$ span $C_{e_j}$. Hence
\[
                    \beta y_j\in C_{e_j}^\perp=C_{\tau-e_j}.
                                                                  \tag{4}
\]
Here differentiation is in a rational function field over $K_0$, with $D_0$ held fixed. Commutativity gives $\sum_i u_i \beta y_i=0$ as well.

If $t>\tau$, equation (4) and $1\in C_1$ give $\beta W\subset W$, so $\beta W=W$ by invertibility of $\beta$. In fact $C_1\beta W\subset W$ since $t\ge\tau+1$. Thus $W$ is stable under $C_1$ and hence under $D$. But (4) implies each coordinate of $\beta W=W$ lies in a proper subspace $C_{\tau-e_i}$ of $D$, a contradiction to the nonzero $D$-subspace $W\subset D^q$.

If $t=\tau\ge0$, the extra multiplication by $C_1$ is not justified. However $C_\tau^\perp=C_0=K$ under our identification, so $\beta$ is nonscalar. As before $\beta W\subset W$. By the two-point argument, $K[\beta]=D$, and the same contradiction follows. This proves the first assertion of Theorem 1.

## 3. All degrees under the numerical condition

Under (2) the map $M_\tau$ is injective by the result just proved, since $\dim C_\tau=N-1$ (for $\tau=-1$ it is the zero map on the zero space). The maps in all lower degrees are injective by the nesting of the dehomogenized spaces. Thus the Hilbert function in every degree $t\ge0$ equals
\[
              \max\{0,c_t-\sum_i c_{t-e_i}\}.                        \tag{5}
\]
This vanishes no later than $e_1+\sigma$, since $u_1 C_\sigma=D$ by the field property. This also shows why the generic assertions need only finitely many test degrees: surjectivity in a degree propagates by multiplication by the variables.

For $q=1$ formula (5) already gives the claimed truncation since a zero in the Hilbert function propagates. Otherwise write $p=e_1+e_2$. Then $p\ge\sigma$: if $p\le\tau$, the first two summands of (2) already total at least $c_{e_2}+c_{\tau-e_2}=N$. Below $p$ there is no pair term in the signed series, whose coefficient is precisely $c_t-\sum_i c_{t-e_i}$. If the first nonpositive coefficient occurs below $p$, the result follows.

Otherwise all the maps in degrees below $p$ are injective. At $p$ the nonzero Koszul relation between the first two extra forms shows noninjectivity, so $M_p$ is surjective by maximal rank. In fact all the pair relations with $e_i+e_j=p$ are linearly independent: in the coordinate of a fixed index $i$, the participating $u_j$ of common degree $p-e_i<p$ are independent by injectivity in that degree, testing their constant coefficients. Hence
\[
        c_p-\sum_i c_{p-e_i}+\#\{i<j:e_i+e_j=p\}\ \le\ 0.
\]
There is no triple term at $p$. This proves that the first nonpositive coefficient occurs at $p$ in this case, including the borderline $p=\sigma$. Formula (5) and propagation of vanishing prove the assertion.

## 4. Appending a form of degree at least $\sigma$

Write $A=C/(F_1,\ldots,F_q)$ without assuming (2). It vanishes in degrees $\ge e_1+\sigma$ by the same field argument. Let $F$ be an independent generic form of degree $b\ge\sigma$, with dehomogenization $u\in D$. Its coefficient variations span all of $D$.

Consider multiplication $A_{t-b}\to A_t$ by $F$. We only need to consider $b\le t<e_1+\sigma$, so $t-b<e_1$ and $A_{t-b}=C_{t-b}\subset D$. Also $C_t=D$ and $A_t=D/V$ for a subspace $V$ defined before adjoining the coefficients of $F$. If there is a nonzero kernel vector $y$, differentiate $uy\in V$ in each coefficient direction. Modulo $V$ the original map's image contains all the resulting $(\partial u)y$, which span $D$ modulo $V$ since $y\ne0$ in the field. Thus the map is onto, proving maximal rank. At $t\ge e_1+\sigma$ the target is zero; at $t<b$ the source is zero.

It follows that adjoining $F$ replaces $\dim A_t$ by $\max(0,\dim A_t-\dim A_{t-b})$. If $A$ had the conjectured series, through the old first nonpositive index $T$ the new signed coefficient is the old one minus its degree-$(t-b)$ predecessor. Below $T$ both old coefficients agree with actual dimensions (zero for negative indices); at $T$ the new coefficient is nonpositive. Hence the first new nonpositive index is at most $T$, and maximal rank plus propagation of vanishing gives exactly the predicted truncation. This proves Theorem 2.


## Prior work and scope

[Trung, *The initial ideal of generic sequences and Fröberg’s conjecture*, Theorem 4.6](https://arxiv.org/abs/1803.04997) gives a sufficient mixed-degree condition with at most two generators beyond the number of variables. The statements above concern a different numerical range, with no bound on the number of generators. The full-series criterion deliberately excludes most small comparable extra degrees; the unrestricted conjecture remains open.
