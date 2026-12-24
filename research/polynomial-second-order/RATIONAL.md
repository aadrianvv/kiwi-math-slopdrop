# One algebroid solution: arbitrary rational acceleration

Research draft. This extends the [polynomial theorem](PROOF.md) to **any** rational function of the dependent variable, with no dependence on its derivative. It is not an all-solutions assertion like [the separate quintic theorem](AP-QUINTIC.md).

## 1. Result

Use $D=d/dz$, the algebroid field $\mathcal L$ and either coefficient field $K$ of [the polynomial theorem](PROOF.md), §1. Let $R\in K(X)$, and let
$$
 D^2y=R(y),\qquad y\in\mathcal L,\qquad
 \operatorname{trdeg}_K K(y,Dy)=2 .
 \tag{1}
$$
Thus there is a **single** globally finitely branched solution of genuine second order. In particular one can take $K=\overline{\mathbb C(z)}$ and require merely that this solution satisfy no algebraic first-order equation over $\mathbb C(z)$.

**Theorem.** If $R$ has no finite pole, the polynomial theorem applies in degrees at least two; degree at most one is linear. Otherwise there is exactly one finite pole $\alpha\in K$. With $W=y-\alpha$ the equation has the form
$$
 D^2 W=\kappa W^{-3}+P(W),\qquad
 \kappa\in\mathbb C^\times,\qquad P\in K[X]\ \text{odd}.
 \tag{2}
$$
There are only the following possibilities:

* $P(W)=aW$ (including $a=0$): the Ermakov–Pinney form.
* For $n=\deg P\ge2$, take $W=AY$, $\partial=A^2D$, where $A\in K^\times$ makes $A^{n+3}$ times the leading coefficient $2$ for $n=3$, $3/4$ for $n=5$. Only these two degrees occur. For some $Z\in K$ with $\partial Z=1$, constants $\ell,\gamma\in\mathbb C$ with $\ell\ne0$, and a choice of additive constant of $Z$, the respective forms are
$$
 \partial^2 Y=2Y^3+\ell Z Y+\kappa Y^{-3},
 \tag{3}
$$
$$
 \partial^2 Y=\tfrac34Y^5+\ell ZY^3+
        ((\ell Z)^2/4+\gamma)Y+\kappa Y^{-3}.
 \tag{4}
$$
Squaring gives the Painlevé XXXIV and IV types: for $u=Y^2$ the right side of $\partial^2u$ is $(\partial u)^2/(2u)+2\kappa/u$ plus respectively $4u^2+2\ell Zu$ or $\tfrac32u^3+2\ell Zu^2+2((\ell Z)^2/4+\gamma)u$.

These are **necessary forms**, not a claim that arbitrary small-field substitutions produce global solutions. If the transcendence degree instead equals one and $y\notin K$, one has the [first-order alternative](../malmquist-finite-branching/EXCEPTIONAL.md), not this classification.

**Credit and scope.** For earlier meromorphic Malmquist-type theorems see e.g. [Ishizaki (1992)](https://www.jstage.jst.go.jp/article/tmj1949/44/3/44_3_305/_pdf). [Steinmetz (2021), Theorems 3, 5, 6](https://link.springer.com/article/10.1007/s40315-020-00356-3) treats algebroid solutions of cubic Hamiltonian systems; there is genuine overlap in the low-degree equations and the Painlevé II/XXXIV and IV transformations. See also [Halburd–Kecker (2014), Theorem 1.2](https://pure.port.ac.uk/ws/files/2953593/IL70_Article_Halburd_Kecker.pdf#page=3) for globally two-sheeted solutions in the polynomial quintic, and [Halburd (2025), Theorems 4.1–4.4](https://arxiv.org/pdf/2502.15103#page=17) for necessary conditions under a finite-branching property of **all solutions**. The issue here is to force exact reflection about each possible finite pole, and then the full coefficient restrictions, from one solution without a bound on its sheet number or any assumed Hamiltonian normal form.

## 2. Every finite pole is tested

We use the height conventions and (3)–(6) of [the polynomial proof](PROOF.md), §2. In particular a quantity is *small* when it satisfies the bound defining $K$, and *negligible* if for every $\epsilon>0$ it is bounded by $\epsilon T+$ a small quantity, off a set of radii of finite length, where $T=T(r,y)$. A base set of singular points is *frequent* if its integrated count is not negligible. The logarithmic-derivative estimates are from [the exceptional-radii appendix](../malmquist-finite-branching/EXCEPTIONAL.md), (A)–(B). We may change $y$ by an invertible affine change over $K$ and replace $D$ by $\partial=A^2D$ as in §1: the characteristic changes by at most a small quantity and the estimates for derivatives still hold. The transformation rule for $y=AY+B$ is
$$
 \partial^2Y=A^3\big(R(AY+B)-D^2 A\cdot Y-D^2B\big).
 \tag{5}
$$

Fix a finite pole $\alpha$ of order $m$. First center at it, and if desired rescale by (5); call the resulting variable $Y$. Then
$$
 \partial^2Y=Y^{-m}N(Y)/Q(Y),\qquad
 N,Q\in K[X],\qquad N(0)Q(0)\ne0 .
$$
The proximity of $1/Y$ is negligible. Indeed $m(r,\partial^2Y/Y)$ is negligible by two applications of the logarithmic-derivative estimate. Where $|Y|\le1$, the identity
$$
 N(0)=Y^{m+1} Q(Y)\partial^2Y/Y-(N(Y)-N(0))
$$
bounds $1/|Y|$ by the product of $1/|N(0)|$, a sum of absolute coefficient values and $1+|\partial^2Y/Y|$.

Fix a finite normal cover containing these data. Off a small set of base points the coefficients used are regular and unbranched, the indicated nonzero leading data and $A$ are nonvanishing, and $\partial$ is ordinary differentiation in a local analytic time $x$ with $dx/dz=A^{-2}$. At excluded points the zeros of $Y$ still have small integrated count **with multiplicities**. In fact, at a point over the base with ramification index $b$, let $M$ be the sum of absolute local orders of the finitely many nonzero coefficients and $A$. If the order of a zero $h$ exceeds $4M+4b$, both $N(Y)$ and $Q(Y)$ have the orders of their constant terms. But $\partial^2Y$ has order at least $h-2b-4M$, contradicting the equation. Thus the claimed count follows by the height bounds. As $T(r,1/Y)$ is not negligible, good zeros occur frequently once we check their local orders.

With $x=0$ at a good zero, a leading power $x^\delta$ has to satisfy $\delta=2/(m+1)$ by the equation, unless $\delta=1$. The latter is impossible since the second derivative then has order strictly greater than $-1$ and the right side has order $-m$. Thus $m=1$ is impossible, and the good zeros of the stated fixed order occur frequently.

## 3. Finite-pole monodromy as an algebraic correspondence

Write the Laurent expansion of the right side as $\sum_{j=-m}^\infty c_jY^j$ with $c_{-m}=k\ne0$. It is enough to use finite jets of this expansion at each step. For $m\ne3$ choose the scale $A$ in (5) to make $k$ a nonzero complex constant, possible since it multiplies the original leading coefficient by $A^{3-m}$. For $m=3$ use $A=1$; $k$ may initially be variable.

Set
$$
 g=\gcd(2,m+1),\quad p=2/g,\quad e=(m+1)/g,\quad
 d=2(e-p)=p(m-1),\qquad \tau^e=x .
$$
In the formal expansion $U=\tau^p\sum_{l\ge0}u_l\tau^l$ the leading coefficient $\lambda=u_0$ satisfies
$$
 k\lambda^{-m}=p(p-e)\lambda/e^2 .
$$
For each choice of $\lambda\in K$ the recursion has divisor
$$
 (l+p)(l+p-e)+mp(p-e)=(l+e)(l-d).
$$
As before the first further fractional index would be impossible. At $l=d$ one has a compatibility condition in $K$ and a free parameter $u_d=H$. Retain a frequent type $\lambda$ and a fixed conjugate $Y_*$ of $Y$ given by one turn about the zero on a fixed finite normal cover, as in [the polynomial proof](PROOF.md), §3. The cover includes all choices of $\lambda$; at each selected point choose one of them giving the actual leading value. Compatibility holds identically for that type. For the coefficients one has
$$
 u_l\in K[H],\qquad \deg_H u_l\le\lfloor l/d\rfloor .
$$
Indeed in each product the indices add to at most $l$, with a loss of $p(j+m)+e i$ for the $i$-th Taylor coefficient of $c_j$; negative powers use binomial expansion after removal of the leading monomial. Let $V_{\rm form}=dU/dx$, $\zeta=\exp(2\pi i/e)$ and $\mathcal E_x=\exp(x\partial)$ acting on coefficients.

The contact argument of §3 there now gives a nonzero polynomial relation for
$$
 U,\quad V_{\rm form},\quad U_*:=U(\zeta\tau,H)
 \quad\text{over }\mathcal E_x K.
 \tag{6}
$$
To make explicit the adaptation, for monomials of individual degree at most $M$ the lowest exponent is $\ge-(e-p)M$; the $\tau^l$ coefficient has $H$-degree at most $(l+(e-p)M)/d$. Inverse Taylor translation fixes these bounds. Thus the same vanishing to order $\lfloor M^{4/3}\rfloor$ takes $O((M+M^{4/3})^2)$ conditions in the triple argument and $O(M+M^{4/3})$ in each two-variable argument at a fixed center value of $H$. The characteristics still cost at most $C M T+$ a small error; the local zero counts over the fixed cover are unchanged up to the fixed index $e$. Hence algebraic independence of the actual triple is impossible. If an actual relation did not vanish formally, its first nonzero coefficient would confine $H$ to a finite list over $K$ on the selected zeros, contradicted by the two-variable argument for $Y,\partial Y$ exactly as there. This proves (6).

Translate the center back by $\mathcal E_{-x}$ and put $\tau=st,\ H=s^{-d}h$ as in the polynomial proof. Scale the first and third variables in (6) by $s^{-p}$ and the second by $s^{e-p}$, denoting the resulting series by $\widehat U,\widehat U_*,\widehat V$. Their leading terms solve the autonomous system in time $t^e$ with acceleration $k U^{-m}$, treating $k$ as fixed at the observation point. The loss of index above proves this even for variable $k$, since every positive Taylor order costs a positive power of $s$. In particular
$$
 V_0^2=E-\frac{2k}{m-1}U_0^{1-m},
 \qquad E=\frac{2p(d+e)}{e^2}\lambda h .
 \tag{7}
$$
Here $h$ is indeterminate and the constant term of the energy gives the displayed coefficient. The leading pair $U_0,V_0$ is independent over $K$ since $U_0$ is nonconstant in $t$ and $h$ is recovered from the pair. Taking the lowest power of $s$ in the translated polynomial relation shows that $U_0(\zeta t,h)$ is algebraic over $K(U_0,V_0)$. For $m\ne3$ we may work on a generic nonzero complex energy by the specialization argument of [the polynomial proof](PROOF.md), §4: all leading series are over $\mathbb C[h]$ and distinct nonzero energy curves have coprime defining equations.

## 4. Excluding all pole orders except three

Put $X=1/U_0$, $r=m-1$, and $C=-2k/r$. On the smooth projective model of $v^2=E+C X^r$, the time form is
$$
 \omega=-X^{-2}\,dX/v.
$$
By (6)–(7) the two determinations give nonconstant maps $f_1,f_2$ from a common smooth projective curve pulling $\omega$ back to the **same** differential, as in the polynomial proof. The leading ratio of the $X$ coordinates is a primitive $e$-th root.

If $m\ge4$, $\omega$ is of the second kind, with double poles only at the two points over $X=0$ and no residues. Its complex cohomology class is nonzero. Indeed a zero class would give a meromorphic primitive, with poles at most simple at those points. Its part odd under $v\mapsto-v$ would still be a primitive and have the form $v B(X)$ with rational $B$. The latter can have at worst a simple pole at $0$ and no other finite poles, even at branch values since those poles would have even order before multiplication by $v$. Thus $B$ is a polynomial plus a constant times $1/X$. Since $r\ge3$, regularity at infinity forces $B=0$, a contradiction.

For a primitive $r$-th root $\xi$, rotation $X\mapsto\xi X$ acts on this class by $\xi^{-1}$. The conjugate eigenline in cohomology is spanned by $dX/v$, by the usual hyperelliptic basis and its conjugates as in §4 of the polynomial proof. Thus $f_1,f_2$ pull back $dX/v$ to equal classes by complex conjugation, and hence to equal holomorphic forms. Dividing by the common pullback of $\omega$ gives equality of the squares of the $X$ coordinates, impossible since $e\ge3$.

For $m=2$ one has $X=(v^2-E)/C$, so the form is $-2C\,dv/(v^2-E)^2$. Its partial fractions give an exact rational differential plus a **nonzero** constant times $d\log((v-\sqrt E)/(v+\sqrt E))$. Equality of the pullbacks implies the ratio of the two pulled-back logarithm arguments has zero divisor: a derivative has zero residues. The ratio is therefore constant, and it tends to one in the common pole parameter since both $v$ coordinates tend to infinity. Hence the $v$ coordinates coincide, contradicting the leading rotation ($e=3$).

## 5. The reflection at an inverse cube

Now $m=3$, $p=1$, $e=d=2$. If any even Laurent exponent has nonzero coefficient, take the least such $j\ge-2$. The first odd power of $s$ in the scaled recursion is then at $\nu=j+3$. Indeed Taylor powers, including inverse Taylor translation, contribute even weights. As in [the polynomial proof](PROOF.md), §5, we get
$$
 \widehat U_*+\widehat U=2c_j s^\nu F+O(s^{\nu+1}),
$$
where $F$ is the first variation of $\ddot U=k U^{-3}+\eta U^j$ in time $t^2$ at $\eta=0$, keeping the leading and resonance coefficients fixed. This follows directly from the recursion: at the first odd weight the only new source is linear in $c_j$, and the linearized autonomous equation has no obstruction at the even resonance index. The parity uses that an $s$-degree $l$ term in $\widehat U$ has powers of $t$ congruent to $l+1$ modulo two. Substituting $\widehat U_*=-\widehat U+2c_j s^\nu X$ in the translated, rescaled polynomial of (6), then dividing by its lowest power of $s$ and specializing to zero, shows that $F$ is algebraic over $K(U_0,V_0)$ by independence.

Work over the algebraic closure of $K(h)$, holding $h$ constant in the differential calculations on the energy curve. With $u=U_0$, $v=V_0$, one has $v^2=E-k/u^2$. The first variation of $\dot U^2+k/U^2-2\eta U^{j+1}/(j+1)$ is zero, being constant in $t$ and odd by parity. As a result
$$
 d(F/v)=\frac{u^{j+1}}{j+1}\frac{du}{v^3}.
$$
The right side has **nonzero residue** over infinity: the term of index $(j+2)/2$ in the expansion of $(1-k/(Eu^2))^{-3/2}$ contributes a nonzero $u^{-1}du$ coefficient. This precludes even an algebraic primitive, since pullback multiplies a residue by the positive ramification index.

Thus $R(\alpha+X)-D^2\alpha$ is odd in $X$. This holds at every finite pole $\alpha$. The finite nonempty pole set must therefore be a singleton: two distinct reflection centers would make it invariant under a nonzero translation. We have proved
$$
 D^2W=\kappa W^{-3}+\rho W^{-1}+P(W),\qquad
 W=y-\alpha,\qquad P\text{ odd polynomial},
 \tag{8}
$$
where $\kappa\ne0$ and $\rho$ are initially in $K$. One cannot yet assert that $\kappa$ is constant merely by testing a single zero sign.

## 6. Zero signs and the degree at infinity

Allow also the rescaling $W=AY,\ \partial=A^2D$ of §1. Write the resulting equation again as
$$
 \partial^2Y=\kappa Y^{-3}+\rho Y^{-1}+P(Y)
$$
using new symbols for the lower coefficients (in particular $\rho$ is multiplied by $A^2$, whereas $\kappa$ is unchanged). Write $u=Y^2$. We have
$$
 \partial^2u=(\partial u)^2/(2u)+2\kappa/u+2\rho+2Y P(Y).
 \tag{9}
$$
At a good zero $u$ has a usual Taylor series in the local time $x$, since (8) is odd and all odd indices in the $\tau$-recursion vanish. Its first derivative is one of $\epsilon=\pm\sqrt{-4\kappa}$. From differentiating (9) after multiplication by $u$, one obtains at the center $\partial\kappa+\rho\epsilon=0$. Hence for a frequent sign
$$
 \epsilon^2=-4\kappa,\qquad \partial\epsilon=2\rho
 \tag{10}
$$
identically. In all these comparisons, an equality at frequent centers of a chosen determination of an element of $K$ forces identity by the zero count. Fix one such sign and put
$$
 H=(\partial u-\epsilon)/u,\qquad
 \partial H=-H^2/2+2P(Y)/Y .
 \tag{11}
$$
The last equality follows by (9)–(10).

If $\deg P\le1$ or $P=0$, take $A=1$. If the other sign also satisfies (10), then $\rho=0$ and $\kappa$ is constant, as required. Otherwise the zeros of the other sign occur only above a **small** base set by the nonzero compatibility condition. The poles of $H$ have small integrated count: at the chosen sign $H$ is regular, at the opposite sign only simple base poles occur, and at ordinary nonzero finite values the analytic equation gives unramified solutions. For the latter fact, a finite branch has regular second derivative, hence finite first derivative, and analytic initial-value uniqueness applies after lifting to a Puiseux parameter. At good points $Y$ cannot have poles, by comparison of orders for a right side growing at most linearly at infinity. Over the small exceptional set $\partial u/u$ has pole orders at most the base ramification indices, even at poles of $Y$; zeros of $Y$ there contribute with multiplicity only a small quantity by §2. Thus $N(r,H)$ is small. Equation (11) is Riccati and gives
$$
 2m(r,H)\le m(r,H)+O_\circ(1+\log r+\log^+T(r,H))+\text{small}
$$
by the logarithmic derivative bound. This forces $T(r,H)$ itself small, i.e. $H\in K$, contrary to independence. This proves (2) in the linear case.

For $n=\deg P\ge3$ we choose $A$ as in §1 (any nonzero constant normalized leading coefficient if $n$ is not yet $3$ or $5$). The degree obstruction at infinity in [the polynomial proof](PROOF.md), §§2–4, still applies. In detail:

* On $|Y|\ge1$ the new negative powers do not affect the bound for $m(r,Y)$, and poles over excluded base points still have small total multiplicity by the identical comparison with the highest term. At good poles the leading balance and resonance divisor are unchanged.
* The losses $p(n-j)+el$ in the recursion there hold for $j=-1,-3$ too, using binomial expansion, so the contact and inverse translation arguments apply. Neither negative power survives the leading autonomous scaling.
* Hence all odd $n\ge7$ are excluded by the same hyperelliptic obstruction. The only possibilities left are $3$ and $5$.

## 7. Removing the one-sign possibility

For $n=3$ write $P(Y)=2Y^3+aY$. From (11),
$$
 \partial H=-H^2/2+4u+2a,\qquad
 \partial^2(H/2)=2(H/2)^3-2a(H/2)+\partial a+2\epsilon .
$$
The pair $H,\partial H$ is algebraically independent over $K$, since $u,\partial u$ are recovered rationally and have transcendence degree two. Apply the degree-three result of [the polynomial proof](PROOF.md), §6. It works verbatim for $\partial=A^2D$: use this local time at good points and the small factors $A^{\pm2}$ in the height estimates, with the characteristic of $H/2$ as reference. Thus $\partial^2a=0$ and $\partial(\partial a+2\epsilon)=0$. It follows that $\partial\epsilon=\rho=0$, and $\kappa$ is constant.

For $n=5$ write $P(Y)=\tfrac34Y^5+aY^3+cY$. We first give an infinity calculation for (9) in this case which also works with $\kappa=\rho=0$ whenever the pair $Y,\partial Y$ is independent. At good poles one has $u=\sigma/x-a(0)/2+O(x)$, $\sigma=\pm1$, as in §6 of the polynomial proof. Put
$$
 H_\sigma=\partial u+\sigma(u^2+a u),\qquad
 R_\sigma=2c-a^2/2+\sigma\partial a .
$$
At poles of sign $\sigma$, $H_\sigma$ is regular, and
$$
 \partial H_\sigma=\frac{H_\sigma^2+4\kappa}{2u}
                    +(\sigma H_\sigma+R_\sigma)u+2\rho .
 \tag{12}
$$
Both signs occur frequently. If not, choose $\sigma$ with infrequent opposite sign. The proximity of $H_\sigma$ is negligible by §6 and the logarithmic derivative estimate. At good finite nonzero points the solution is regular. At good zeros of $Y$ when $\kappa\ne0$ the square $u$ is regular by the zero calculation; in the only $\kappa=0$ application below $\rho=0$ as well, so regularity there is immediate. Over exceptional points derivatives have pole orders bounded by those of $u$ plus the indices and coefficient costs. Thus $H_\sigma,\partial H_\sigma$ have negligible characteristics. Equation (12) would imply the same for $u$, since $H_\sigma^2+4\kappa\ne0$ by independence. This contradiction proves frequency.

In (12) the coefficients of $x^{-1}$ and $x^0$ at each sign now give $\sigma H_\sigma(0)+R_\sigma(0)=0$ and $\sigma\partial R_\sigma(0)+2\rho(0)=0$. Thus
$$
 C=c-a^2/4\ \text{ is constant},\qquad \partial^2a=-2\rho .
 \tag{13}
$$

Return to (10) with $\kappa\ne0$. Define
$$
 F=(H+u+a)/2,\qquad \beta=C+(\epsilon+\partial a)/2 .
$$
By (10), (13) the quantity $\beta$ is constant. Using (11) gives the pair of equations
$$
 \partial F=F(2u+a-F)+\beta,\qquad
 \partial u=u(2F-u-a)+\epsilon .
$$
This change preserves transcendence degree, and $F,\partial F$ recover $u$ rationally. Setting $G=2u+a-F$ gives
$$
 \partial G=-G^2/2+3F^2/2-2aF+a^2/2+2\epsilon+\partial a-\beta .
$$
Consequently $F$ solves (9) in place of $u$ with new data
$$
 \kappa_*=-\beta^2/4,\quad \rho_*=0,\quad
 a_*=-a,\quad c_*=a^2/4+\epsilon+(\partial a-\beta)/2.
$$
Indeed $\partial F=FG+\beta$ and differentiation yields that equation. Apply the infinity calculation (12)–(13) to $\sqrt F\in\mathcal L$, using the characteristic of $\sqrt F$ as reference. Its pair is independent because $F,\partial F$ are, and $\kappa_*=0$ causes no problem as $\rho_*=0$. We obtain $\partial^2(-a)=0$, so the original $\rho$ vanishes and $\kappa$ is constant by (10), (13).

Finally in both degrees $\ell=\partial a$ is constant and cannot vanish: otherwise all normalized coefficients are constant, and integrating once against $\partial Y$ gives a rational first integral with constant value, contradicting independence. Take $Z=a/\ell$. Since rescaling multiplied the original $\rho$ by a nonzero factor and left $\kappa$ unchanged, this proves (2)–(4). $\square$
