# Biasing the third matching by the old axis partners

**Prior work and withdrawal from the estimates.** [Hara's November supplement](https://github.com/renomu/No-Four-on-a-Circle-Problem-in-the-Grid/blob/2181ef8a1fd85602f7910ef985945ee0d103ab62/JCTA_Supplementary_Code/README.md#L20-L36) reports the limiting coefficient $5/2$. [Guo's November theorem statement](https://github.com/VictorZhenyuGuo/The-No-Four-On-A-Circle-Problem/blob/dd5eb7052b864c34cb562bb41c694db080358fc0/LiteralMainTheorems.lean#L70-L72) gives the stronger lower bound $5n/2-O(n/\log n)$ for the same problem. We have not independently verified these proofs. We retain our matching calculations as method notes only and do not claim a new bound.

We obtain more than $2.235n$ points for all sufficiently large $n$. This refinement uses [the basic proof](PROOF.md) and [the third matching](third.md), independently of any other choice of weights.

The axis bisectors near the middle of the square have many candidate points. We give somewhat more weight to candidates whose axis bisectors lie farther from the middle. Although this depends on the first two matchings, the same joint moments still work.

## Sampling rule

For $0\le t\le1$ let
$$
H(t)=1+5t-3t^2,\qquad p(t)=tH(t),\qquad
Q(t)=\int_0^t p(v)\,dv=t^2/2+5t^3/3-3t^4/4,\qquad
g(t)=Q(t)+Q(1-t).
$$
For $x\notin S$ and an old horizontal partner $y\in S$ in its row put $\delta(x,y)=|x_1/n+y_1/n-1|$. Use the second coordinates for a vertical partner. Let $\mathcal A(x)$ denote these at most four old partners. Put $z=x_1/n$, $t=x_2/n$ and
$$
P_*(x)=g(z)^2g(t)^2\prod_{d\text{ non-axis}}(1-b_d(x))^2.
$$
The product uses the non-axis directions in $D$. Since $1\le H\le4$ and $g(z)=\int_0^1p(|z+v-1|)\,dv\ge f(z)\ge1/4$, Section 3 of the basic proof gives an absolute positive lower bound for $P_*$ uniform in $M$ for sufficiently large $n$. Take a fixed $\alpha>0$ at most $4^{-4}$ times this lower bound. Conditional on $A,C$, mark the points $x\in U$ independently with probabilities
$$
\frac{\alpha}{P_*(x)}\prod_{y\in\mathcal A(x)}H(\delta(x,y)).
$$
Use the marked points for the third hypergraph.

## Joint moment rules

In the calculations of the third matching, write the deterministic weight per root as $\alpha/P_*(x)$. For non-axis slots use exactly the same inclusion-exclusion and replacement rules as before. For a retained axis slot at $x$ with free partner of colour $\sigma$, let $J_y$ be the indicator that the point $y\ne x$ on that axis line has colour $\sigma$. Let $I_{i,y}$ be the original slot indicator with the partner required to equal $y$. Absence of the slot event, multiplied by the sampling factor for this slot, is exactly
$$
1+\sum_y(H(\delta(x,y))-1)J_y
-\sum_y H(\delta(x,y)) I_{i,y},
$$
since at most one $J_y$ is nonzero. Its replacement in the joint moment formula for a horizontal slot is therefore
$$
1+\frac1n\sum_y(H(\delta(x,y))-1)
-\frac1n\sum_y H(\delta(x,y))c(x,y)
=g(z)+O(1/n).
$$
Here $1-c(x,y)=\delta(x,y)+O(1/n)$ by the axis reflection formula. The vertical replacement is $g(t)+O(1/n)$. If an axis partner $y$ is prescribed, a retained slot instead gives $H(\delta(x,y))(1-c(x,y))=p(\delta(x,y))+O(1/n)$. In the bisector calculation, when dropping the prescribed slot we still keep its sampling factor $H(\delta(x,y))$.

For clarity, these replacements require the following small extension of Section 3 of the third matching. On expansion we now allow a free slot with just the label $y$, omitting $u,v$, and bounded deterministic weights on all parameters. The isolated $y$ adds one scalar parameter and one coloured label. Its genericity conditions are exactly the earlier ones involving $y$, with no endpoint or slot bisector to check. A first unintended repetition of this $y$ is covered by the same line-incidence argument, and if it is fresh its $O(n)$ choices cancel its $1/n$ factor. A fixed red or blue $y$ gives exactly the same savings in the tests regardless of whether its endpoints are present. After selecting red, an unprescribed red $y$ is determined on its line, and a blue one has $O(n)$ choices as before. The allowed heavy pairs are unchanged except for omitted endpoints, so the blue drops have the same bounds. Apply the tests to each expansion term with its sign taken outside the test, retaining the nonnegative weight inside. All weights are bounded for fixed $M,h$, keeping every error estimate valid. This also applies to the single-root formula of the basic proof. In particular,
$$
\mathbb E|T|=(\alpha+o(1))n^2.
$$
In the degree moments all per-slot errors are uniform and there are boundedly many factors, hence the aggregate errors are still $o(n^{h+1})$.

## Degree bounds

Use Section 2 of the third matching and divide the inner sums by $\alpha n$. We bound each by
$$
A_0+o(1),\qquad A_0=4.255.
$$
All Riemann sum errors are uniform, since the functions involved are bounded and uniformly Lipschitz on the respective intervals.

**Axis lines.** At a complete horizontal line, with prescribed partner coordinates $R,H_0$ in units of $n$, the bound sought is for
$$
\int_0^1\frac{p(|z+R-1|)p(|z+H_0-1|)}{g(z)^2}\,dz.
$$
By Cauchy–Schwarz it suffices to take equal partner coordinates. The function $p$ increases, since $p'(t)=1+10t-9t^2\ge1$. Consequently $g'(z)=p(z)-p(1-z)$ and the density $g(z)^{-2}$ is symmetric about $1/2$ and decreases outwards. For any radius $r$, the mass within distance $r$ of a point in $[0,1]$ is minimized when that point is an endpoint. Indeed extend the density by zero and slide the interval of length $2r$ away from the centre. The mass cannot increase since the entering end is at least as far from the centre as the departing end. Integrating the tails of the increasing function $p^2$ thus bounds the display by
$$
L=\int_0^1 p(z)^2/g(z)^2\,dz.
$$
The same argument covers vertical lines.

**Axis bisectors.** The factor from the prescribed partner is now $H(\delta)$ with the common value $\delta=|K/n-1|$ on a bisector $x_1+y_1=K$. The opposite slot contributes $g(z)$ and the vertical slots cancel. The allowed $z$ with $y$ in the grid form, up to endpoint errors, an initial or final interval of length $u=1-\delta$. By symmetry and the factor two from the two partner colours, the required bound is for
$$
B=\max_{0\le u\le1}2H(1-u)\int_0^u\frac{dz}{g(z)}.
$$

**Other directions.** All axis factors cancel. For $m(d)\ge2$, $1-b_d\ge3/4-o(1)$ gives bounds $16/9$ and $8/3$, respectively, for the line and bisector coefficients. On a diagonal $1-b_d\ge f(z)+1/6-o(1)$, and each first coordinate occurs at most once along a line. Enlarge the domain to the whole grid for bisectors. Thus the respective bounds are
$$
J=\int_0^1\frac{dz}{(f(z)+1/6)^2},\qquad
K_0=2\int_0^1\frac{dz}{f(z)+1/6}.
$$

## Rational certificate and conclusion

The following short certificate proves $\max(L,B,J,K_0)<4.255$ using rational upper sums. On $[x,y]$ of width $1/N$ the endpoint $r$ nearest $1/2$ minimizes both denominators, since $N$ is even. The function $p$ increases and $H(1-u)\le H(1-x)+1/N$ there since $H'\ge-1$. The upper sum through $y$ bounds the partial integral for every $u\in[x,y]$. Rounding each summand upwards to the next multiple of $1/S_0$ keeps the arithmetic small.

~~~python
from fractions import Fraction as F
from math import ceil

N, S0 = 1024, 10**10
def up(v):
    return F(ceil(v*S0), S0)

def H(t):
    return 1+5*t-3*t*t

def Q(t):
    return t**2/2+5*t**3/3-3*t**4/4

L = B = J = K0 = partial = 0
for j in range(N):
    x, y = F(j,N), F(j+1,N)
    r = y if j < N//2 else x
    g = Q(r)+Q(1-r)
    d = F(5,12)+(r-F(1,2))**2
    L += up((y*H(y)/g)**2/N)
    partial += up(1/(N*g))
    B = max(B, 2*(H(1-x)+F(1,N))*partial)
    J += up(1/(N*d*d))
    K0 += up(2/(N*d))
assert [ceil(v*1000) for v in (L,B,J,K0)] == [4241,4243,4254,4086]
~~~

The moment bound (2) of the third matching thus holds with $\beta=\alpha A_0$ in place of $2a/3$. Its pruning, spread and deletion argument is unchanged, with the expected number of candidate edges now $(\alpha+o(1))n^2$. This gives
$$
(2+1/A_0-o(1))n=(2+200/851-o(1))n
$$
points. Since $200/851>0.235$, this proves the stated bound.
