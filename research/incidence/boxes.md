# A lower bound of $(2+101/297-o(1))n$

**Prior work and withdrawal from the estimates.** [Hara's November supplement](https://github.com/renomu/No-Four-on-a-Circle-Problem-in-the-Grid/blob/2181ef8a1fd85602f7910ef985945ee0d103ab62/JCTA_Supplementary_Code/README.md#L20-L36) reports the limiting coefficient $5/2$. [Guo's November theorem statement](https://github.com/VictorZhenyuGuo/The-No-Four-On-A-Circle-Problem/blob/dd5eb7052b864c34cb562bb41c694db080358fc0/LiteralMainTheorems.lean#L70-L72) gives the stronger lower bound $5n/2-O(n/\log n)$ for the same problem. We have not independently verified these proofs. We retain our matching calculations as method notes only and do not claim a new bound.

We use the first two matchings of [the basic proof](PROOF.md) and the joint moment method of [the third matching](third.md). The present note specifies a new sampling rule and proves the degree estimates it needs. It is independent of the other refinements. A [short exact certificate](verify_boxes.py) checks the finite inequalities below.

**Claim.** For every $\eta>0$ and all sufficiently large $n$, at least $(2+101/297-\eta)n$ grid points can be chosen with no four on a line or circle. In particular this gives more than $2.34n$.

## 1. Sampling with prescribed partner weights

Use normalized coordinates $(z,t)=((x_1-1/2)/n,(x_2-1/2)/n)$ for the root $x$. These coordinates commute with the symmetries of the grid. For each heavy direction call the red and blue points of $S$ on the line through $x$ its partners, when present. We only mark points of $U$. Conditional on $A,C$, mark these independently with probability $\alpha$ times the product of the following weights, one per direction. We choose $\alpha>0$ sufficiently small and absolute.

**Horizontal.** If either partner is absent the weight is zero. Otherwise let $r,b$ be the normalized first coordinates of the red and blue partners. Use weight
$$
\frac{F(z,r,b)}{|z+r-1||z+b-1|},
$$
where a zero numerator always means zero weight. Define $F=81T_{ijk}/404$ on the boxes indexed by $i=\lfloor9z\rfloor$, $j=\lfloor9r\rfloor$, $k=\lfloor9b\rfloor$. Use symmetry in $j,k$ and simultaneous reversal $(i,j,k)\mapsto(8-i,8-j,8-k)$. The following table gives all nonzero entries with the symmetries understood (a repeated entry is assigned only once). Each triple in a row is $(j,k,T_{ijk})$.

| $i$ | Entries |
|---|---|
| 0 | $(0,1,32), (0,3,4), (1,1,80), (1,2,106), (1,3,20)$ |
| 1 | $(0,0,44), (0,1,96), (0,2,55), (0,3,29)$ |
| 2 | $(0,0,88), (0,1,2), (0,2,9), (0,3,95), (1,1,52), (1,2,26)$ |
| 3 | $(0,1,2), (0,2,68), (0,3,4), (0,7,97), (1,7,31)$ |
| 4 | $(0,7,35), (0,8,132), (1,8,35)$ |

Thus $F$ integrates to one over $r,b$ for every $z$, since $\sum_{j,k}T_{ijk}=404$. On its support both denominator factors are at least $1/9$, by $|i+j-8|,|i+k-8|\ge2$. The vertical weight uses the same rule with the second coordinates. The table was chosen by optimizing line and bisector bounds as linear inequalities and rounding. Only its explicit entries are used in the proof.

**Positive diagonal.** Write $\ell=1-|z-t|$, $s=\min(z,t)$, so $s$ ranges over the midpoints of the mesh of width $1/n$ on $[0,\ell]$ along the line. Set
$$
H(v)=(4+3v)/7,\quad p(v)=(2v-v^2)H(v)=v(8+2v-3v^2)/7,\quad
Q(v)=\int_0^v p(w)\,dw=v^2(48+8v-9v^2)/84,
$$
$$
\kappa=31/50,\qquad
g_\ell(s)=Q(s)+Q(\ell-s)+\kappa(1-\ell).
$$
A partner with line coordinate $r$ supplies the factor $H(|s+r-\ell|)$. A missing partner supplies $\kappa$. Multiply the two factors and divide by $g_\ell(s)^2$. Use the same rule on the negative diagonal after reflecting one coordinate. By continuity and positivity on $0\le s\le\ell\le1$, $g_\ell(s)$ is bounded below by an absolute positive constant.

**Other directions.** Use $(1-b_d(x))^{-2}$ as in the third matching. Section 3 of the basic proof bounds the product of these weights by an absolute constant independent of $M$ for sufficiently large $n$. Thus the whole sampling probability can be made at most one by a single choice of $\alpha$, independent of $M$.

## 2. Calculating joint moments

We explain how to apply the replacements of Section 3 of the third matching with the new weights. Indicators for avoiding the slot events are always included for each root, except at explicitly dropped slots in degree upper bounds.

**Free slots.** Let $J_y$ denote selection of $y$ in the slot colour, and $I_y$ the slot event with partner $y$. For a specified line, sums over $y$ run through its grid points other than the root. The expression $J_y-I_y$ indicates that $y$ is selected and its slot event does not occur. In a joint moment its replacement, inside sums over free $y$, is
$$
n^{-1}(1-c(x,y)),\qquad
c(x,y)=n^{-2}\#\{u\in G:R_{B(x,y)}(u)\in G\}.
$$
For an axis weight sum over both partners using the product of these two expressions, multiplied by the weight depending jointly on the partners and root. For a horizontal partner with coordinate $r$, the reflection formula gives $1-c(x,y)=|z+r-1|$ exactly in our coordinates. Thus the replacement cancels the denominators, giving $\int F(z,r,b)\,dr\,db+O(1/n)=1+O(1/n)$ uniformly at every root. The vertical calculation is the same.

For a free diagonal slot expand the factor including avoidance as
$$
\kappa\left(1-\sum_y J_y\right)+
\sum_y H(|s+r_y-\ell|)(J_y-I_y),
$$
where $r_y$ is the line coordinate of $y$. Reflection exchanges and reverses the two coordinates with common offset, so $c(x,y)=(1-|s+r_y-\ell|)^2$ exactly. The replacement is therefore
$$
\kappa(1-\ell)+\int_0^\ell p(|s+r-\ell|)\,dr+O(1/n)
=g_\ell(s)+O(1/n).
$$
The two slots cancel the normalizing denominator. For the other directions cancellation follows from (1) of the basic proof. Consequently the expected number of marked points is $(\alpha+o(1))n^2$.

**Prescribed slots.** For a line degree, the two axis partners in that line direction are prescribed if the line is an axis line. Incomplete axis lines have degree zero. For a diagonal line, split according to which of its two partners are present, prescribing the present ones. Form an upper bound in each case by ignoring the requirement that the remaining partners be absent, using the constant $\kappa$ in each missing position and dropping the corresponding avoidance event. This is valid before expansion since the terms are nonnegative and agree with the desired contribution on the specified presence pattern. For a prescribed present partner the replacement of the avoidance indicator is $1-c(x,y)$, with its weight still present. The partner selection factor $1/n$ is included only once for the entire line, as in the third matching. In the bisector calculation prescribe one partner per root, dropping its avoidance event but retaining its sampling weight. Its opposite colour slot remains free. In all line and bisector calculations the slots in other directions are free.

**Verification of the tests.** These replacements refer to sums of joint moments over all real vertices of a fixed type and direction, with total error $o(n^{h+1})$ for fixed order $h$. The single-root calculation has error $o(n^2)$. Here are the details of the changes to Section 3 of the third matching.

1. The expansion permits a slot with only the free label $y$ and no endpoints. It adds one scalar parameter and one coloured label. All genericity checks concerning $y$ are unchanged and there is no endpoint or slot bisector to check. A fresh $y$ costs $O(n)$ choices with a factor $1/n$. At its first unintended repetition the same line-incidence saving applies. A fixed red or blue $y$ gives exactly the same parameter savings with or without endpoints. Once red is chosen a free red $y$ is unique on its line if present, and a blue one has $O(n)$ choices. The two matching tests and blue drops thus apply unchanged. This covers the expansions of $J_y$ as well as $I_y$.
2. The line calculation with prescribed partners applies to diagonals with zero, one or two such partners. In the notation of that section a line with $l$ partners still has $h+1+l$ initial parameters, one level and one line coordinate per root or partner. No free $y$ has the line direction. The only possible forced heavy pair among these partners is the pair of different colours when both are present. The prescribed slot levels are sums of root and partner coordinates along the line, distinct as forms from one another and from the partner-pair level. These are precisely the facts used in the genericity and repetition checks. A prescribed red or blue partner fixed in a test fixes the line level and its own coordinate. An unfixed red partner is determined by the level after red selection. A fixed $v$ in a prescribed slot again determines the root once the partners are chosen. No step requires both partners to be present or an axis direction. There are at most four presence patterns, independent of $h$.
3. The weights on all parameters, including the joint axis weights, are bounded for fixed $M,h$. Each expansion term can be tracked with its sign outside the test by multiplying the configuration weight by the indicated nonnegative factors before summing over assignments of labels. This changes neither the parameter estimates nor the bounds for discarded configurations. A shared prescribed partner is counted only once as a label even when its coordinate enters multiple factors. The weights have no further dependence on the matchings. All sums use finitely many tests for fixed $M,h$.

## 3. Axis bounds

We bound the inner degree sums of Section 2 of the third matching divided by $\alpha n$, with uniform errors $o(1)$. For a horizontal line with prescribed coordinates $r,b$ both denominators cancel. The coefficient is
$$
\int_0^1 F(z,r,b)\,dz=\frac9{404}\sum_i T_{ijk}\le297/101.
$$
For a bisector with normal in this direction let $K=z+r$ be the common normalized sum of paired coordinates. The opposite colour factor cancels as above, and the prescribed colour lacks its cancellation. The two colour choices give
$$
\frac{2}{|K-1|}\int_{\{0<z<1,\ 0<K-z<1\}}\int_0^1 F(z,K-z,b)\,db\,dz.
$$
Take this as zero near $K=1$ where the support is empty. The integral is piecewise linear in $K$ with knots at multiples of $1/9$, since each pair of coordinate intervals contributes their overlap length after reflection. Thus the ratio has its maximum at a knot. At $K=m/9$ with $m\ne9$ the value is
$$
\frac{9\sum_{i+j+1=m}\sum_k T_{ijk}}{202|9-m|}\le297/101.
$$
Both maxima are verified by the certificate. All grid approximations are uniform, since a bounded number of interval endpoints per coordinate contribute errors of size $O(1/n)$ and nonzero terms have denominator at least $1/9$. Vertical bounds are identical.

## 4. Diagonal and remaining bounds

For a diagonal line the coefficient for any presence pattern is at most
$$
\max\left\{
\int_0^\ell \frac{p(s)^2}{g_\ell(s)^2}\,ds,\
\int_0^\ell \frac{\kappa^2}{g_\ell(s)^2}\,ds
\right\}.
$$
Indeed use Cauchy–Schwarz on the two partner factors, each either $\kappa$ or $p(|s+r-\ell|)$. The latter has largest squared integral against $g_\ell^{-2}$ at an endpoint choice of $r$. To see this, $p$ increases and $g_\ell'(s)=p(s)-p(\ell-s)$, so the density is symmetric and decreases outwards. For any radius its mass within that distance of $\ell-r$ is minimized at an endpoint, by sliding the interval away from the centre with the density extended by zero. Integrate the resulting tail inequality against the derivative of $p^2$.

For a diagonal bisector the value $\delta=|s+r-\ell|$ is constant over all candidate roots. Indeed on the positive diagonal the reflection is $(z,t)\mapsto(K-t,K-z)$, and $s+r-\ell=K-1$. On a line of length $\ell$ the admissible range of $s$ has length $(\ell-\delta)_+$. The prescribed slot contributes $H(\delta)$, the free one gives $g_\ell(s)$, and the two choices of colour give a factor two. Write
$$
I=\int_0^1\int_0^\ell \frac{ds\,d\ell}{g_\ell(s)}.
$$
Since $Q$ is convex and $Q(0)=0$, we have $Q(s)+Q(\ell-s)\le Q(\ell)\le\ell Q(1)$. As $Q(1)=47/84<\kappa$, this gives $g_\ell(s)\le\kappa$. The excluded region in the integral has area $\int_0^1\min(\ell,\delta)\,d\ell=\delta(1-\delta/2)$. There are two diagonal lines per length increment in normalized coordinates, one on either side of the main diagonal. Hence the coefficient is at most
$$
4H(\delta)\left(I-\frac{\delta(1-\delta/2)}{\kappa}\right)
\le \frac{16}{7}I.
$$
For the last inequality, $I<1.3$ by the certificate below, so $3\kappa I\le(4+3\delta)(1-\delta/2)$ for $0\le\delta\le1$ (the right side is at least $7/2$). The passage to integrals is uniform by the common Lipschitz bounds on the integrands and the positive lower bound for $g_\ell$. The negative diagonal follows by reflection.

The certificate bounds both line integrals and $16I/7$ by $297/101$ uniformly in the line length. To specify its rational upper sums, take $N=1536$ and write $s=\ell v$. On
$$
i/N\le\ell\le(i+1)/N,\qquad j/N\le v\le(j+1)/N
$$
use the denominator lower bound
$$
g_\ell(\ell v)\ge Q(ij/N^2)+Q(i(N-j-1)/N^2)+\kappa(1-(i+1)/N).
$$
Use the upper endpoints in the numerators $\ell p(\ell v)^2$, $\ell\kappa^2$ and $16\ell/7$ respectively. Round each summand including the mesh width or area upwards in units of $10^{-10}$. For the line bounds take the maximum over $i$ of the sums over $j$, and for the bisector bound sum over both indices. The resulting upper bounds are $2.9347553424$, $2.9079704922$ and $2.9214045290$.

For all other directions $1-b_d\ge3/4-o(1)$ as before. Dropping both slots for lines and only the prescribed slot for bisectors gives coefficients at most $16/9$ and $8/3$ respectively.

## 5. Conclusion

In a line moment each prescribed partner has at most $n$ choices, offset by its $1/n$ selection factor. The four possible diagonal patterns thus cost at most an overall factor four, independent of $h$. The preceding estimates give (2) of the third matching with $\beta=(297/101)\alpha$ and an enlarged $C_M$. There is no change to the codegree argument, since it used only spread of $S$. The pruning and matching argument of Section 4 there, starting with $(\alpha+o(1))n^2$ expected edges, yields the asserted coefficient $2+\alpha/\beta=2+101/297$ in the limit.
