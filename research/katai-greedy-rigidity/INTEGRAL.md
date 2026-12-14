# A sharp integral test for greedy-additive rigidity

Research draft. Proposed proof, pending independent review. This companion uses the definitions and the deletion and coupling lemmas in [the power-gap note, §§1–3](POWER.md). It concerns binary interval-filling sequences and absolute continuity. No classification of all continuous, possibly singular, functions is asserted.

## 1. Statement

Write $I=[0,\sum\lambda_j]$, $\Delta_j=\lambda_{j-1}-\lambda_j$. For sufficiently large $y$ assume a nondecreasing $C^2$ function $h$ satisfies, with some $\varepsilon>0$,
$$
 y^\varepsilon\ll h(y)\ll y^{1-\varepsilon},\qquad
 |h'(y)|\ll h(y)/y,\qquad |h''(y)|\ll h(y)/y^2.
 \tag{1}
$$
Set $B(y)=y+h(y)$. Assume the following approximation on all sufficiently late cells, with fixed $a,\gamma>0$:
$$
 \log(1/\Delta_j)=B(y)+O(\exp(-a y^\gamma)),
 \qquad y=\log(1/x),\quad\lambda_j\le x<\lambda_{j-1}.
 \tag{2}
$$
Then $\Delta_j/\lambda_j\ll\exp(-a' y^{\gamma'})$ by (1)–(2) at $x=\lambda_j$, decreasing the decay constants if necessary. Thus (5) of the power-gap note holds.

**Theorem 2.** Every absolutely continuous greedy-additive function is linear if and only if
$$
 \int^\infty \frac{dy}{h(y)^3}=\infty.                                \tag{3}
$$
If the integral is finite there is the same full $L^1$ and $L^\infty$ characterization as in Theorem 1 of the power-gap note, with a different phase. Put
$$
 D(y)=1+h(y),\qquad
 A(y)=\int_{y_*}^{y}\frac{du}{D(u)}+\tfrac12\log D(y)
$$
with $y_*$ sufficiently large. For the remainders $r_t$ after deleting a sufficiently long greedy prefix ending in a zero and then taking a further $t$ nonzero digits, set
$$
 \Phi(x)=\left[\lim_{t\to\infty}\big(A(\log(1/r_t))-t\big)\right]\bmod1.
 \tag{4}
$$
The limit exists and is finite almost everywhere and the phase does not depend on the permitted prefix. As before, one may use the first sufficiently late zero, assigning any fixed value on exceptions. The pushforward $\nu$ of Lebesgue measure on $I$ is equivalent to Lebesgue measure on the circle. All absolutely continuous solutions are $G(x)=\int_0^x f(\Phi(u))\,du$ with $f\in L^1(\nu)$, isometrically for variation; taking $f\in L^\infty$ gives exactly the Lipschitz solutions, isometrically for the Lipschitz norm.

**Example.** For a sequence eventually equal to
$$
 \lambda_j=\exp(-(\log j)^p),\qquad 1<p<\infty,
$$
the sharp rigidity range is $p\ge3$, including the endpoint. Indeed, with $\alpha=1/p$,
$$
 h(y)=y^\alpha-(1-\alpha)\log y-\log p.
$$
By the mean value theorem,
$\Delta_j/\lambda_j=p(\log j)^{p-1}j^{-1}(1+O((\log j)^{p-1}/j))$.
Thus (2) holds first at the left cell endpoint and then throughout by the derivative bound on $B$. The integral is comparable at infinity to $\int^\infty y^{-3/p}dy$. These tails are summable and interval filling from some index on since $\lambda_{j+2}/\lambda_j\to1$. One may start sufficiently late (with a fixed index shift, which leaves (2) valid), or supply any admissible initial segment. This example is far from smooth in the sense of the earlier rigidity question: $\lambda_{j+T}/\lambda_j\to1$ for each fixed $T$.

## 2. The ideal chain and a renewal lower bound

By the whole-path comparison and transfer in [§3 of the power-gap note](POWER.md), consider
$$
 Y_{i+1}=B(Y_i)+E_{i+1},\qquad Y_0\ge y_*,
 \tag{5}
$$
with independent standard exponential noise, independent of the start. We need bounded shift-invariant Borel observables $H$ of the path. It suffices to consider real observables. The functions $B$ and $A$ will only be used above $y_*$, chosen with $h\ge1$ there. Write $\mathbb E_y$ for deterministic start $y$. Then
$$
 q(y)=\mathbb E_y H=\int_{B(y)}^\infty q(z)e^{B(y)-z}\,dz,
 \qquad \mathbb E[H\mid Y_0,\ldots,Y_i]=q(Y_i).
 \tag{6}
$$
In particular $q$ is bounded and uniformly Lipschitz, by total variation of shifted exponentials and bounded $B'$.

Take $Y_0=y_*+E_0$, and write $W$ for the sum over all $i\ge0$ of the densities of $Y_i$. The sum is locally finite since the drift is at least one. With the integral zero when $y<B(y_*)$, the renewal equation reads
$$
 W(y)=e^{y_*-y}+
 \int_{y_*}^{B^{-1}(y)}W(x)e^{B(x)-y}\,dx\quad(y\ge y_*).
$$
We claim
$$
 W(y)\gg1/h(y).                                                      \tag{7}
$$
For a large fixed $M$ use the comparison function
$$
 w(y)=h(y)^{-1}\exp\left(M\int_y^\infty h(t)t^{-2}\,dt\right)\asymp1/h(y).
$$
When $y\ge B(x)$, Taylor expansion on $[x,B(x)]$ gives
$h(y)\ge h(x)(1+h'(x)-O(h(x)^2/x^2))$, and the integral of $h(t)/t^2$ from $x$ to $y$ is at least $h(x)^2/(4x^2)$ for large $x$. Thus, choosing $M$ once and then $x$ sufficiently large,
$$
 \frac{w(x)}{B'(x)w(y)}\ge 1+c\,h(x)^2/x^2.
$$
In the integral operator of the renewal equation applied to $w$, substitute $u=y-B(x)$ and restrict to $0\le u\le(\log y)^2$. There $x\asymp y$ and the gain is at least $c'/y^2$, which exceeds the loss from discarding the exponential tail for large $y$. Hence the integral is at least $w(y)$. On the initial compact range $W\ge c_0w$ by the initial density. Induction in unit intervals, since $B^{-1}(y)\le y-1$, proves (7).

## 3. Divergence: every bounded invariant is constant

The bounded martingale in (6) and (7) imply
$$
 \int^\infty \frac{1}{h(y)}
 \int_{B(y)}^\infty |q(z)-q(y)|^2 e^{B(y)-z}\,dz\,dy<\infty:
 \tag{8}
$$
the same integral with $W$ as weight is the sum of the expected squared increments. For any fixed $0<\eta<1$ this implies
$$
 \int^\infty \frac{J(u)}{h(u)}\,du<\infty,\qquad
 J(u)=\int_u^{u+3\eta}\int_u^{u+3\eta}|q(z)-q(z')|^2\,dz\,dz'.
 \tag{9}
$$
Indeed, subtract $q(y)$ from both values, use (8) on the bounded interval starting at $u=B(y)$, and use $B'\ll1$, $h(B(y))\ge h(y)$.

If $q$ is nonconstant, choose two fixed starts with values differing by $\delta>0$. For every $v$ above them stop each chain on first reaching $[v,\infty)$. The times are bounded at fixed $v$. The stopped value of $Y$ exceeds $B(v)+C$ with probability at most $e^{-C}$: from any pre-crossing state $x<v$ the probability of this event on the next step is at most $e^{-C}$ times the probability of crossing on that step, by the exponential tail and $B(x)\le B(v)$. By optional stopping for (6), for a sufficiently large fixed $C$ the oscillation of $q$ on every $[v,B(v)+C]$ is at least $\delta/2$.

Choose $\eta$ small enough that replacing $q(x)$ by its mean $m(x)$ on $[x,x+\eta]$ changes it by at most $\delta/16$. Join two points witnessing the oscillation by a mesh of step $\eta$ with possibly one shorter final step. There are $O(h(v))$ steps for large $v$, so by Cauchy the sum of the squared successive differences of $m$ is $\gg1/h(v)$. For a step from $x$ to $x'\in(x,x+\eta]$, Jensen gives
$$
 \eta^3 |m(x')-m(x)|^2\le\int_{x-\eta}^{x}J(u)\,du.
$$
The charging intervals have disjoint interiors. Also $h(u)\asymp h(v)$ on $[v-\eta,B(v)+C+1]$ by (1). Therefore each such oscillation costs
$$
 \int_{v-\eta}^{B(v)+C}J(u)\frac{du}{h(u)}\gg h(v)^{-2}.
$$
Take $v_{j+1}=B(v_j)+C+1$. The intervals are disjoint, and $\int_{v_j}^{v_{j+1}}h^{-3}\asymp h(v_j)^{-2}$. This contradicts (9) under (3). Hence $q$ is constant. The conditional expectations in (6) converge to $H$, so the constant is common to all start laws. Transfer and deletion prove linearity.

## 4. Convergence: existence and regularity in the initial state

Assume now $\int^\infty h^{-3}<\infty$. For $u\ge y_*$ and $e\ge0$, Taylor's formula and (1) give
$$
 A(B(u)+e)-A(u)
 =1+\frac{e-1}{D(u)}
   +O\left((h(u)/u)^2+(1+e)^2/u\right).
 \tag{10}
$$
Indeed, integrating $1/D$ over $[u,u+D(u)]$ gives $1-D'(u)/2+O((h(u)/u)^2)$, and half the change of $\log D$ cancels the first-order correction. For the extra length $e-1$ use
$|1/D(z)-1/D(u)|\ll(z-u)/(uD(u))$ on $z\ge u$, from monotonicity and $D'/D\ll1/z$.

Start deterministically at $y_*$. The intervals $[Y_i,B(Y_i)]$ have disjoint interiors and $h$ varies by a bounded factor on them. Consequently
$$
 \sum_i D(Y_i)^{-2}\ll\int_{y_*}^\infty h(t)^{-3}\,dt,\qquad
 \sum_i (h(Y_i)/Y_i)^2\ll\int_{y_*}^\infty h(t)t^{-2}\,dt .
 \tag{11}
$$
Also $Y_i\gg(1+i)^{1/(1-\varepsilon)}$ by comparing successive powers $Y_i^{1-\varepsilon}$ using $h(y)\gg y^\varepsilon$ (decrease $\varepsilon$ if necessary). The martingale differences $(E_{i+1}-1)/D(Y_i)$ are square summable in expectation, and the errors in (10) are absolutely summable in expectation. It follows that for almost every noise sequence $e=(e_i)_{i\ge1}$ the limit
$$
 L_e(y)=\lim_{n\to\infty}\big(A(Y_n(y,e))-n\big)
 \tag{12}
$$
exists at $y=y_*$, and $L_e(y_*)$ is integrable.

In fact on a common full-measure noise set it exists for every $y\ge y_*$ and defines a strictly increasing $C^1$ function onto $[L_e(y_*),\infty)$, with
$$
 L'_e(y)>0,\qquad D(y)L'_e(y)\longrightarrow1\quad(y\to\infty).
 \tag{13}
$$
For this, the derivative of the finite expression in (12), multiplied by $D(y)$, equals
$$
 \big(1+D'(Y_n)/2\big)
 \prod_{i<n}
 \frac{(1+h'(Y_i))D(Y_i)}{D(Y_{i+1})}.
$$
For one factor at $u=Y_i$ the absolute logarithm is
$\ll(h(u)/u)^2+(1+e_{i+1})/u$: expand $D(u+D(u))$ at $u$, then use the bound on $(\log D)'$ for the shift $e_{i+1}-1$. The sum of the first errors after step $m$ is bounded by the second integral of (11) starting at $Y_m$. The other errors are dominated uniformly in $y$ by a summable random series from the deterministic growth bound and finite first moments. Thus the products converge uniformly with positive limit, and that limit tends to one as $y\to\infty$ by (11) and dominated convergence. Since $D'(Y_n)\to0$ uniformly, integration of the derivatives from $y_*$ proves (12) for all starting values and (13). The range is unbounded since $\int^\infty 1/D=\infty$.

## 5. Convergence: identifying the whole phase space

Write $\sigma$ for the shift of a noise sequence. The joint law of $(L_e(Y_0),e)$ for any independent absolutely continuous start is absolutely continuous with respect to Lebesgue measure times the noise product law, by (13) and change of variables for fixed $e$. We show that every bounded shift-invariant observable of the ideal path is a common measurable function of $L_e(Y_0)\bmod1$.

On a full-measure noise set (12)–(13) hold for every shifted noise sequence. Also $L_{\sigma^t e}(y_*)=o(t)$ almost surely by integrability, identical distributions and the first Borel–Cantelli lemma. For each real $v$ the path at all sufficiently late times is therefore recovered by
$$
 y_t=L_{\sigma^t e}^{-1}(v+t).
$$
The inverses are measurable, for instance by comparison with rational inputs, and the identity
$L_{\sigma e}(B(y)+e_1)=L_e(y)+1$ gives the transition in (5). Evaluate $H$ on the recovered eventual tail. For fixed $v$ this random variable is measurable up to null sets with respect to the noise after every finite time: start reconstruction after that time, ignoring any finite initial part before all inverses exist. Thus it is almost surely a constant $f(v)$ by the zero-one law (equivalently use versions defined from each tail and take their limsup). Take $f$ Borel by integration. Shifting sends $(v,e)$ to $(v+1,\sigma e)$, so $f$ is one-periodic. Fubini and joint absolute continuity justify substitution of the random $v=L_e(Y_0)$, proving the representation.

The phase in (4) is stable under the resampling in (7) of the power-gap note since $A'$ is bounded. Thus existence, absolute continuity of its distribution and representation of every invariant follow by that note's transfer. For the reverse absolute continuity, mix the uniform starting intervals $(0,s)$ with
$\log(1/s)=A^{-1}(k+t)$, $0<t<1$ uniform, $k$ a large integer. For fixed good noise $e$ and fixed $E_0$, the ideal lifts
$$
 t\longmapsto L_e\big(A^{-1}(k+t)+E_0\big)
$$
have derivative tending uniformly to one by (13), $A'=(1+D'/2)/D$, and $D(y+E_0)/D(y)\to1$. Their images modulo one tend in total variation to uniform measure, since the image intervals have lengths tending to one and densities uniformly tending to one there. Dominated convergence and the whole-path bound transfer this to the mixed actual laws. Every positive-measure set of phases is therefore attained on a positive-measure set of inputs. The derivative equivalence of the power-gap note completes the proof.
