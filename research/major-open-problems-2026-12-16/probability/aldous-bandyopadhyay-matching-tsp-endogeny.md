# The uncapped matching and TSP recursions in every positive pseudo-dimension

Proposed proof, independently checked; not externally refereed. No claim about finite-graph TSP cost or a global domain of attraction.

**Theorem.** For every real \(q>0\) and positive integer \(r\), let \((\xi_i)_{i\ge1}\) be the increasing points of a Poisson process on \((0,\infty)\) of intensity \(t^{q-1}\,dt\). The equation
\[
X\ \stackrel{\mathrm d}{=}\ \operatorname{ord}_r\{\xi_i-X_i:i\ge1\},
\tag{1}
\]
with independent identically distributed child values \(X_i\) of law \(X\), independent of the entire Poisson process, admits exactly one probability law on \(\mathbb R\). Its invariant recursive tree process is endogenous: the root value is measurable with respect to the innovations of the tree. In fact, the diagonal is the only bivariate fixed point with these marginals. Capped fixed-point laws, with upper cap tending to infinity, converge to the uncapped law, whether or not one selects a unique capped solution.

For \(r=1\) and \(r=2\) this gives the exact laws and endogeny in [Aldous–Bandyopadhyay, 2005, §7.4, equations (94)–(95) and Open Problems 63–64](https://www.stat.berkeley.edu/~aldous/Papers/me107.pdf#page=53), with precisely their normalization (mean number below \(x\) is \(x^q/q\)).

**Prior scope.** [Bandyopadhyay, *Endogeny for the logistic recursive distributional equation*](https://arxiv.org/abs/math/0401389), already covers \(q=r=1\). [Salez, Theorem 1](https://arxiv.org/pdf/1409.2813#page=2) proves scalar existence, uniqueness and cap convergence for \(q>1,r=1\); his §4 gives the horizontal shift-squeezing argument that is extended below by estimating the integrated power before differentiating. [Khandwawala, Theorem 1](https://arxiv.org/pdf/1405.1316#page=5) proves scalar uniqueness and attraction modulo translations at intensity one (\(q=1\)) for every order \(r\) (his \(d\) denotes the order, **not** pseudo-dimension); [Parisi–Wästlund, Proposition 2.1](https://arxiv.org/pdf/1801.00034#page=4) independently treats the scalar \(q=1,r=2\) case. For endogeny of the standard \(r\)-min PWIT recursion at all orders, credit [Murthy's 2025–26 IISc project statement](https://cni.iisc.ac.in/highlights/janakymurthy2025/) and [August 2026 talk](https://www.youtube.com/watch?v=UL_lti9qGgQ); no novelty is asserted at \(q=1\). [Kleptsyn–Triestino, Theorems 3–4, Remark 11 and Remark 13](https://arxiv.org/pdf/1610.06946#page=23) state the scalar and endogeny results for \(q>1\) at all orders and the scalar result also at \(q=1\), while singling out \(q\le1\) for endogeny outside the known logistic case. [Triestino’s publication list](https://mtriestino.perso.math.cnrs.fr/works.html) marks this preprint as needing substantial revision. We credit its claimed scope and do not rely on its proof. For \(0<q<1\), [Larsson, Theorem 1 and the diluted-game section](https://arxiv.org/abs/1403.3635) prove the finite matching limit and capped valuation uniqueness; they do not establish uncapped uniqueness or endogeny. For the exact distinction see [D'Achille–Goldman–Grotto–Mattesini–Trevisan, December 2026, Theorem 2.2 and its source notes](https://hexagonmath.org/pdf/2611.00982v2#page=8). Their [combinatorial optimization paper, Propositions 2.3 and 8.3](https://hexagonmath.org/pdf/2612.01782v1), gives uniqueness for every bounded recursion at all \(q>0\) (even with independent bounded capacities), and all-order endogeny at the *logarithmic cost* endpoint, whose Gamma law is for a different uncapped recursion. In §11 they cite Murthy alongside Khandwawala and Kleptsyn–Triestino. On the primary sources checked, the outstanding parts addressed here are scalar uniqueness/existence and endogeny for every \(0<q<1\). This is one argument for the two questions, not a novelty claim outside the subunit regime.

## 1. Scalar equation and uniform tightness of clipped laws

Set
\[
P(a)=e^{-a}\sum_{j=0}^{r-1}a^j/j!,\quad p(a)=-P'(a)=e^{-a}a^{r-1}/(r-1)!,
\qquad
(Iu)(x)=\int_0^\infty t^{q-1}u(t-x)\,dt .
\tag{2}
\]
Interpret \(P(\infty)=0\); in the symmetric representation \(Iu(x)=\int K(x,y)u(y)dy\), put \(K(x,y)=(x+y)^{q-1}\) for \(x+y>0\), zero otherwise. The value at the boundary is immaterial. For survival \(f(x)=\Pr(X>x)\), marked-Poisson counting of scores \(\le x\) gives mean
\[
A(x)=If(x)=q^{-1}\mathbb E(x+X)_+^q.
\tag{3}
\]
Using \(>\) or \(\ge\) inside the mark probability has no effect after integrating over \(t\), even before proving the law atomless. With a proper solution of (1) the positive \(q\)-moment is finite: otherwise \(A(x)=\infty\) for all \(x\) and the score process has infinitely many points below every threshold, incompatible with a real-valued output. Conversely, for any input with finite positive \(q\)-moment, \(A(x)\) is finite, tends to zero at \(-\infty\), and tends to infinity at \(+\infty\) by a lower bound on one positive-mass interval of marks. The \(r\)-th score is a real value a.s., and its survival is \(Tf=P(If)\). Thus (1) is the fixed equation \(f=Tf\).

For \(\theta>0\), cap the output above at \(\theta\) and use only the finitely many Poisson points \(\xi_i\le2\theta\), taking the \(r\)-th score as \(+\infty\) if there are fewer than \(r\). On input laws supported in \([-\theta,\theta]\) this is a weakly continuous map to the same space: condition on the finite list of Poisson weights and use continuity of a capped finite order statistic as a function of its marks, then bounded convergence. The probability laws on the compact interval are a nonempty compact convex subset in the weak topology of measures, so Schauder–Tychonoff gives a fixed law \(X_\theta\). Let \(f_\theta\) be its survival; for every \(x<\theta\) it satisfies \(f_\theta(x)=P(If_\theta(x))\), since no omitted weight could give a score below such \(x\). For \(x\ge\theta\) it is zero.

Let \(a_r\in(0,\infty)\) be characterized by \(P(a_r)=1/2\), and \(m_\theta\) a median. For \(x<m_\theta\), \(f_\theta(x)\ge1/2\) and
\[
If_\theta(x)\ge (x+m_\theta)_+^q/(2q).
\tag{4}
\]
Since \(x<\theta\) here, \(If_\theta(x)\le a_r\); letting \(x\uparrow m_\theta\) uniformly bounds \(m_\theta\) above, even if it equals the cap. Hence for all sufficiently large \(\theta\), \(m_\theta<\theta\), and continuity of (3) for bounded marks gives \(If_\theta(m_\theta)=a_r\).

For \(x\ge0\) below the cap, (3) also yields \(If_\theta(x)\ge (2x)^q f_\theta(x)/q\). Consequently \(f_\theta(x)\to0\) as \(x\to\infty\) **uniformly in \(\theta\)**: if it were at least \(\varepsilon>0\), it would be at most \(P((2x)^q\varepsilon/q)\), which tends to zero; at or above the cap the survival is already zero. If a sequence of large caps had \(m_\theta\to-\infty\), then \(f_\theta(t-m_\theta)\to0\) at every \(t\ge0\) by this self-bound. By the median mark bound (4), applied via (3) at \(x=t-m_\theta\), below the cap this same integrand factor is at most \(P(t^q/(2q))\), and at/above the cap it is zero. The function \(t^{q-1}P(t^q/(2q))\) is integrable. Dominated convergence in \(If_\theta(m_\theta)\) contradicts the constant \(a_r>0\).

Thus \(|m_\theta|\le B\) for all large caps. The median mark bound in (3), now for all \(x<\theta\), gives for positive \(x\) the uniform upper bound \(P((x-B)_+^q/(2q))\) on \(f_\theta(x)\). Since \(1-P(u)\le u\), for \(x\ge0\),
\[
1-f_\theta(-x)\le \int_0^\infty t^{q-1} f_\theta(t+x)\,dt .
\]
These estimates imply \(\Pr(|X_\theta|>x)\le C e^{-c x^q}\) for \(x\ge0\), with constants independent of sufficiently large \(\theta\): after absorbing the polynomial in \(P\) and bounded arguments into constants, use \((t+x)^q\ge (t^q+x^q)/2\) in the integral. Take a weakly convergent subsequence and use uniform integrability of \((x+X_\theta)_+^q\) in (3). The fixed equation survives at continuity points of the limiting law, then everywhere by right continuity of survival and continuity of (3). This proves existence. The same tail bound, with law-dependent constants, holds for **any** proper uncapped solution, directly from a finite median, (3), and \(1-P(u)\le u\). In particular all moments are finite.

## 2. Uniqueness by power-tail shifts

For any uncapped fixed law and any bounded shift \(b\), (3) and the two-sided stretched-exponential tails give
\[
IF(x+b)=x^q/q+(b+\mathbb EX)x^{q-1}+O(x^{q-2}),\qquad x\to+\infty ,
\tag{5}
\]
where \(F=f\) is its survival (equivalently replace \(X\) in (3) by \(X+b\)). To justify the expansion even for \(0<q<1\), use the second-order Taylor bound \(C_q x^{q-2}|X+b|^2\) on \(|X+b|\le x/2\); on its complement the expected contribution of \((x+b+X)_+^q\), and of both Taylor terms, is smaller than every power of \(x^{-1}\). Thus there is no differentiation of the singular kernel at \(y=-x\).

The map \(T\) reverses order and exchanges shifts: \(T(F(\cdot+b))(x)=F(x-b)\) for a fixed \(F\). Every fixed survival is continuous and strictly decreasing: \(IF(x)\) is finite for all \(x\), so \(F(x)>0\); formula (3) now implies \(IF>0\) and strict increase, so also \(F<1\).

For a second fixed law \(Y\) with survival \(G\), take \(b>|\mathbb EX-\mathbb EY|\). From (5) and strict decrease of \(P\), for all sufficiently large positive \(x\),
\[
F(x+b)\le G(x)\le F(x-b).
\tag{6}
\]
For sufficiently negative \(x\), \(I\) only samples such positive arguments \(y>-x\), so applying \(T\) to the same inequalities yields (6) there too. Enlarging \(b\) if necessary gives (6) globally, since both \(G\) and \(1-G\) have strictly positive minima on the remaining compact interval.

Let \(b_0\ge0\) be the least global shift; it is attained by continuity. If \(b_0>0\), neither of the two bounds can be identical to \(G\) globally, since the indicated nonzero translate of a fixed law is sent by \(T\) to its opposite translate. Integrating the differences of the survival functions (all first moments finite) yields \(|\mathbb EX-\mathbb EY|<b_0\). Choose \(b<b_0\) still strictly larger than this mean difference; (6) holds for both tails with this smaller \(b\). In particular both inequalities at shift \(b_0\) are strictly separated for sufficiently large positive arguments. Because \(K(x,y)>0\) on the entire half-line \(y>-x\), applying \(T\) to the global inequalities makes both of them strict at **every** finite \(x\). On the interval not covered by the \(b\)-tail bounds there is a uniform positive gap by continuity; decrease \(b_0\) by a sufficiently small amount, remaining at least \(b\), to get (6) everywhere. Contradiction. Thus \(b_0=0\) and \(F=G\). By the tightness and subsequence argument in §1, every family of capped fixed laws converges weakly to this same law as the cap tends to infinity.

## 3. Two-copy contraction against a stationary derivative

Let \(f\) be the unique fixed survival and \(A=If\). The function \(A\) is locally absolutely continuous. For \(b>a\), (3), absolute continuity of \(s\mapsto s_+^q/q\) and Tonelli give
\[
A(b)-A(a)=\int_a^b \mathbb E K(t,X)\,dt .
\]
The right integral is finite because \(A(b)\) is finite. Consequently \(f=P(A)\) is locally absolutely continuous; the law has density \(g=-f'\), with \(\int g=1\), and the displayed equation proves
\[
g(x)=p(A(x))\,Ig(x)\quad\text{a.e.}
\tag{7}
\]
Here \(p(A(x))>0\) for every \(x\) and \(Ig(x)>0\) (possibly infinite only on a null set), since the fixed law has positive mass above every finite threshold. This is the key symmetric-kernel eigenfunction. The derivative is taken on the integrated power, so it remains valid when the kernel \(K\) itself is singular.

For a coupled pair of equal-marginal root values, let \(h(x)=\Pr(X>x,Y>x)\) and \(w=f-h\). Necessarily \(0\le w\le\min(f,1-f)\), and \(w\) is continuous because \(f\) is continuous. Share all Poisson edge lengths between the two copies and use independent coupled pairs of child marks at different children. At a given threshold \(x\), each copy has mean \(A=A(x)\) for the count of scores at most \(x\). The counts share a common \({\rm Pois}(A-s)\) term and have independent private \({\rm Pois}(s)\) terms, where \(s=Iw(x)\); these three terms follow by disjoint marked-Poisson thinning. In particular only the child **diagonal** deficit \(w\), not its off-diagonal values, enters this operation at equal output thresholds.

For \(0\le t\le A\), let \(N_1,N_2\) have this common/private decomposition with private mean \(t\), and define \(H_A(t)=\Pr(N_1<r,N_2<r)\). At \(t=0\) it is \(P(A)\) and at \(t=A\) it is \(P(A)^2\). For \(0<t<A\),
\[
-H_A'(t)=\Pr(N_1=N_2=r-1)<p(A).
\tag{8}
\]
Indeed the derivative in a Poisson mean of the expectation of a bounded test is the expected forward add-one difference (differentiate its absolutely convergent Poisson series). Increasing the private means and decreasing the common mean gives the difference operator \(\Delta_1+\Delta_2-(\Delta_1+\Delta_2+\Delta_1\Delta_2)=-\Delta_1\Delta_2\). Apply it to \(\mathbf 1_{N_1<r}\mathbf 1_{N_2<r}\). Strictness follows because \(N_1\) is marginally \({\rm Pois}(A)\) and the event \(N_1=r-1,N_2=r\) has positive probability (e.g. zero common term and these respective private counts). Continuity extends the integrated formula to the endpoints. Thus the transformed deficit \(D(w)(x)=P(A(x))-H_{A(x)}(Iw(x))\) is nondecreasing in \(w\), and
\[
0\le D(w)(x)\le p(A(x))\,Iw(x),
\quad\text{strict upper inequality whenever }Iw(x)>0.
\tag{9}
\]

Now any fixed deficit \(w=D(w)\) with \(w\le\min(f,1-f)\) must be zero. Indeed \(\min(P(a),1-P(a))/p(a)\) is bounded for \(a>0\): at zero its order is \(a\), at infinity \(P/p\to1\), and between these limits it is continuous. Hence \(\int w\,g/p(A)<\infty\). Symmetry and Tonelli with (7) give the exact identity
\[
\int g\,Iw=\int w\,Ig=\int w\,g/p(A).
\tag{10}
\]
If \(w\) is nonzero and continuous, it is positive on an interval. For an entire positive-length interval of sufficiently large \(x\) its \(Iw(x)>0\); there also \(g(x)>0\) a.e. Multiplying (9) for a fixed deficit by \(g/p(A)\) and integrating would make (10) strict, a contradiction. In particular any bivariate fixed law with the given marginals is diagonal: \(h=f\) means neither coordinate can straddle any rational threshold by itself.

## 4. From the two-copy diagonal to endogeny

The invariant tree can be constructed on the countable Ulam–Harris tree by taking independent stationary boundary marks at depth \(n\), using independent Poisson innovations at the preceding levels, and updating inwards. Consistency under restriction to a shallower depth follows from the fixed law and independence of the disjoint subtrees. Thus these laws define the invariant recursive tree process. Let \(\mathcal G_n\) contain the innovations strictly above depth \(n\). Conditionally on \(\mathcal G_n\), draw two independent copies of the root. Averaged over \(\mathcal G_n\), their diagonal deficit \(w_n\) is obtained from \(w_0=f(1-f)\) by \(n\) applications of \(D\). By (8), \(D\) is monotone in its nonnegative input. Since \(H_A(s)\ge H_A(A)=f^2\), \(w_1\le w_0\); hence \(w_n\downarrow w_\infty\). Dominated convergence for \(Iw_n\) (bounded by \(If\)) and continuity of \(H_A\) make this a fixed deficit. For the proof of (10) it suffices that a nonzero limit has positive mass on an interval: in fact \(w_\infty\) is continuous, because all two-copy diagonal survivals with these identical marginals have the common modulus \(|h(x)-h(y)|\le2|f(x)-f(y)|\). Thus \(w_\infty=0\).

In probabilistic terms, for \(U_n=\Pr(X_{\varnothing}>x\mid \mathcal G_n)\) one has \(\mathbb E U_n=f(x)\) and \(w_n(x)=\mathbb E[U_n(1-U_n)]\). Bounded martingale convergence makes the same conditional variance zero given all innovations. Each event \(\{X_{\varnothing}>x\}\) with rational \(x\) is therefore innovation-measurable after completion, and so is \(X_{\varnothing}\). The same holds at every vertex by countability and the same construction. This proves endogeny in the original sense.
