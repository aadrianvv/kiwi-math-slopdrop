# The only multiplicative scale for the total renewal lifetime

Research draft, separate from the natural-scale criterion. This resolves the existence-and-scale classification suggested by [Thorisson, §1, Problem 1.2](https://cms.dm.uba.ar/depto/public/Some%20Open%20Problems-preprint.pdf#page=2) for strictly positive i.i.d. renewal increments of infinite mean. The assumption below is convergence of the **total length only**, with no relative-age, individual recurrence-time, tail-regularity or normalizer-regularity hypothesis.

Let $S_n=S_0+\sum_{i=1}^n X_i$, where $S_0\ge0$ is finite almost surely and independent of the strictly positive i.i.d. $X_i$, with distribution $F$, tail $\overline F(x)=\Pr(X_i>x)$ and infinite mean. At time $t$ let $D_t=X_{n+1}$ on $S_n\le t<S_{n+1}$, and take $D_t=0$ for $t<S_0$; any other pre-delay convention has the same limiting results. Arithmetic laws are permitted and $t$ tends to infinity through the reals.

**Theorem.** For any deterministic function $\phi(t)>0$, the variables $D_t/\phi(t)$ have a proper nondegenerate weak limit if and only if, for some $0<\alpha<1$ and $0<c<\infty$,
\[
      \overline F\in {\rm RV}_{-\alpha}\quad\text{at infinity},
      \qquad \phi(t)/t\to c.
\]
The limit is the classical Dynkin–Lamperti total-length law divided by $c$. In particular this classification requires no monotonicity whatsoever of $\phi$. It is about multiplicative scaling, not arbitrary centering.

The forward implication from these two conditions to the limit, and identification of the law, are classical. [Dynkin 1955, pp. 247–250, Theorems 2–4](https://www.mathnet.ru/eng/im3572) normalizes the forward excess under additional regularity assumptions on the normalizer, and obtains the joint and total-length laws from the forward hypothesis. See the [original Russian text, p. 249](https://www.mathnet.ru/php/getFT.phtml?jrnid=im&option_lang=rus&paperid=3572&what=fullt#page=3). [Kevei's renewal-product converse](https://arxiv.org/abs/2611.37249) starts from convergence of the renewal function times the survival tail, not convergence of the normalized total lifetime. Here the issue is the reverse implication from the sum of the age and excess alone. Failure of a multiplicative scale for some examples is already a consequence of [Erickson 1970, §9, Theorem 6](https://doi.org/10.1090/S0002-9947-1970-0268976-9), not the intended novelty.

## 1. Basic identities and the linearly rescaled profiles

Write
\[
 \Phi(z)=1-\mathbb E e^{-zX_1},\qquad m(t)=\mathbb E\min(X_1,t),\qquad
 U(dx)=\sum_{n\ge0}\Pr(S_n\in dx),\qquad U(t)=U([0,t]).
\]
When $x\ge t$,
\[
             \Pr(D_t>x)=U(t)\overline F(x).                  \tag{1}
\]
Indeed any renewal at or before $t$ followed by such a jump is the last one at or before $t$. More generally, the joint law of the last renewal $y$ and crossing length $x$ on $\{t\ge S_0\}$ is $U(dy)F(dx)$ restricted to $y\le t<y+x$. Also
\[
 \int e^{-z y}U(dy)=\frac{\mathbb E e^{-zS_0}}{\Phi(z)},
 \qquad U(t)m(t)\le\frac{e t}{1-e^{-1}},                   \tag{2}
\]
by the geometric series and $1-e^{-v}\ge(1-e^{-1})\min(v,1)$ for $v\ge0$.

Assume from now on that $D_t/\phi(t)\Rightarrow Y$, where $Y$ is proper and nondegenerate. Thus $Y\ge0$ and $\Pr(Y>0)>0$; no exclusion of an atom at zero is assumed. Write $H(z)=\Pr(Y>z)$.

From any sequence $t_n\to\infty$ extract a subsequence such that the probability measures
\[
    M_n(dx)=\frac{(1-e^{-x})F(t_n\,dx)}{\Phi(1/t_n)}
\]
converge weakly on the compactified half-line $[0,\infty]$. Here $F(t_n\,dx)$ denotes the distribution of $X_1/t_n$. Write $b$ and $a$ for the limiting masses at zero and infinity respectively and $N(dx)$ for the limiting measure in $(0,\infty)$ divided by $1-e^{-x}$. Then $\int(1\wedge x)N(dx)<\infty$, and for every $q>0$,
\[
 \frac{\Phi(q/t_n)}{\Phi(1/t_n)}\to
 \Psi(q)=a+bq+\int_{(0,\infty)}(1-e^{-q x})N(dx).           \tag{3}
\]
Indeed the ratio integrand extends continuously at zero and infinity with values $q$ and $1$. Thus $\Psi(1)=1$ and $\min(1,q)\le\Psi(q)\le\max(1,q)$. The representation is unique: take $q\downarrow0$ for $a$, divide by $q$ and let $q\to\infty$ for $b$, and use uniqueness of Laplace transforms for the derivative of the remaining term.

The measures $Q_n(dy)=\Phi(1/t_n)U(t_n\,dy)$ converge vaguely on $[0,\infty)$ to a locally finite measure $Q$ with
\[
               \int e^{-q y} Q(dy)=1/\Psi(q),\qquad q>0.        \tag{4}
\]
This follows from (2) and (3): the transforms bound masses on every compact interval, and for testing against $e^{-q y}$ beyond $y=R$ the transform at $q/2$ bounds the error by $O_q(e^{-qR/2})$. Thus every vague limit has (4) and is unique. Write $Q(s)=Q([0,s])$. Zero belongs to the support of $Q$ since the transform in (4) is at least $1/q$ for $q\ge1$, whereas a positive gap at zero would give exponential decay. In particular $Q(s)>0$ for all $s>0$. Write $B(x)=N((x,\infty))$ for $x>0$. For every continuity point $s>0$ of $Q(s)$ and every continuity point $x>s$ of $B(x)$, (1) gives
\[
          \Pr(D_{t_n s}>t_n x)\longrightarrow Q(s)(a+B(x)).       \tag{5}
\]
The factor for the jump converges because $1/(1-e^{-z})$ is bounded on $[x,\infty]$ and has value one at infinity.

## 2. Rigidity of every profile without mass at infinity

Suppose for this section that $a=0$. We show that the only possibilities are
\[
       \Psi(q)=q \quad\text{or}\quad \Psi(q)=q^\alpha,\quad 0<\alpha<1.
                                                               \tag{6}
\]
Moreover the exponent in the second case is determined by the law of $Y$ alone. The argument does not assume $\phi(t)=O(t)$.

If $N=0$, (6) follows from $\Psi(1)=1$. Suppose $N\ne0$, and let $M=\sup\operatorname{supp} N\in(0,\infty]$. For each continuity point $0<s<M$ of $Q(s)$, the family $D_{t_n s}/t_n$ is tight by (5) and $B(x)\to0$ as $x\to\infty$. It has a positive lower bound on the probability of exceeding some fixed positive threshold, by taking $s<x<M$ in (5) at a continuity point. Consequently $\phi(t_n s)/t_n$ can neither tend to zero nor to infinity along a subsequence: the first would force the scaled lifetimes to tend to zero by tightness of $D_{t_n s}/\phi(t_n s)$, and the second contradicts tightness of $D_{t_n s}/t_n$ since $\Pr(Y>0)>0$. Choose any finite positive subsequential limit $\lambda_s$ of that scale. Then $D_{t_n s}/t_n\Rightarrow\lambda_sY$ on that further subsequence, and
\[
                   H(x/\lambda_s)=Q(s)B(x)\qquad(x>s).           \tag{7}
\]
This follows at common continuity points from (5), and elsewhere by right continuity. The choice may use a different further subsequence for each $s$: only identities between the same $H,Q,B$ will be compared.

### A possible gap at the bottom of the jump law

Suppose $b=0$ and $\ell=\inf\operatorname{supp}N>0$. Then $\rho=N((0,\infty))$ is positive and finite. For the probability law $J=N/\rho$, (4) gives
\[
                   Q=\rho^{-1}\sum_{j\ge0}J^{*j},
\]
where $J^{*0}$ is the unit atom at zero. For $0<s_0<\ell$, (7) shows that $\lambda_{s_0}Y$ has law $J$: the tail is that of $J$ for $x>s_0$ and equals one on $(s_0,\ell)$. In particular $M>\ell$, since $Y$ is nondegenerate.

Choose a continuity point $s_1$ of $Q$ strictly between $\ell$ and $\min(2\ell,M)$. Then $Q(s_1)>Q(s_0)$ since $J((0,s_1])>0$. Comparing (7) at some $x\in(s_1,M)$ gives $\lambda_{s_1}>\lambda_{s_0}$ by monotonicity of $H$. The lower edge of $\lambda_{s_1}Y$ is therefore strictly greater than $\ell$. This is impossible. Indeed, choose an open interval $I$ centered at $\ell$ so small that $\sup I<s_1<2\inf I$, $\inf I>0$, and $\sup I$ is below that proposed lower edge. The event that a renewal and its next jump have both scaled coordinates in $I$ necessarily straddles $s_1$, and has probability
\[
             Q_n(I)\,\frac{F(t_n I)}{\Phi(1/t_n)} .
\]
Its lower limit is at least $Q(I)N(I)>0$ by vague convergence on these open intervals and the renewal expansion. This contradicts weak convergence along the subsequence defining $\lambda_{s_1}$, even for the closed interval $\overline I$.

### Arbitrarily small, nearly equal potential masses

In the remaining cases we claim that there exist continuity points $0<r_i<s_i<M$ of $Q$, with $s_i\to0$, such that
\[
              \beta_i=Q(s_i)/Q(r_i)>1,\qquad \beta_i\to1.          \tag{8}
\]
Two elementary transform identities will be useful. From (3)–(4) at $a=0$ and uniqueness of Laplace transforms,
\[
 b Q(dy)+\left(\int_{[0,y)} B(y-v)Q(dv)\right)dy=dy,\qquad
 y Q(dy)=Q*Q*\big(b\delta_0+x N(dx)\big)(dy).                    \tag{9}
\]
The first uses $\int_0^\infty e^{-q x} B(x)dx=(\Psi(q)-bq)/q$, and the second follows by differentiating (4). The positive measures have finite Laplace transforms at every positive parameter, so convolution and differentiation are justified.

If $b>0$, $Q(dy)\le dy/b$ by (9). It is atomless and $Q(s)>0$ for every $s>0$, so (8) follows by continuity and $Q(0)=0$. If $b=0$, the remaining case has $\inf\operatorname{supp}N=0$. Every point $x>0$ of that support and every $v$ in the support of $Q$ give $v+x$ in the support of $Q$: in the second identity of (9) use $v,0,x$ in the three factors. Hence the support contains all integer multiples of arbitrarily small positive numbers, and equals $[0,\infty)$. Consequently $Q(s)$ is strictly increasing. At a sequence of continuity points $s_i\downarrow0$, choose continuity points $r_i$ sufficiently close to $s_i$ from below to obtain (8). This also handles a purely atomic measure with dense support.

### Exact tail scaling and loss of drift

Comparing (7) at $r_i,s_i$ and $s_i<x<M$ yields $d_i=\lambda_{s_i}/\lambda_{r_i}>1$. Evaluating at $x$ for $r_i$ and at $d_i x$ for $s_i$ gives
\[
                    B(d_i x)=B(x)/\beta_i\qquad(x>s_i).          \tag{10}
\]
Thus $M=\infty$ by iteration, and $B(x)$ is finite and positive for every $x>0$. Also $d_i\to1$: if $d_i\ge1+\varepsilon$ along a subsequence, fix $x>0$ and choose an integer $j$ with $B((1+\varepsilon)^j x)<B(x)$. Then $B(d_i^j x)\le B((1+\varepsilon)^j x)$ contradicts (10) and $\beta_i\to1$.

For any fixed $0<x<y$, take the floor and ceiling of $\log(y/x)/\log d_i$ in the iterates of (10). Monotonicity gives, for large $i$,
\[
 \left|\log\frac{B(x)}{B(y)}
      -\frac{\log\beta_i}{\log d_i}\log\frac{y}{x}\right|\le\log\beta_i .
\]
Choosing one strict drop of $B$ proves convergence of the ratio of logs to an $\alpha>0$; applying the same relation to every $x<y$ gives $B(x)=C x^{-\alpha}$ on the entire positive half-line. The integrability of $1\wedge x$ against $N$ implies $\alpha<1$. By (7), $H(z)$ is exactly a positive constant times $z^{-\alpha}$ for all sufficiently large $z$, hence $\alpha$ depends only on the limiting law of $Y$.

It remains to exclude $b>0$. For fixed $s>0$ and along the subsequence defining $\lambda_s$, the restriction of the law of $\lambda_sY$ to $(0,\infty)$ is the length-coordinate projection of
\[
                 \mathbf1_{\{0\le v\le s<v+x\}} Q(dv)N(dx).      \tag{11}
\]
To see this, test against a continuous function of $x$ supported on a compact subset of $(0,\infty)$. The joint crossing identity preceding (2) applies to $Q_n(dv)F(t_n\,dx)/\Phi(1/t_n)$ on this rectangle. The factors converge vaguely, and the boundaries $v=s$ and $v+x=s$ have product measure zero since $Q(dv)\le dv/b$. This proves (11) without asserting that a possible atom at zero is absent. But (11) gives
\[
       0<\Pr(Y>0)=\int_{[0,s)}B(s-v)Q(dv)
           \le\frac{C}{b(1-\alpha)}s^{1-\alpha}.
\]
Taking $s\downarrow0$ is impossible. Thus $b=0$, and (3) with $\Psi(1)=1$ gives $\Psi(q)=q^\alpha$ as claimed.

## 3. No superlinear subsequence of scales

If $\phi(t)/t$ is not eventually bounded, choose $v_n\to\infty$ with $w_n=\phi(v_n)$ and $w_n/v_n\to\infty$. For every $q>0$,
\[
 U(v_n)\Phi(q/w_n)
 =\int_0^\infty q e^{-qx}U(v_n)\overline F(w_nx)\,dx
 \longrightarrow \mathbb E(1-e^{-qY}).
\]
Indeed the integral up to $v_n/w_n$ is $O_q(v_n/w_n)$ by (2). Above that point use (1), then bounded convergence at the continuity points of $H$ under the integrable exponential weight.

The right side is positive at $q=1$, so taking ratios gives a profile (3) along the **new** sequence $t_n=w_n$, with
\[
               \Psi(q)=\frac{\mathbb E(1-e^{-qY})}
                              {\mathbb E(1-e^{-Y})}.
\]
It has $a=0$ by properness of $Y$, but it is bounded as $q\to\infty$, contradicting (6). This step permits atoms at zero and does not require any relation between $\phi(w_n)$ and $\phi(v_n)$. Hence $\phi(t)=O(t)$.

## 4. All profiles, not just one

The bound just proved makes $D_t/t$ tight at infinity. For **any** profile (3), choose a continuity point $s>0$ of $Q$ and let continuity points $x>s$ tend to infinity in (5). Tightness implies $Q(s)a=0$, so $a=0$. By §2 every profile therefore equals $q$ or $q^\alpha$ with at most one possible exponent $\alpha\in(0,1)$, determined by $Y$.

These two possibilities cannot both occur. The function $t\mapsto\Phi(2/t)/\Phi(1/t)$ is continuous and bounded. Its cluster set as $t\to\infty$ is connected by the intermediate value theorem. Every cluster value extends along a further subsequence to a profile by (3), so the cluster set is contained in $\{2,2^\alpha\}$ or a singleton. It must be a singleton, and the value distinguishes all candidate profiles. Compactness now gives a full ratio limit for every $q>0$, i.e. $\Phi$ is regularly varying at zero.

The index-one possibility is excluded by the slowly varying integrated-tail endpoint theorem in [the relative-age proof, §4](PROOF.md): $m(D_t)/m(t)$ tends to a continuous uniform law, precluding a proper nondegenerate multiplicative limit. To recall the obstruction, any fixed positive band $(x,y]$ after dividing by $\phi(t)$ either has bounded scale along a subsequence, when $D_t\to\infty$ rules it out, or has $\phi(t)\to\infty$. In the latter case the transformed endpoints $m(x\phi(t))/m(t)$ and $m(y\phi(t))/m(t)$ have ratio tending to one; if the lower endpoint tends to infinity tightness rules out the band, and if it stays bounded the interval shrinks to zero length. Passing to subsequences covers all cases. A proper nondegenerate $Y\ge0$ has positive mass on some such continuity band.

Thus $0<\alpha<1$. Karamata and the monotone density theorem give $\overline F\in{\rm RV}_{-\alpha}$. The classical scaled total lifetime $D_t/t$ then converges to a finite strictly positive nondegenerate law, also proved directly by the compact-exhaustion argument in [the relative-age proof, §3](PROOF.md). Every subsequential scale limit of $\phi(t)/t$ must be finite positive, and two different ones would give different dilates of this same proper positive law for $Y$. Therefore $\phi(t)/t\to c\in(0,\infty)$, completing the proof. $\square$
