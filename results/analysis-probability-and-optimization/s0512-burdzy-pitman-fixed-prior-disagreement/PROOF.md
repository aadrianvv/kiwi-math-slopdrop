# Sharp probability of coherent disagreement at a prescribed prior

## 1. Question and answer

Let \(B\) be a \(\{0,1\}\)-valued random variable, and let \(X,Y\in[0,1]\) satisfy
\[
E(B\mid X)=X,\qquad E(B\mid Y)=Y,\qquad E B=\pi .
\]
These calibration equations are equivalent to \(X,Y\) being conditional probabilities of a common event given two information fields. No independence is assumed. Set \(p=\min(\pi,1-\pi)\) and let \(F_d(p)\) be the supremum of \(\Pr(|X-Y|\ge d)\), with prior \(\pi\).

**Theorem.** For \(1/2<d<1\), put
\[
e=1-d,\qquad S=\frac{2e}{1+e},\qquad P=\frac{d}{2-d}=1-S,\qquad
g(p)=1+\frac pd-\sqrt{1+\frac{p^2}{d^2}}.
\]
If \(d\ge 2/3\), then
\[
F_d(p)=
\begin{cases}g(p),&0\le p\le S,\\ S,&S\le p\le1/2.\end{cases}
\tag{1}
\]
If \(1/2<d<2/3\), put
\[
L=e-\sqrt{(3e-1)/2},\qquad p_0=\frac{2L(L+d)}{2L+d}.
\]
Then \(0<p_0<P<1/2\) and
\[
F_d(p)=
\begin{cases}
g(p),&0\le p\le p_0,\\
\displaystyle\frac{P-p}{P-p_0}g(p_0)+\frac{p-p_0}{P-p_0}S,&p_0\le p\le P,\\
S,&P\le p\le1/2.
\end{cases}
\tag{2}
\]
At the endpoints the answers are \(F_{1/2}(p)=2p\) and \(F_1(p)=0\). Every case is attained on a finite probability space. For \(p\) in the nonlinear range the attaining joint forecast law has only three forecast pairs.

**Exact source and scope.** This determines \(\epsilon(\delta,p)\) of Burdzy–Pitman with \(d=1-\delta\), including the range outside their stated (5.5): [published Problem 5.3, ECP 25 (2020), Paper 14, p. 10](https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2F20-ECP296#page=10); the [2019 arXiv v1, Problem 5.4, p. 11](https://arxiv.org/pdf/1903.07773v1#page=11) has different numbering. The previous unconstrained-prior optimum \(S\) for \(d>1/2\) is credited to [Burdzy–Pal](https://arxiv.org/abs/1912.00126), and the constant-prior interval by mixing their two reflected constructions is in Burdzy–Pitman (5.5). The [Cichomski–Osękowski multiple-agent theorem](https://arxiv.org/abs/2211.02446) likewise optimizes over the prior. [Cichomski–Petrov](https://arxiv.org/abs/2204.07219) solve the independent pair problem, a different restriction not imposed here. The [December 2026 Atashbar directed-graph preprint, §§1 and 10](https://hexagonmath.org/pdf/2612.03134v1) chooses priors jointly with information and optimizes an almost-sure directed gap, not the probability of a given gap at a prescribed prior. Focused exact-phrase and subject searches found no previous matching fixed-prior formula. This is not a claim about an independence constraint or more than two agents.

## 2. An explicit calibrated dual

By replacing \((B,X,Y)\) with \((1-B,1-X,1-Y)\), take \(\pi=p\le1/2\). Fix a parameter \(l\in[0,e]\), and define
\[
h=l+d,\quad M=l^2+h^2,\quad a=\frac{d+2l^2}{M},\quad c=\frac{2l^2}{M}.
\]
We prove
\[
\Pr(|X-Y|\ge d)\le ap+c(1-p)
\quad\text{whenever}\quad
a\ge\frac{2(1-c)e}{d}.
\tag{3}
\]
In particular \(c\le1\), and \(a\ge d>1/2\) since \(h\le1\) gives
\[
a\ge(d+2l^2)/(1+l^2)\ge d.
\]

Define the nonnegative nondecreasing function on the low interval by
\[
q_L(u)=\min\!\left(\frac c2,\ c-1+\frac{a(u+d)}{2(e-u)}\right)
\quad(0\le u<e),\qquad q_L(e)=c/2.
\]
Its nonnegativity follows from (3)'s hypothesis at \(u=0\). Set \(q(0)=0\) (even if \(q_L(0)>0\)); set \(q(x)=q_L(x)\) for \(0<x\le e\), \(q(x)=0\) for \(e<x<d\), and \(q(x)=c-1-q_L(x-d)\) for \(d\le x\le1\). This is unambiguous because \(e<d\). Write \(f(x)=q(x)/x\) for \(x>0\), \(f(0)=0\), and \(r(x)=(1-x)f(x)\).

For calibrated triples the following holds almost surely:
\[
1_{\{|X-Y|\ge d\}}
 \le aB+c(1-B)+(B-X)f(X)+(B-Y)f(Y).
\tag{4}
\]
To verify it, write \(x=\max(X,Y)\), \(y=\min(X,Y)\). When \(B=0\) and there is no discrepancy, it holds because every \(q\le c/2\). When \(B=0\) and \(x-y\ge d\), we have \(x\ge d\), \(y\le x-d\le e\), and \(q(y)\le q_L(x-d)\), so \(c-q(x)-q(y)\ge1\).

When \(B=1\), a zero forecast has probability zero and is ignored. For \(d\le x<1\), the high definition gives
\[
r(x)=\max\!\left((c/2-1)\frac{1-x}{x},-\frac a2\right).
\]
At \(x=1\) the same formula holds by continuity. Consequently \(r(x)\ge-a/2\) everywhere, verifying (4) without discrepancy. For discrepancy, if \(q_L(y)<c/2\), the uncapped expression equals
\[
q_L^{\rm uncapped}(0)+\frac{a y}{2e(e-y)}\ge\frac{a y}{2e(e-y)}.
\]
Thus \(r(y)\ge a/(2e^2)\) and
\[
a+r(x)+r(y)\ge a/2+a/(2e^2)\ge1
\]
because \(a\ge d>1/2\) and \(e<1/2\). In the capped case,
\[
\begin{aligned}
a+r(x)+r(y)-1
&\ge a+(c/2-1)\frac{1-y-d}{y+d}+\frac c2\frac{1-y}{y}-1\\
&=\frac{d+l^2/y-h^2/(y+d)}{M}
 =\frac{d(y-l)^2}{M\,y(y+d)}\ge0.
\end{aligned}
\]
The inequality in the first line uses \(x\ge y+d\) and the negative coefficient \(c/2-1\). This proves (4). Since \(q\) is bounded, \(E[|(B-X)f(X)|\mid X]=2X(1-X)|f(X)|\le2\|q\|_\infty\), including at \(X=0\); the corresponding expectation vanishes by calibration. The same holds for \(Y\). Taking expectations proves (3).

## 3. Optimality, flat portions, and endpoints

The condition in (3) is exactly
\[
2l^2-4el + d(1-2e)\ge0,
\tag{5}
\]
since \((1-c)M=h^2-l^2=d(2l+d)\). Its left side decreases on \([0,e]\) and at \(e\) equals \(1-3e\). It holds on all of \([0,e]\) when \(e\le1/3\), and precisely on \([0,L]\) otherwise. In the latter case \(L>0\) follows from \(e^2>(3e-1)/2\) for \(e<1/2\).

Let \(p_l=2lh/(l+h)\). This is strictly increasing in \(l\), from zero to \(S\). Choose the joint forecast distribution with mass \(p_l/(2h)\) at each of \((l,h),(h,l)\) and the remaining mass at \((l,l)\). Given an off-diagonal pair, \(B=1\) with probability \(h\), while \(B=0\) at \((l,l)\). Then \(E[B]=p_l\); the high forecast is calibrated, and at the low forecast the conditional average is
\[
\frac{p_l/2}{1-p_l/(2h)}=l.
\]
The disagreement probability is \(p_l/h\). For \(l\) satisfying (5), equality in the expected bound (3) follows from
\[
ap_l+c(1-p_l)=\frac{dp_l+2l^2}{M}=\frac{p_l}{h}.
\]
Solving for \(l\) gives \(l=(p_l-d+\sqrt{p_l^2+d^2})/2\) and \(p_l/h=g(p_l)\). This includes the trivial zero-prior case.

At \(l=e\) the off-diagonal construction always has prior \(S\) and disagreement \(S\), although we do not need its dual there when \(e>1/3\). Its reflection has prior \(P\) and the same disagreement probability. Since mixing calibrated triples preserves calibration (test against any bounded function of \(X\) or \(Y\)), all priors between \(P\) and \(S\) attain \(S\). The established unconstrained Burdzy–Pal bound \(S\) makes this exact. This finishes (1) and the flat part of (2).

When \(e>1/3\), use \(l=L\) in (3), where \(a=2(1-c)e/d\). At prior \(P\), this affine upper bound evaluates to
\[
aP+c(1-P)=S .
\]
Its slope \(a-c=d/M\) is positive; since \(g(p_0)<g(S)=S\) by strict monotonicity of \(g\) and \(p_0<S\), we have \(p_0<P\). Thus the upper line between \(p_0\) and \(P\) is attained by mixing the calibrated optimizers at those endpoints. This proves (2).

For \(d=1/2\), the upper bound (4) holds using instead \(a=2,c=0\), \(q(x)=-1_{\{x\ge1/2\}}\), \(f=q/x\) as above. When \(B=0\) any discrepancy has a forecast at least \(1/2\). When \(B=1\), every \(r(x)\ge-1\). A discrepant pair cannot have two forecasts below \(1/2\); if both are at least \(1/2\), the pair must be \((1/2,1)\) up to order, and then \(r(x)+r(y)=-1\). In all cases (4) follows. Equality with prior \(p=1/2\) is attained by \(X=B,\ Y=1/2\); mix with \((B,X,Y)=(0,0,0)\) to reach all \(p\le1/2\). For \(d=1\), the only discrepant pairs have a zero and a unit forecast, which force mutually exclusive values of \(B\); hence their measure is zero.