# Full-support fixed laws of the Aldous–Feng two-sample maps on the circle

Let \(\mathbb T=\mathbb R/\mathbb Z\) have distance \(d(x,y)=\min_{h\in\mathbb Z}|x-y-h|\). Given an input probability law \(\mu\), from state \(x\) sample two independent candidates from \(\mu\), move to the nearer (rule \(j=1\)) or farther (rule \(j=2\)), and break a tie by choosing uniformly between the two indices. Let \(\pi_{j,2}(\mu)\) be the unique stationary law of this chain.

**Theorem.** For every Borel probability \(\mu\) of full support on \(\mathbb T\), the following are equivalent:
\[
 \pi_{1,2}(\mu)=\mu,\qquad \pi_{2,2}(\mu)=\mu,\qquad
 (x\mapsto x+1/2)_*\mu=\mu.
\]
The half-turn symmetry implies both fixed-point equations without any support assumption. There are no density, atomlessness or regularity assumptions.

This answers the full-support fixed-point classification on \(S=\mathbb T\) for \(k=2\), a case of the general fixed-point question posed in [Aldous's 2022 talk, slide “First minor observations”](https://www.stat.berkeley.edu/~aldous/Talks/Bristol_2022.pdf#page=31) and [Aldous–Feng, ALEA 21 (2024), p. 1408 item (d)](https://alea.impa.br/articles/v21/21-53.pdf#page=2). Theorem 4.1 of that paper proves equality of the two fixed-point sets for every compact metric space, and its Theorem 5.1 classifies the interval; neither gives the circle classification. [Aldous–Cruz–Feng, §8](https://arxiv.org/pdf/2403.18153#page=24) discusses the circle, Haar measure and equally spaced configurations, and its displayed Monte Carlo example is \(k=4\). The separate [four-point counterexample to Conjecture 5](https://github.com/DannyExperiments/four-point-markov-counterexample) concerns generic iteration on a finite metric with distinct distances, not the circle classification here.

## 1. Reduction to a Haar integral

Let \(X,Z\) be independent with law \(\mu\). For a deterministic candidate \(y\), put
\[
 q_\mu(y)=\frac12\mathbb E\,\operatorname{sgn}\big(d(X,Z)-d(X,y)\big),
 \qquad \operatorname{sgn}(0)=0.
\]
This is the probability that \(y\) wins against \(Z\) in the nearest rule with a fair coin at a tie, minus \(1/2\). If the current point and both candidate points have law \(\mu\) independently, then the nearer candidate's law is
\[
 (1+2q_\mu(y))\,\mu(dy)
\]
and the farther one's law is \((1-2q_\mu(y))\,\mu(dy)\), by symmetry of the two candidate indices. This includes ties from repeated candidate points. Consequently \(\mu\) is stationary for either rule precisely when \(q_\mu=0\) \(\mu\)-almost everywhere. The uniqueness of the stationary law is [Aldous–Feng, Theorem 2.1](https://alea.impa.br/articles/v21/21-53.pdf#page=3), so stationarity here is exactly the fixed-point condition.

Write \(m\) for Haar probability on the circle. For each \(x,z\), the level set of \(y\mapsto d(x,y)\) at \(d(x,z)\) has at most two points. Fubini thus says that for \(m\)-almost every \(y\) the integrand defining \(q_\mu(y)\) is nonzero before applying the sign for \(\mu\otimes\mu\)-almost every \((x,z)\). At each such \(y\), dominated convergence proves that \(q_\mu\) is continuous at \(y\). Full support of \(\mu\), together with \(q_\mu=0\) \(\mu\)-almost everywhere, makes its zero set dense. Hence \(q_\mu=0\) at all these continuity points, and in particular
\[
 \int q_\mu\,dm=0.
\]

## 2. The cut identity

For fixed \(x,z\) and \(Y\sim m\), the distance \(d(x,Y)\) is uniform on \([0,1/2]\). Its probability of being smaller than \(d(x,z)\) is \(2d(x,z)\), and a tie has probability zero (also at the endpoints). Consequently
\[
 \int_{\mathbb T}q_\mu(y)\,dm(y)=2\iint d(x,z)\,\mu(dx)\mu(dz)-\frac12.
 \tag{1}
\]
Let \(I_t=(t-1/2,t)\) modulo one and \(a(t)=\mu(I_t)\). For any \(x,z\), the set of \(t\) for which exactly one of \(x,z\) lies in \(I_t\) is the symmetric difference of two moving half-circles, and has Haar measure \(2d(x,z)\). Thus
\[
 d(x,z)=\frac12\int_{\mathbb T}
   |\mathbf 1_{I_t}(x)-\mathbf 1_{I_t}(z)|\,dm(t).
\]
Taking two independent points of law \(\mu\), their distance's mean equals \(\int a(t)(1-a(t))\,dm(t)\). Combining this with (1) gives, for every \(\mu\), the exact identity
\[
 \boxed{\displaystyle
 \int_{\mathbb T}q_\mu\,dm=-2\int_{\mathbb T}(a(t)-1/2)^2\,dm(t).}
 \tag{2}
\]
In the stationary full-support case we conclude \(a=1/2\) \(m\)-almost everywhere. For completeness this implies half-turn symmetry even with atoms. For any smooth periodic test \(\varphi\), Fubini gives
\[
 \int_{\mathbb T} a(t)\varphi'(t)\,dm(t)
   =\int_{\mathbb T}\left(\int_{x}^{x+1/2}\varphi'(t)\,dt\right)\mu(dx)
   =\int_{\mathbb T}(\varphi(x+1/2)-\varphi(x))\,\mu(dx).
\]
The left-hand side is zero. Smooth tests determine measures, giving the claimed equality with the half-turn image.

Conversely, when \(\mu\) is half-turn invariant, changing \(X\) to \(X+1/2\) preserves the law of \((X,Z)\). Since \(d(X+1/2,w)=1/2-d(X,w)\) for all \(w\), the integrand defining \(q_\mu(y)\) changes sign. Thus \(q_\mu(y)=0\) for every \(y\), proving both stationary equations. This finishes the proof.

## 3. Exact scope and example

The same conclusion holds for the chordal metric on the geometric circle, because chordal distance is a strictly increasing function of \(d\); all candidate comparisons including ties are identical. Identity (2) is the geodesic-normalized statement.

In particular the nonuniform smooth positive density \(1+\epsilon\cos(4\pi t)\), \(0<|\epsilon|<1\), is a fixed law for both rules. Its largest finite rotational symmetry has order two. Thus if the informal convergence-to-equally-spaced-atoms suggestion in Part II §8.1 is taken for \(k=2\) and arbitrary such nonuniform symmetric starting laws, that formulation is false: these iterates are constant and nonatomic. This is not a statement about \(k=4\), which supplies the simulations there, or about generic perturbations.

No classification of fixed laws of proper support is claimed; for instance, a uniform distribution on two nonantipodal points is also fixed by both rules. No general \(k>2\) or dynamical-convergence result is claimed.
