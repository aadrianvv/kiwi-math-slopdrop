# An exact recurrence criterion for the Csáki–Földes anisotropic walk

Research manuscript, 17 December 2026; independently proof-checked against the cited model and conjectures. This answers Question 1 of [Csáki and Földes, *Some Open Questions About the Anisotropic Random Walks*, Entropy 26 (2024), 1082](https://doi.org/10.3390/e26121082). It also disproves Conjecture 1.1 in the authors' earlier joint paper with Révész, [*Some results and problems for anisotropic random walks on the plane*, §1.2](https://www.math.csi.cuny.edu/~foldes/pdf/88.pdf#page=4), where the proposed converse is explicit.

## 1. Statement

At \((x,j)\in\mathbb Z^2\), the walk steps to each vertical neighbor with probability \(p_j\), and to each horizontal neighbor with probability \(1/2-p_j\). Suppose just \(0<p_j\le1/2\). In particular we allow both missing horizontal rows and arbitrarily small positive vertical probabilities. If every \(p_j=1/2\), the walk is the recurrent one-dimensional walk in its starting column; otherwise it is irreducible.

Put \(B(r)=\sum_{|j|\le r}p_j^{-1}\). Then the walk is recurrent if and only if
\[
 \boxed{\displaystyle \sum_{r=1}^{\infty}\frac{1}{\sqrt{r\,B(r)}}=\infty.}
 \tag{1}
\]
Equivalently, put \(a_j=(2p_j)^{-1}-1\ge0\), \(A(r)=\sum_{|j|\le r}a_j\). When some \(a_j>0\), one can replace \(B(r)\) by \(A(r)\) in (1), starting the latter sum at any \(r\) large enough that \(A(r)>0\). There is no convention that an initial zero summand denominator by itself gives divergence.

For example, set
\[
 p_j=\frac{1}{2(1+(\log(e+|j|))^\alpha)},\quad\alpha>0 .
\]
Then both \(B(r)\) and \(A(r)\) are comparable to \(r(\log(e+r))^\alpha\): the upper bound is immediate and the lower bound takes the last half of the positive rows. Thus the walk is recurrent for \(\alpha\le2\) and transient for \(\alpha>2\). For each \(1<\alpha\le2\) the older sufficient series \(\sum_r B(r)^{-1}\) converges while the walk is recurrent, contrary to the proposed converse. Conversely, any fixed positive power growth \(B(r)\gtrsim r^{1+\epsilon}\) implies transience without a regular variation remainder. The earlier sufficient condition is recovered because \(B(r)\ge 2(2r+1)\).

## 2. Electrical strip Fourier decomposition

The reversible weight at \((x,j)\) is \(p_j^{-1}\); conductances are one on all vertical edges and \(a_j\) on each horizontal edge in row \(j\). Let \(R_\infty\) be the wired resistance from the origin to infinity. The elementary capacity characterization is
\[
 R_\infty=\sup_{f\in c_{00}(\mathbb Z^2),\,f\ne0}
 \frac{|f(0,0)|^2}{\sum_{\{z,z'\}}c_{zz'}|f(z)-f(z')|^2},
 \tag{2}
\]
where the denominator sums each undirected edge once and zero denominators can be discarded. This is the finite box Dirichlet principle followed by exhaustion. In a box the minimizer \(f(0)=1\), \(f=0\) outside, is the corresponding hitting probability and its energy is \((1/p_0)\) times the probability of exiting before the first return. Consequently \(R_\infty=\infty\) precisely in the recurrent case. Complex \(f\) is allowed since after a constant phase adjustment the real part has the same numerator and no larger energy.

For an integer \(H\ge1\), restrict the supremum to support in the strip \(\mathbb Z\times[-H,H]\), with Dirichlet killing past the top and bottom rows. The strip conductance Laplacian on counting-measure \(\ell^2\) is bounded (there are only finitely many row weights) and bounded below by the positive smallest eigenvalue of the vertical Dirichlet Laplacian. Thus its inverse exists, and its origin diagonal is the strip supremum in (2): complete the energy Hilbert space by compactly supported functions and apply Cauchy–Schwarz to the inverse applied to the origin delta. Partial Fourier transform in \(x\), with normalized circle measure \(d\theta/(2\pi)\), decomposes the strip operator into \(2H+1\) dimensional fibers
\[
 L_{H,\theta}=-\Delta_{\rm vert}^{[-H,H]}+\lambda(\theta)\operatorname{diag}(a_j),\qquad
 \lambda(\theta)=|1-e^{i\theta}|^2=2(1-\cos\theta).
\]
Indeed, the horizontal edge energy multiplier is exactly \(\lambda(\theta)\); the transformed origin delta is the constant vertical-coordinate vector \(\delta_0\) (one at row zero and zero elsewhere). The strip supremum is therefore \((2\pi)^{-1}\int_{-\pi}^\pi\langle\delta_0,L_{H,\theta}^{-1}\delta_0\rangle\,d\theta\).

By the same finite-dimensional variational identity in a fiber, its diagonal is the reciprocal of the minimum energy of \(v\) with \(v_0=1\), \(v\) zero outside \([-H,H]\). As \(H\) grows, admissible supports increase in both variational problems. Every compact support in (2) eventually lies in a strip; likewise every compact vertical support lies in a fiber interval. Monotone convergence gives the identity, including infinite values,
\[
 R_\infty=\frac1{2\pi}\int_{-\pi}^{\pi}\frac{d\theta}{\mathcal C(\lambda(\theta))},
 \quad
 \mathcal C(\lambda)=\inf_{\substack{v\in c_{00}(\mathbb Z)\\v_0=1}}
 \left[\sum_j |v_{j+1}-v_j|^2+\lambda\sum_j a_j|v_j|^2\right].
 \tag{3}
\]
In particular there is no unbounded-coefficient Fourier domain issue.

## 3. Universal fiber comparison and layer cake

Suppose \(A\) is not identically zero, so \(rA(r)\to\infty\). For \(\lambda>0\), write
\[
 R(\lambda)=\min\{r\in\mathbb N,\ r\ge1:\lambda r A(r)\ge1\}.
\]
For any admissible \(v\), if its gradient energy is at least \(1/(4R)\) the full energy is at least \(1/(4R)\). Otherwise for every \(-R\le j\le R\), Cauchy–Schwarz along the \(|j|\) vertical edges from 0 gives \(|v_j-1|<1/2\). Both halves are included; therefore the potential energy is at least \(\lambda A(R)/4\ge1/(4R)\). This proves \(\mathcal C(\lambda)\ge1/(4R)\).

For \(R\ge2\), set \(r=R-1\) and take \(v_j=(1-|j|/r)_+\). Its gradient energy is exactly \(2/r\) and its potential energy at most \(\lambda A(r)<1/r\) by minimality of \(R\). Thus \(\mathcal C(\lambda)\le3/(R-1)\le6/R\). In particular arbitrary-size jumps of \(A\) at the threshold cost at most the one integer step. For small positive \(|\theta|\), \(R(\lambda(\theta))\ge2\) since \(A(1)\) is finite. Away from zero, the lower capacity bound and monotonicity of \(R(\lambda)\) give a bounded integrand in (3). So recurrence is equivalent to divergence of \(\int_0^{\theta_0}R(\lambda(\theta))\,d\theta\) for any fixed sufficiently small \(\theta_0>0\).

By Tonelli for the positive integer \(R\), the integral equals \(\sum_{r\ge0}|\{0<\theta<\theta_0:R(\lambda(\theta))>r\}|\). For \(r\ge1\) this event is exactly \(\lambda(\theta)rA(r)<1\), by the nondecreasing threshold expression. The \(r=0\) term and the finitely many possible \(A(r)=0\) terms are bounded by \(\theta_0\). For all sufficiently large \(r\), the length is comparable to \(1/\sqrt{rA(r)}\) because \(rA(r)\to\infty\) and \(\lambda(\theta)\asymp\theta^2\) on that fixed interval. This proves the asserted test using \(A\).

To replace \(A\) by \(B\), use \(B(r)=2A(r)+2(2r+1)\). If \(A(r)\ge r\) eventually, the summands are comparable. Otherwise there are arbitrarily large integers \(r\) with \(A(r)<r\). Choose a subsequence for which \([\lceil r/2\rceil,r]\) are disjoint. For \(s\) in each such interval, \(B(s)\le 2r+2(2r+1)\); each interval contributes an absolute positive lower bound to the \(B\)-series. Both series therefore diverge (the \(A\)-series is at least a constant times the \(B\)-series). If all \(a_j=0\), then \(B(r)=2(2r+1)\), and (1) gives recurrence as it should.

## 4. Scope and priority

The 2024 source's equation (1) and Question 1 allow every positive \(p_j\le1/2\) with a nontrivial horizontal row; its Theorems 2 and 3 give, respectively, a Nash–Williams sufficient condition and the power-growth sufficient transience regime with a power remainder. The explicit earlier Conjecture 1.1 is the converse to the former. The logarithmic counterexample satisfies the model exactly, and the all-profile test resolves the question even in nonregular or highly spiked environments.

J. Brémont's [*On planar random walks in environments invariant by horizontal translations* (2016)](https://www.math-mprf.org/journal/articles/id1425/) is a broader directional model in other respects, but its §1.1 [explicit hypothesis](https://perso.math.u-pem.fr/bremont.julien/julien_fichiers/Fichiers/mamith.pdf#page=1) imposes \(\delta\le p_n\le1-\delta\) in its horizontal-probability notation, excluding the degenerate rates here. His [*Markov chains in a stratified environment* (2017)](https://doi.org/10.30757/ALEA.v14-36) Hypothesis 1.1 imposes uniform positive lower bounds on all three directional transition probabilities; the same applies in [the later quasi-periodic paper](https://arxiv.org/abs/2007.01573). Their general flux/continued-fraction recurrence criteria are important predecessors, not a resolution of the unbounded row conductances in this theorem. The 2017 centered case, Proposition 2.5(2), has an analogous cumulative-mass square-root structure under uniform ellipticity and should be read as a close methodological precursor, not overlooked. The present proof instead uses positivity of the real Fourier fiber potential and a two-sided discrete capacity estimate without ellipticity. Targeted exact-question searches and quoted-title code searches of Kiwi and Solved Conjectures located no all-profile prior. This is not a claim about directed horizontal drifts or about local limit theorems.