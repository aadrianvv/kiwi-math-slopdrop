# A singular continuous spectral probability with support the whole unit interval

[Kolountzakis–Lai, arXiv:2507.00581, Conjecture 1](https://arxiv.org/pdf/2507.00581#page=5) proposes a distributional support restriction for the spectrum of a tight-frame measure. In [§6.4, Proposition 4](https://arxiv.org/pdf/2507.00581#page=26) they deduce, conditionally, that no singular spectral measure can have support of positive Lebesgue measure. The singular construction also answers the singular continuous case of [Lai’s 2025 unit-interval question](https://ictfb2025.github.io/Non-spectrality%20of%20unions%20of%20line%20segments%20and%20some%20piecewise%20smooth%20curves.pdf#page=22), which asks whether every spectral probability with support exactly $[0,1]$ is Lebesgue measure. The following counterexample is one-dimensional and uses an orthonormal basis. In particular it does not depend on whether one includes boundary points of a difference set in the conjectured exclusion.

**Theorem.** Let
\[
 \Lambda=\left\{\sum_{j=0}^{n-1}a_j4^j:\ n\ge1,\ a_j\in\{0,1\}\right\}.
\]
There is a singular continuous Borel probability $\mu$ on $\mathbb R$ with $\operatorname{supp}\mu=[0,1]$ for which $(e_\lambda)_{\lambda\in\Lambda}$ is an orthonormal basis of $L^2(\mu)$, writing $e_\lambda(x)=\exp(2\pi i\lambda x)$. Moreover $\operatorname{supp}\widehat{\delta_\Lambda}=\mathbb R$ for the counting measure $\delta_\Lambda$.

## 1. Rare digits with full finite support

Work on a product probability space of independent fair bits $y_i$, $i\ge1$. Choose pairwise disjoint infinite sets $I_i\subset\{i+1,i+2,\ldots\}$, for example the positive integers of exact 2-adic valuation $i$. For each $i$ take a bit $\eta_i$ measurable in $(y_j)_{j\in I_i}$ satisfying
\[
 \mathbb P(\eta_i=1)\le 2^{-i},\qquad
 0<\mathbb P(\eta_i=1\mid C)<1
\]
on every nonempty finite cylinder $C$ in these private bits.

For existence, enumerate those cylinders $C_1,C_2,\dots$ on the private Cantor space. At step $k$ choose disjoint positive-measure compact nowhere-dense sets $A_k,B_k$ inside $C_k$ and disjoint from all previously chosen sets, with $\mathbb P(A_k)\le 2^{-i-k}$. Indeed the remaining open set contains two disjoint sufficiently small cylinders. Inside either one, delete an open dense relative subset of measure less than half the cylinder's measure by taking one sufficiently small subcylinder from each basic relative open set with summable budgets. The compact remainder works. Take $\eta_i=1$ on $\bigcup_k A_k$ and $0$ elsewhere. The sets $B_k$ witness positive conditional probability for the other status.

Define
\[
 X=\sum_{i\ge1}(2y_i+\eta_i)4^{-i},\qquad \mu=\operatorname{law}(X).
\]
Any prescribed finite base-four digit word occurs with positive probability: first prescribe the corresponding $y_1,\dots,y_n$; conditional on them the first $n$ private events remain independent, each with positive probability for either prescribed value. Thus $\operatorname{supp}\mu=[0,1]$. Almost surely the digit representation is unambiguous: eventually all zero or eventually all three would require the fair $y_i$ eventually constant. In particular $X$ recovers $y_i$ from the high bit of each digit, and $\mu$ is non-atomic. By the first Borel–Cantelli lemma only finitely many $\eta_i$ are one almost surely. The resulting set of numbers with all sufficiently late digits in $\{0,2\}$ is a countable union of null sets, since after any fixed prefix $k$ additional such digits reduce Lebesgue measure by $2^{-k}$. Hence $\mu$ is singular.

## 2. Orthogonality and the finite truncations

For distinct $\lambda,\lambda'\in\Lambda$ write $\lambda-\lambda'=4^{i-1}q$ with $q$ odd, using the first differing frequency digit. In $e_{\lambda-\lambda'}(X)$ all terms before digit $i$ give integer phases even though they may depend on $y_i$. The remaining product is $(-1)^{y_i}$ times a function of the strictly later bits. Its expectation vanishes. This proves orthonormality, equally for $X^{(N)}$ obtained by putting $\eta_i=0$ for $i>N$.

The standard unperturbed variable $\sum_{i\ge1}2y_i4^{-i}$ has spectrum $\Lambda$ by [Jorgensen–Pedersen, Theorem 3.4 and Remark 3.8](https://arxiv.org/pdf/funct-an/9709007#page=7). Its coding recovers the fair bits almost surely, so the exponentials are complete on the underlying bit space. Here is the exact induction for a perturbed first digit. Suppose a tail variable $Z$ gives a basis $(e_\lambda(Z))_{\lambda\in\Lambda}$ on the full $L^2$ of the tail bits. With $y$ the preceding independent bit and $\eta$ any tail-measurable bit, put
\[
 Z'=(2y+\eta+Z)/4 .
\]
Since $\Lambda=4\Lambda\sqcup(1+4\Lambda)$, the exponentials in the first block are exactly $e_\lambda(Z)$, and those in the second are
\[
 (-1)^y e_1((\eta+Z)/4)e_\lambda(Z).
\]
The extra tail multiplier has modulus one, so these blocks give bases of the tail space and its product with $(-1)^y$. Those two spaces are orthogonal and exhaust the enlarged bit space. Starting beyond $N$ and stepping backwards proves completeness for $X^{(N)}$ on the original full bit space.

## 3. Passing completeness to the infinite coding

Set $E_N=\{\eta_i=1\text{ for some }i>N\}$. Then $\mathbb P(E_N)\to0$, and $X=X^{(N)}$ off $E_N$. For any finite linear combination $p$ of the exponentials indexed by $\Lambda$, orthonormality gives
\[
 \|p(X)\|_2=\|p(X^{(N)})\|_2,\qquad
 \|\mathbf1_{E_N}p(X)\|_2=\|\mathbf1_{E_N}p(X^{(N)})\|_2 .
\]
The second identity follows by subtracting the equal squared norms on the complement. Given any $f$ in the full bit $L^2$, choose $N$ with $\|\mathbf1_{E_N} f\|_2<\epsilon$, then choose $p$ with $\|f-p(X^{(N)})\|_2<\epsilon$. Consequently
\[
 \|f-p(X)\|_2
 \le\epsilon+2\|\mathbf1_{E_N}p(X^{(N)})\|_2
 <5\epsilon.
\]
This proves completeness, without a uniform pointwise bound on the approximating polynomials. Pullback by $X$ now gives the asserted orthonormal basis of $L^2(\mu)$.

## 4. The Fourier support is all of the line

Write $D=\widehat{\delta_\Lambda}=\sum_{\lambda\in\Lambda}e_{-\lambda}$ as a periodic distribution. The two frequency blocks give the distributional identity
\[
 D(t)=(1+e_{-1}(t))D(4t).
\]
If $D$ vanished on a nonempty open interval, iterate until its $4^n$-dilate has length greater than one. Off the finitely many zeros of $\prod_{j=0}^{n-1}(1+e_{-1}(4^jt))$ in a bounded subinterval of that length after dilation, the identity forces $D(4^nt)=0$. By periodicity $D$ would have finite support on the circle. A distribution with finite point support is a finite sum of delta derivatives, so some nonzero trigonometric polynomial $\prod_k(e_1(t)-e_1(t_k))^M$ annihilates it, with $t_k$ its support points and $M$ sufficiently large. This would impose a finite constant-coefficient recurrence on its Fourier coefficients with nonzero end coefficients. Those coefficients (up to sign convention) are $\mathbf1_\Lambda$ on the integers and vanish on an entire half-line without being identically zero. No such recurrence exists.

Therefore $\operatorname{supp}D=\mathbb R$, while $\operatorname{supp}(\mu*\widetilde\mu)=[-1,1]$ by positivity and full interval support, where $\widetilde\mu$ denotes reflection. The proposed exclusion fails on the entire punctured interior. This refutes Conjecture 1, not the validity of the conditional implication in Proposition 4. Nothing here asserts spectrality of any specified self-similar Bernoulli convolution, closed curve or polygonal boundary.


## 5. Why the singular continuous case is the point

[Chun-Kit Lai, ICTFB 2025 slides, pp. 22–29](https://ictfb2025.github.io/Non-spectrality%20of%20unions%20of%20line%20segments%20and%20some%20piecewise%20smooth%20curves.pdf#page=22) poses the interval-support question and singles out the singular continuous case. For literal *closed topological support*, the absolutely continuous case alone already admits an elementary contrast. Put $I=[0,1/2)$ and choose a Borel $A\subset I$ with $A$ and $I\setminus A$ both of positive measure in every nonempty open subinterval of $I$. Such a set follows by the positive compact nowhere-dense construction in §1 on a countable interval base, using Lebesgue measure instead of the product measure. Then
\[
 D=A\cup\big((I\setminus A)+\tfrac12\big)
\]
is a fundamental domain modulo $\tfrac12\mathbb Z$. Thus $2\mathbf1_D\,dx$ is a probability with spectrum $2\mathbb Z$ by folding onto $I$. Its topological support is $[0,1]$, although it is not Lebesgue measure on that interval. Its autocorrelation has support $[-1,1]$ but its continuous density $4|D\cap(D+z)|$ vanishes at $z=1/2$, where $\widehat{\delta_{2\mathbb Z}}$ has an atom. Pointwise positivity of a density and membership in its closed support are different. The theorem above addresses the genuinely singular continuous case, and its Fourier-support failure holds on every open subinterval of the punctured difference interval.

## Prior scope

[Jorgensen–Pedersen](https://arxiv.org/abs/funct-an/9709007) supply the original base-four Cantor spectrum used here. [Dutkay–Jorgensen, Example 2.10](https://arxiv.org/abs/1011.1462) gives other measures sharing a Cantor spectrum, but with null topological supports. The construction above supplies full interval support with the same Fourier orthonormal basis. Primary-source searches did not locate an earlier answer to the unit-interval question or a counterexample to the stated support conjecture; priority is provisional.
