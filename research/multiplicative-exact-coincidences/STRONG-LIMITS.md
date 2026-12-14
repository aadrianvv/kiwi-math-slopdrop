# Strong limit points of consecutive differences in compact abelian groups

Research draft. Proposed proof, pending independent review. Uses the window lemmas and discrete theorem in [Exact coincidences](PROOF.md).

## 1. Classification

Let $G$ be a compact Hausdorff abelian group, written additively, and $F:\mathbb N\to G$ additive: $F(mn)=F(m)+F(n)$ for coprime $m,n$. Write $\Delta F(n)=F(n+1)-F(n)$. Call $w$ a strong limit point if $\Delta F(n)\to w$ through some set of positive lower natural density; for a strong logarithmic limit point replace the density by lower logarithmic density. A set of primes is thin if its reciprocal sum converges.

**Theorem.** The two sets of strong limit points coincide. They are nonempty if and only if there exist a continuous homomorphism $\Phi:(\mathbb R_{>0},\times)\to G$ and a finite subgroup $B\le G$ such that
$$
 F(p)-\Phi(p)\in B\qquad\text{off a thin set of primes}.
 \tag{1}
$$
In this case $\Phi$ is unique. Put $V=F-\Phi$ on the positive integers. The common set of strong limit points consists precisely of the $w$ for which $\Delta V(n)=w$ has positive logarithmic density. Each of these equalities holds on a set of positive lower natural density. There is no restriction in (1) on the values at higher prime powers.

For the circle this answers [De Koninck, Kátai and Phong, *Three new conjectures related to the values of arithmetic functions at consecutive integers* (2019), pp.425–427](https://ac.inf.elte.hu/Vol_049_2019/doi/425_49.pdf). We read the logarithmic definition on p.425 with the same $\delta_f(n)=f(n+1)\overline{f(n)}$ for unimodular completely multiplicative $f$ as in the definition of $\mathcal H_{\log}$ (the preceding sentence labels its input class $\mathcal A^*$).

* Conjecture 2 is true: $\mathcal H=\mathcal H_{\log}$. The criterion is $f(p)^k=p^{ikt}$ outside a thin prime set for some $k\ge1$ and $t\in\mathbb R$.
* Conjectures 1 and 3 as written are false. Their exceptional prime factors in classes (C) and (C1) have just one common phase. The correct versions allow arbitrary phases there. For Conjecture 3 apply the theorem modulo one; for a real completely additive function, the allowed exceptional terms can be lifted to real values at the exceptional primes, leaving a completely additive remainder of bounded order modulo one after subtracting $d\log n$.
* Indeed $A(n)=\sqrt2\,v_3(n)+\sqrt3\,v_5(n)$ and $f(n)=\exp(2\pi i A(n))$ give counterexamples. For $n\equiv1\bmod 15$ both $A(n)$ and $A(n+1)$ vanish. In either proposed representation the log parameter would be zero, by testing two different primes outside the thin set and outside $\{3,5\}$, then raising the phases to the bounded order (the logs of those primes have irrational ratio). Both $3$ and $5$ would have to be exceptional, forcing a positive integer multiple of $\sqrt2-\sqrt3$ to be integral.

This concerns **positive lower density** of a convergent subsequence, not the unrestricted scalar limit set classified by [Klurman–Mangerel, Theorem 1.6](https://arxiv.org/pdf/1707.07817#page=4).

## 2. Nonconcentration of independent tails

Suppose independent random variables $Y_j$ in a compact metrizable abelian group have almost surely convergent sum $S$. If the law of $S$ has an atom, then
$$
 \sum_j(1-\sup_y\Pr(Y_j=y))<\infty.
 \tag{2}
$$
In fact conditional probabilities of the atom event given $Y_1,\ldots,Y_m$ tend to one almost surely on that event, by martingale convergence. They are bounded by the largest point mass of the independent tail beyond $m$, so these tail masses tend to one. Taking a sum with another independent variable cannot increase the largest point mass; hence the same conclusion holds uniformly for all finite blocks starting after $m$.

Let $Y'_j$ be independent copies and $d_j=\Pr(Y_j\ne Y'_j)$. We have $d_j\to0$, and the sum of $Y_j-Y'_j$ on any such block is zero with probability tending uniformly to one. If $\sum d_j=\infty$, arbitrarily late finite blocks have $1/4\le\sum d_j\le1/2$. On each, the probability of exactly one discrepancy is at least $(\sum d_j)(1-\sum d_j)\ge1/8$, a contradiction. This proves (2) since $1-d_j\le\sup_y\Pr(Y_j=y)$.

## 3. One character at a time

Let $\chi$ be a continuous character $G\to S^1$, and write $g(n)=\chi(F(n))$. Suppose $\Delta F(n)$ tends to $w$ on a set of positive lower logarithmic density $\rho$. We show that there exist $t_\chi\in\mathbb R$ and $h\ge1$ such that
$$
 g(p)^h=p^{i h t_\chi}\quad\text{off a thin set}.
 \tag{3}
$$
All bounds, exponents and exceptional sets in this step may depend on $\chi$.

Use the kernel $|J^{-1}\sum_{j=0}^{J-1}z^j|^2$ on the unit circle, with $1/J<\rho/4$, at
$z=\overline{\chi(w)}g(n+1)\overline{g(n)}$. Its logarithmic mean up to $X$ has liminf at least $\rho$. The constant term is $1/J$, and the Fourier coefficients are nonnegative with sum one. Hence at each sufficiently large $X$ at least one of $g^j$, $1\le j<J$, has absolute logarithmic autocorrelation bounded below by a fixed positive constant at shift one.

Use [Exact coincidences, §2, (2)–(4)](PROOF.md) with $W=X$. Raising to powers clears both $j$ and the bounded Dirichlet characters: there is a single fixed positive integer $h$ divisible by every such $j$ times every possible character order, and parameters $|s_X|\ll X$, such that
$$
 D_X(g^h,n^{is_X})\ll1 .
$$
For $X_k=\exp(2^k)$, comparison on primes through $X_k$ and the parameter bound (4) there give $|s_{X_{k+1}}-s_{X_k}|\ll1/\log X_k$. These differences are summable, so $s_{X_k}\to h t_\chi$ for some $t_\chi$. Passing to the limit on every finite prime set gives
$$
 \sum_p\frac{\theta(p)^2}{p}<\infty,
 \qquad
 \theta(p^a)=\arg\big(g(p^a)^h p^{-ia h t_\chi}\big)\in(-\pi,\pi].
$$
Put $\theta(1)=0$, and extend the prime-power values additively to the reals.

The logarithmic limiting law modulo $2\pi$ of $\theta(n+1)-\theta(n)$ is the law of
$$
 \sum_p Y_p,\qquad
 Y_p=\theta(p^{v_p(Z_p+1)})-\theta(p^{v_p(Z_p)}),
 \tag{4}
$$
where $Z_p$ are independent Haar variables on $\mathbb Z_p$, ignoring null events of infinite valuation. The summands have mean zero and summable variances, bounded in sum by $4\sum_{p,a\ge1}\theta(p^a)^2/p^a<\infty$ (with $p$ prime and $a$ positive). Thus the real series converges almost surely. Finite-prime laws follow from CRT and valuation truncation. To check the arithmetic tails, the Turán–Kubilius inequality for the additive tail $\theta_{>y}$ gives
$$
 \frac1X\sum_{n\le X}|\theta_{>y}(n+1)-\theta_{>y}(n)|^2
 \ll\sum_{p>y,\ a\ge1}\frac{\theta(p^a)^2}{p^a}+o(1).
$$
Indeed, up to $X+1$ truncate to exact prime powers $p^a\le (X+1)^{1/3}$, center each indicator by $(1-1/p)/p^a$, and expand the square. For distinct primes the CRT counting error is $O(1/X)$ per pair by inclusion-exclusion; for a common prime use disjointness of exact valuations to bound its variance by the sum of weighted squares, with the same counting error. There are $O(X^{2/3})$ pairs and bounded coefficients. The larger exact powers occur at most twice per integer and are controlled by the displayed square sum directly. Subtract at $n,n+1$ to remove the common center. Partial summation transfers the estimate to logarithmic averages. This proves the claimed law.

On the original subsequence $e^{i(\theta(n+1)-\theta(n))}$ tends to $\chi(w)^h$, since $(1+1/n)^{i h t_\chi}\to1$. Thus the law in (4) on the circle has an atom of mass at least $\rho$ there, by testing closed neighborhoods and shrinking them. For $p\ge5$ the most likely summand value modulo $2\pi$ is zero, with mass at least $1-2/p$. If $\theta(p)\ne0$, the nonzero mass is at least $2(1-1/p)/p$ by the events of exact valuation one. Applying (2) proves (3).

## 4. Coherent normalization

For each $\chi$, the parameter $t_\chi$ in (3) is unique: use a common power for two possible parameters, and two distinct primes outside the union of the exceptional sets. The same common-power argument gives $t_{\chi\lambda}=t_\chi+t_\lambda$. By Pontryagin duality there is a continuous homomorphism $\Phi:\mathbb R_{>0}\to G$ with
$$
 \chi(\Phi(x))=x^{it_\chi}.
$$
Indeed for each $x$ this prescribes a homomorphism on the discrete dual, and the topology of $G$ is induced by its characters. Now $V=F-\Phi$ is additive and $\Delta V(n)\to w$ on the same set. Each character of $V(p)$ separately has bounded order outside its own thin set. We must obtain **one finite subgroup** and **one thin set**.

It suffices to work in a compact metrizable group $K$. Choose countably many continuous characters separating the elements of the countable subgroup generated by the $V(n)$ and $w$, and map $G$ to the image $K$ in their product of circles. Every character on $K$ lifts by composition. If the projected prime values outside a thin set belong to a finite subgroup, the subgroup generated by the corresponding original values is finite by injectivity on the countable subgroup. In the rest of the necessity proof write $V,w$ also for their projections. The discrete dual $\widehat K$ is countable.

For each $\chi\in\widehat K$ the function $u(n)=\chi(V(n))$ satisfies the hypothesis (5) of [Exact coincidences, §3](PROOF.md) with both functions equal to $u$. Consequently the logarithmic laws of $\Delta V(n)$ converge weakly on $K$ to a probability $\mu$: all character averages converge, and character polynomials are uniformly dense in the continuous functions. We have $\mu(\{w\})\ge\rho$. Let $P\le\widehat K$ comprise those characters for which
$$
 \chi(V(p))=\psi_\chi(p)\quad\text{off a thin set}
 \tag{5}
$$
for some Dirichlet character $\psi_\chi$. It is a subgroup by taking products. The Fourier coefficients of $\mu$ outside $P$ vanish, so $\mu$ is translation invariant under $D=P^\perp\le K$. Its atom forces $D$ finite.

## 5. The profinite part

Write $Q=K/D$ and $\pi:K\to Q$; its dual identifies with $P$ by the double annihilator theorem. View each $\psi_\chi$ in (5) as a continuous character of the compact group $U=\prod_p\mathbb Z_p^\times$. As such it is unique, since two distinct characters of this kind differ on a reduced residue class modulo a common modulus, whose primes have divergent reciprocal sum. Thus the assignment $\chi\mapsto\psi_\chi$ is multiplicative. By duality there is a continuous homomorphism $B_0:U\to Q$ with $\chi(B_0(u))=\psi_\chi(u)$ for all $\chi\in P$. Denote by $B_p$ its restriction to the $p$-th unit group, and by $s_p\in U$ the tuple with coordinate $1$ at $p$ and $p$ at every other prime.

Define
$$
 E_{p,a}=\pi V(p^a)-a B_0(s_p),\qquad
 A_p(z)=B_p(zp^{-a})+E_{p,a}\quad(a=v_p(z),\ z\ne0).
$$
With $Z_p$ as in (4), set $Y_p=A_p(Z_p+1)-A_p(Z_p)$. Then
$$
 \pi_*\mu=\operatorname{Law}\left(\sum_pY_p\right).
 \tag{6}
$$
For each $\chi\in P$, $\chi(Y_p)$ is exactly the ratio of local factors of (7) in [Exact coincidences](PROOF.md) for the functions $\chi\circ V$ at $n+1,n$. Its probability of differing from one is summable over $p$: off the conductor and the thin set in (5) only a square can matter. Thus for every character the product is almost surely eventually constant, simultaneously by countability. Since $Q$ is a closed subgroup of its character-coordinate product, the series converges almost surely there. The local formula now proves (6) character by character.

The law in (6) has an atom. We show first that each $B_p$ has finite image. Condition on $v_p(Z_p)=a\ge1$ and write $Z_p=p^a u$ with $u$ uniform on units. Then
$$
 Y_p=B_p(p^a+u^{-1})-E_{p,a}.
$$
The argument of $B_p$ is uniform on the units, since inversion preserves their Haar measure and translation by $p^a$ preserves normalized additive Haar restricted to units. The case $v_p(Z_p+1)\ge1$ is reflected by $Z_p\mapsto-1-Z_p$, which negates $Y_p$. When both are units ($p>2$), the argument $1+Z_p^{-1}$ is uniform on units excluding $1\bmod p$, again by inversion and translation. All these conditional laws are therefore absolutely continuous with respect to translates of Haar measure on the image of $B_p$. Infinite image would make $Y_p$ nonatomic, impossible by independence and (6).

For $p\ge5$ with nontrivial image, the conditional probability of any value when both are units is at most $(p-1)/(2(p-2))$, by comparison with Haar on all units. Including the complementary probability $2/p$ bounds each unconditional atom by $(p+3)/(2p)\le4/5$. By (2), all but finitely many $B_p$ are trivial. Consequently $B_0(U)$ is finite, by continuity and density of the finite-coordinate subgroup.

At every remaining large prime, $Y_p=0$ with probability at least $1-2/p$. If $E_{p,1}\ne0$ then $\Pr(Y_p\ne0)\ge2(1-1/p)/p$. A final use of (2) gives a thin exceptional set, outside which $\pi V(p)=B_0(s_p)$. Its finite range group $B_0(U)$ has finite inverse image in $K$ because $D$ is finite. This proves (1), including the pullback of §4. Uniqueness of $\Phi$ follows from (3) for every character.

## 6. Sufficiency and all strong points

Assume (1). Regard the countable group generated by the $V(n)$ as discrete. Apply [Exact coincidences, §§1 and 6](PROOF.md) additively to the two copies of $V$ at $n+1,n$, with no absorbing symbol occurring. Its logarithmic laws for $\Delta V$ converge in total variation to a probability on this countable group. Every positive atom is attained exactly on a set of positive lower natural density, so it is a strong point for $\Delta F$ because $\Delta\Phi(n)\to0$. Lower natural density implies at least that lower logarithmic density by partial summation.

Conversely, if $\Delta F$ converges to $w$ on a set of lower logarithmic density $\rho>0$, so does $\Delta V$. For each $\epsilon>0$ take a finite set carrying all but $\epsilon$ of the limiting discrete mass. On our subsequence, its points other than $w$ can occur only finitely often, since $G$ is Hausdorff. Thus the limiting mass at $w$ is at least $\rho-\epsilon$, with mass interpreted as zero outside the countable group. This proves the assertion even without metrizability.
