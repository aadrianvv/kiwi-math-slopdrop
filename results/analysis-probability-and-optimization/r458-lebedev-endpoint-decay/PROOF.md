# The endpoint for simultaneous improvement of Fourier decay

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r458.md). This is not peer review or formal verification.

Proposed proof, not externally reviewed.

On $\mathbb T=\mathbb R/\mathbb Z$ write $\widehat g(n)=\int_0^1g(t)e^{-2\pi int}\,dt$. Let $H^\omega$ be the real continuous functions with modulus of continuity $O(\omega(t))$, with $\omega$ continuous, nondecreasing and $\omega(0)=0$. No subadditivity is required.

**Theorem 1.** The following are equivalent.

1. There is a single circle homeomorphism $h$ such that every $f\in H^\omega$ satisfies $|\widehat{f\circ h}(n)|=O_f(1/|n|)$.
2. There is such an $h$ with $o_f(1/|n|)$ for every $f\in H^\omega$.
3. There is such an $h$ with $o_f(1/|n|)$ for every $f\in H^\omega$ **of bounded variation**.
4. $\liminf_{t\downarrow0}\omega(t)/t<\infty$.

In particular for a subadditive modulus the threshold is precisely $\omega(t)=O(t)$. There is a compact set of real continuous functions for which no common change of variable achieves even the big-$O$ estimate. In fact the closed unit ball of the usual Hölder space of **any** exponent strictly between zero and one works.

**Theorem 2.** Even three real continuous functions can obstruct the big-$O$ estimate. For any fixed $0<\alpha<1/2$ they can all be chosen Hölder of exponent $\alpha$. This does **not** resolve the two-function question.

**Source and distinctions.** [V. V. Lebedev, *Change of variable and the rapidity of decrease of Fourier coefficients*, Mat. Sb. 181 (1990), 1099–1113](https://www.mathnet.ru/eng/sm1210), [author's corrected translation, pp.3, 8](https://arxiv.org/pdf/1508.06673#page=8), asks about the simultaneous $O(1/|n|)$ estimate for compact families and modulus classes, and separately about pairs. His Theorem 1 obtains every diverging loss $\lambda_{|n|}$ in the numerator; Theorem 2 disproves simultaneous little-$o$ for some classes and the [remark after it, p.11](https://arxiv.org/pdf/1508.06673#page=11) asks for the precise moduli, noting bounded-variation witnesses and suggesting the Lipschitz threshold. The original states the questions as well. The single-real-function positive result of Saakyan, recalled in that paper, allows a different $h$ for each target. Neither the pair question nor the separate weighted absolute-convergence question is claimed here.

## 1. Proof of Theorem 1: big-$O$

If (4) holds, choose $t_j\downarrow0$ with $\omega(t_j)\le Ct_j$. Subdividing an interval of length $s$ into at most $1+s/t_j$ pieces of length $\le t_j$ and taking the limit shows every $f\in H^\omega$ is Lipschitz. The same argument applied to $\omega$ itself gives $\omega(t)=O(t)$ in the subadditive case. The identity works in (2) and (3): integrate by parts and apply Riemann–Lebesgue to the derivative.

Suppose now $\omega(t)/t\to\infty$, and fix any $h$. By reflection we may take $h$ orientation preserving. Let $\phi=h^{-1}$ and $u_n(x)=e^{-2\pi i n\phi(x)}$. For a continuous periodic function of bounded variation,
$$
2\pi i n\,\widehat{f\circ h}(n)=\int_{\mathbb T}u_n\,df.
\tag{5}
$$
This follows by integration by parts and transport of the Stieltjes measure under $\phi$, valid also for singular $h$ since increments on oriented arcs determine the measure.

We use the following observation repeatedly: for a finite atomless complex measure $\nu$,
$$
\frac1N\sum_{n=1}^N\left|\int u_{bn}\,d\nu\right|^2\longrightarrow0
\tag{6}
$$
for every fixed positive integer $b$. Indeed in the double integral the averaged phases tend to zero except where $b(\phi(x)-\phi(y))=0$ modulo one, a set of product variation measure zero by finite fibers. Thus for finitely many such tests arbitrarily large common $n$ make every integral small. For a positive atomless $\nu$ one can also require $\sup_{I}|\int_I u_n\,d\nu|$ small over all arcs $I$, by first cutting into finitely many cells of small $\nu$-mass and testing unions of consecutive cells.

Equip the complex modulus class with the Banach norm
$$
\|f\|_\infty+\sup_{x\ne y}\frac{|f(x)-f(y)|}{\omega(\operatorname{dist}(x,y))}.
$$
Completeness follows by uniform limits and passing each difference bound to the limit. If (1) holds, it holds for complex targets by real and imaginary parts. The continuous linear functionals $2\pi i n\,\widehat{f\circ h}(n)$ are then uniformly bounded in operator norm by uniform boundedness.

Use (6) for Lebesgue measure to choose a subsequence with $\sup_I|\int_Iu_n\,dx|\to0$. The periodic primitives
$$
F_n(x)=\int_0^x\left(\overline{u_n(t)}-\int_0^1\overline{u_n(y)}\,dy\right)dt
$$
have supremum tending to zero along this subsequence and Lipschitz constants at most two. Hence their modulus norms tend to zero: use $2t/\omega(t)$ at small distances and uniform convergence on the rest. But (5) gives
$$
2\pi i n\,\widehat{F_n\circ h}(n)=1-\left|\int_0^1 u_n\,dx\right|^2\longrightarrow 1.
$$
This contradiction proves failure of (1), hence also of (2). For an exponent in $(0,1)$ the Hölder unit ball is compact in the uniform topology by Arzelà–Ascoli and closedness, and scaling gives the asserted compact obstruction.

## 2. Bounded-variation witnesses for little-$o$

Continue with $\omega(t)/t\to\infty$ and the same fixed $h$. We construct a probability measure $\mu$ with $\mu(I)\le C\omega(|I|)$ on small arcs such that $\int u_n\,d(\mu-dx)$ fails to tend to zero.

Choose $\delta_j\downarrow0$ strictly decreasing and positive, $j\ge0$, with $\omega(t)\ge 2^jt$ for $0<t\le\delta_j$. Choose errors
$$
\epsilon_j=2^{-j-10}\min(1,\omega(\delta_j)),\qquad j\ge1.
$$
Starting with $\nu_0=dx$, take successively
$$
d\nu_j=(1+\operatorname{Re}u_{n_j})\,d\nu_{j-1}
$$
for strictly increasing positive integers $n_j$. All finite-stage measures are positive and atomless, with densities at most $2^j$. By (6) choose $n_j$ so that

* $\sup_I|\nu_j(I)-\nu_{j-1}(I)|\le\epsilon_j$, including the total mass test;
* $|\int u_{n_i}\,d(\nu_j-\nu_{j-1})|\le\epsilon_j$ for all $1\le i<j$;
* $|\int u_{n_j}\,dx|$, $|\int u_{n_j}\,d\nu_{j-1}|$ and $|\int u_{2n_j}\,d\nu_{j-1}|$ are each at most $\epsilon_j$.

For the middle line use the finitely many atomless measures $u_{n_i}\nu_{j-1}$ and their conjugates. The last line implies
$$
\left|\int u_{n_j}\,d\nu_j-\tfrac12\nu_{j-1}(\mathbb T)\right|\le 2\epsilon_j
$$
by expansion.

The distribution functions converge uniformly to a continuous distribution function by the first bound, giving an atomless weak limit $\nu$ of total mass within $2^{-10}$ of one. For $\delta_j\le |I|\le\delta_{j-1}$,
$$
\nu(I)\le 2^{j-1}|I|+\sum_{k\ge j}\epsilon_k\le 2\omega(|I|).
$$
The moment bounds give $|\int u_{n_j}\,d\nu|\ge 1/3$ for all $j$. Normalize to $\mu=\nu/\nu(\mathbb T)$. The atomless real measure $\mu-dx$ has total mass zero, so its primitive is periodic, continuous, of bounded variation and in $H^\omega$. By (5) and $|\int u_{n_j}\,dx|\to0$ it violates (3). This proves Theorem 1.

## 3. A three-coordinate obstruction

We give the geometry explicitly. Choose
$$
1/\sqrt8<\rho<1/2,\qquad r=\frac{\log8}{\log(1/\rho)}>2,
$$
with $\rho$ sufficiently close to $1/\sqrt8$ that $\alpha<1/r$. Choose $0<\tau<1/2$ sufficiently close to $1/2$ that $\alpha<\log(1/\rho)/(3\log(1/\tau))$.

Construct a continuous path $\Gamma:[0,1]\to[0,1]^3$ from the lower corner to the upper corner. On a time interval assigned to a rectangular box, split it spatially into the two closed end slabs of relative width $\rho$ along one coordinate, leaving the middle gap. Cycle the splitting coordinates $1,2,3,1,2,3,\ldots$ by depth. Traverse the lower slab on the initial time fraction $\tau$ and the upper slab on the final fraction $\tau$, each recursively from its lower to its upper corner. On the intervening time interval use the straight connector from the upper corner of the first slab to the lower corner of the second. This uniquely defines a continuous path by uniform convergence of finite polygonal constructions: depth-$j$ boxes have side lengths between $\rho^{\lceil j/3\rceil}$ and $\rho^{\lfloor j/3\rfloor}$. On the same time subdivision let $U$ be the nondecreasing Cantor staircase from zero to one, taking half the parent increase on each child and constant on the connector.

The path is $\alpha$-Hölder. For times with separation $u$ choose $j$ such that $\tau^{j+1}<u\le\tau^j$. The interval meets at most two depth-$j$ time cells in positive length, each of image diameter $O(\rho^{j/3})$. The rest lies on earlier connectors, with speeds at most
$$
C\max_{0\le i<j}\rho^{i/3}\tau^{-i}\le C'\rho^{j/3}\tau^{-j}.
$$
This bounds the total displacement by $C''\rho^{j/3}=O(u^\alpha)$.

We claim
$$
|U(s)-U(t)|\le C|\Gamma(s)-\Gamma(t)|^r.
\tag{7}
$$
A depth-$j$ box has shortest side $\gtrsim R_j=\rho^{j/3}$ and staircase increase $2^{-j}=R_j^r$. First compare any point of its subpath with the entry corner. Follow the nested initial children until the point is no longer in the initial child at some depth $k\ge j$. The entry corner is unchanged. The point then differs from it by at least $\rho$ times the shortest side at depth $k$, by projection on that splitting coordinate, while the staircase difference is at most $2^{-k}$. This proves (7) for that comparison, also immediate if the point stays in all initial children. The exit corner is handled by the final children.

For two distinct times descend to the first box where they do not lie in the same child, treating connector endpoints as part of their adjoining children. The two different children are separated by $\gtrsim R_j$, and two points on the connector have the same $U$. In the remaining case compare a child point $P$ with a connector point $Q$, writing $A$ for the adjoining corner. The connector has length $O(R_j)$ and displacement along the splitting axis $\gtrsim R_j$, moving directly away from the child's supporting face in that coordinate. Consequently $|Q-A|\le C|Q-P|$, so $|P-A|\le C'|Q-P|$. The preceding corner estimate proves (7).

Traverse $\Gamma$ on half the circle and then in reverse on the other half, doing the same with $U$. Denote the resulting maps by $F$ and $V$. They still satisfy (7) since they are compositions with the same scalar folding map. If all three coordinates of $g=F\circ h$ had Fourier coefficients $O(1/|n|)$, Parseval would give
$$
\int_0^1|g(x+u)-g(x)|^2\,dx
\le C\sum_{n\ge1}n^{-2}\min(1,n^2u^2)\le C'u .
$$
By (7) the $L^1$ translation difference of $V\circ h$ would then be bounded by $C''u\|g(\cdot+u)-g\|_\infty^{r-2}=o(u)$. Its distributional derivative would vanish, contradicting nonconstancy. This proves Theorem 2.
