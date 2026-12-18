# Shortest Euler excursions in products of arbitrary bounded factors

Research companion, 18 December 2026. This extends the cube logarithmic law to inhomogeneous Cartesian products; the cube-specific stronger remainder bound remains separate.

Fix \(M<\infty\). For each \(d\), let \(G_d=H_1\square\cdots\square H_d\), where the \(H_i\) are any connected simple graphs with \(2\le |H_i|\le M\), possibly different and nonregular. Let \(V_d=|G_d|\), fix any deterministic root \(o_d\), and sample a uniform cyclic Euler word in its bidirected version, with labeled arcs. Let \(N_2\) and \(L_{\min}\) again be the number of root excursions of length two and the shortest root excursion. Uniformly over all these choices, there is \(A_M<\infty\) such that, for
\[
 T=\left\lfloor V_d\exp\!\left(-A_M d\frac{\log\log d}{\log d}\right)\right\rfloor ,
\]
\[
 d_{\rm TV}(N_2,\operatorname{Poisson}(1))=O_M(d^{-1}),\qquad
 \Pr\{\text{some root excursion has length }3,\ldots,T\}=O_M(d^{-1}).
\]
In particular \(\log L_{\min}/\log V_d\Rightarrow(1-e^{-1})\delta_0+e^{-1}\delta_1\). On the zero-atom side the length is exactly two with probability tending to one, and otherwise the minimum is \(V_d^{1-o(1)}\) with high probability. No statement about a full rescaled length law follows. Aldous–Yu [2014, example (b)](https://www.stat.berkeley.edu/~aldous/Papers/aldous_eulerian.pdf#page=4) ask the cube question; the other examples in that paper are distinct.

## 1. Local two-step law is uniform in the factors and root

Use the cotree thinning identity of the cube note (whose finite proof applies to every graph considered here): conditional on a uniform spanning tree \(\mathcal T\) in that representation, distinct root edges missing from \(\mathcal T\) are independently marked with probability \(1/(\deg(v)-1)\) for edge \(ov\). Degrees lie in \([d,(M-1)d]\), and crossing one edge changes the degree by at most \(M-2\). Thus the full sum of these thinning probabilities over all root neighbors is \(1+O_M(1/d)\).

Every edge of the product has effective resistance at most \(3/(d+2)\). For an edge in coordinate \(i\), pick one adjacent move in each coordinate \(j\ne i\), which is possible at its common \(j\)-coordinate. The associated product square gives a length-three detour; the \(d-1\) detours are internally vertex-disjoint and separate from the original edge. These parallel paths have total conductance \(1+(d-1)/3\), so Rayleigh gives the bound. By the spanning tree edge inclusion identity, the expected degree of \(\mathcal T\) at the root is at most \(3(M-1)\). Hence the conditional Poisson-binomial mean of the thinning differs from one by \(O_M(d^{-1})\) in \(L^1\); deleting tree edges has expected effect at most \(3(M-1)/(d-1)\). The sum of squares of its Bernoulli probabilities is \(O_M(1/d)\). The independent Bernoulli Poisson approximation, followed by coupling Poisson means, proves the total variation assertion.

## 2. A uniform entropy-scale transition bound

Write \(V=V_d\), and denote the simple random walk transition matrix on \(G_d\) by \(P\), reversible for \(\pi(x)=\deg(x)/(V\bar D)\), \(\bar D=V^{-1}\sum_x\deg(x)\). Let \(\mu\) be the uniform product probability. The ratio \(\pi/\mu\) is bounded above and below by constants depending only on \(M\). Each base graph has
\[
 \operatorname{Ent}_{\mu_i}(f^2)\le C_M |H_i|^{-1}\sum_{\{x,y\}\in E(H_i)}(f(x)-f(y))^2 .
\]
For completeness replace \(f\) by \(|f|\) and normalize \(\mu_i f^2=1\). On \([0,\sqrt M]\), the quotient \((u^2\log u^2-u^2+1)/(u-1)^2\) is bounded with the removable value at 1, giving entropy bounded by a constant times \(\mu_i(f-1)^2\le2\operatorname{Var}_{\mu_i}(f)\). A finite-path bound on each pair difference gives the displayed Poincaré estimate with a uniform constant. Tensorization of entropy over the independent product coordinates gives the base energy bound summed over all product edges, normalized by \(V\). The identity
\(\operatorname{Ent}_{\nu}(F)=\inf_{a>0}\nu(F\log(F/a)-F+a)\)
and nonnegativity of the integrand compare the entropies under \(\pi,\mu\). Finally the random-walk energy is \(\mathcal E_P(f,f)=(V\bar D)^{-1}\sum_{\{x,y\}}(f(x)-f(y))^2\) and \(\bar D\le(M-1)d\). We obtain
\[
 \operatorname{Ent}_\pi(f^2)\le C_M' d\,\mathcal E_P(f,f).            \tag{1}
\]

For \(Q=I-P\), (1) yields \(\|e^{-tQ/2}f\|_{L^2(\pi)}\le\|f\|_{L^{1+e^{-c_M t/d}}(\pi)}\). Indeed, differentiate \(\log\|v\|_{p(s)}\), \(v=e^{-sQ}f>0\), with \(p'=4(p-1)/(C'_M d)\). The entropy term is \(\frac{p'}{p^2}\operatorname{Ent}_\pi(v^p)/\pi(v^p)\) and the dissipative term is \(-\langle v^{p-1},Qv\rangle_\pi/\pi(v^p)\); use (1) for \(v^{p/2}\) and the elementary inequality
\((a^{p/2}-b^{p/2})^2\le\frac{p^2}{4(p-1)}(a-b)(a^{p-1}-b^{p-1})\).
Positivity and regularization extend this to the delta test \(f=\delta_x/\pi(x)\), giving
\[
 e^{-tQ}(x,x)\le C_M V^{-1}\exp(C_M d e^{-c_M t/d}).
\]
This notation is the diagonal of the transition kernel, not its density relative to \(\pi\); the \(L^2\)-norm squared of the delta evolves to \(e^{-tQ}(x,x)/\pi(x)\).

For even integer \(t\), apply \(\lambda^t\le e^{-t(1-\lambda)}+e^{-t(1+\lambda)}\) to each \(\lambda\in[-1,1]\) in the diagonal spectral resolution. Termwise from the series, \(e^{-t(I+P)}(x,x)\le e^{-t(I-P)}(x,x)\), because all \(P^k(x,x)\) are nonnegative. Thus \(P^t(x,x)\le2e^{-tQ}(x,x)\), valid also for periodic chains. Reversibility and Cauchy–Schwarz in the factorization \(P^t=P^{t/2}P^{t/2}\) give the corresponding off-diagonal kernel bound with only a fixed degree-ratio factor. Consequently
\[
 \sup_{x,y}P^{t_0}(x,y)\le C_M V^{-1}\exp\big(O_M(d/(\log d)^2)\big) \tag{2}
\]
for an even \(t_0\asymp_M d\log\log d\) chosen with a sufficiently large proportional constant.

## 3. Adaptive prefix: short and long return bounds

Explore any fixed initial arc's excursion and stop on its first return to the root, its first departure making some vertex's departure count reach \(K=\lceil 2(\log M+1)d/\log d\rceil\), or the horizon \(T\). The open-trail BEST count in the cube note gives, before the stop and after the prescribed first arc, a conditional probability at most \(1/(\deg(x)-K)\) for any next specific neighbor from \(x\), uniformly given all past arcs. It also applies on the step that triggers a stop. Thus along any exposed block of \(t_0\) subsequent steps, including the final step of the block if it stops the process, the probability of a particular path is at most \((1-K/d)^{-t_0}\) times its reference \(P\)-probability. The comparison is a product of conditional inequalities only for paths surviving until the block's last step. Sum them and apply (2). For any specified time at least \(t_0+1\) after an exposed history, condition \(t_0\) steps back before that time and apply the bound on the event the path has not yet stopped. The conditional probability of visiting any specified vertex at that time no later than the stop is bounded by
\[
 C_M V^{-1}\exp\!\left(O_M\!\left(d\frac{\log\log d}{\log d}\right)\right).
\]
The vertex may be chosen from the past at the start of the comparison. A union over the at most \(T\) such times is smaller than \(d^{-B}\) for any fixed \(B\) when \(A_M\) in the theorem is sufficiently large. No independence over those times is needed.

For the first \(t_0\) steps of a comparison, use Hamming distance from the chosen target, counting coordinates in which the two tuples differ irrespective of their distances within a factor. Set \(D=d-K\) and \(b=M-1\). When the distance is \(i\), at most \(i\) arcs decrease it, and at most \(bi\) arcs fail to increase it. Hence the conditional downward probability is at most \(i/D\), and the upward probability is at least \(1-bi/D\). Other moves hold the distance. Below \(m=\lfloor D/(2b)\rfloor\) use the decreasing barrier of the cube proof with
\(a_0=1\), \(a_i=\prod_{j=1}^i j/(D-bj)\), and \(h(r)=(\sum_{i=r}^{m-1}a_i)/(\sum_{i=0}^{m-1}a_i)\).
The adjacent differences satisfy
\((i/D)[h(i-1)-h(i)]=(1-bi/D)[h(i)-h(i+1)]\);
with the actual conditional probabilities this makes \(h\) a supermartingale, including possible holding. Ratios up to \(D/(4b)\) are bounded by a constant below one, and up to \(m-1\) they are at most one. Thus \(h(1)=O_M(d^{-1})\), \(h(2)=O_M(d^{-2})\), and \(h(m-1)\le e^{-c_M'd}\). Each post-\(m\) attempt to hit zero must reenter at \(m-1\); there are at most \(t_0\) short attempts. Optional stopping gives the same \(O_M(d^{-1})\) and \(O_M(d^{-2})\) total probabilities of a target visit from distances one and two, with a superpolynomially small long-time term already controlled. This is uniform conditionally on the initial history and target.

As in the cube, reaching \(K\) departures at a vertex requires at least \(K-1\) successive returns after its first visit. Immediately after each departure the Hamming distance from that vertex is one. Condition at those departures, use the uniform \(C_M/d\) return bound, and union over at most \(T\) positions for a first visit. The stop probability is at most \(T(C_M/d)^{K-1}=e^{-\Omega_M(d)}\), since \(V\le M^d\) and \(K\log(d/C_M)> (1+o(1))d\log M\) by a fixed linear margin.

After the initial step from the root, if the second move changes a different coordinate, the distance is two. Otherwise it either returns immediately (an allowed length-two excursion) or the distance is still one. The chance of the latter event is \(O_M(1/d)\), since there are at most \(M-1\) specific same-coordinate second arcs and each conditional probability is \(O(1/d)\). The target-visit estimates therefore yield \(O_M(d^{-2})\) for a return in \(3,\ldots,T\) from each starting arc, adding the negligible departure-count stop. There are at most \((M-1)d\) starting arcs. Finally the mean of the lengths at the root is \(V\bar D/\deg(o_d)\le(M-1)V\) deterministically. Together with Part 1 and the cutoff, this proves the logarithmic law.
