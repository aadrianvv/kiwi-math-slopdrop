# Survival at Jaffuel's critical barrier for a light-tailed discrete branching random walk

Research manuscript, 17 December 2026. **Independently proof-checked. Literature screening is preliminary.** This is a discrete-generation theorem with additional hypotheses. It is not a new critical threshold for branching Brownian motion, nor a solution under all of the hypotheses of Jaffuel's paper.

## 1. Statement

At every vertex independently sample the same random finite point process of real offspring displacements \((\xi_i)_i\), allowing arbitrary dependence among siblings. Let \(V(u)\) be the sum of displacements along the ancestral path to vertex \(u\) and start from \(V(\varnothing)=0\). Assume \(E\#\{i\}<\infty\), and use the standard boundary normalization
\[
E\sum_i e^{-\xi_i}=1,\qquad E\sum_i \xi_i e^{-\xi_i}=0.
\]
Write \(Q(dx)=E\sum_i e^{-\xi_i}\delta_{\xi_i}(dx)\) for the centered spine increment law. Assume \(0<\sigma^2=\int x^2Q(dx)<\infty\), that \(Q\) has a two-sided exponential moment, and that \(Q\) has a bounded density \(f_Q\) with \(f_Q\ge c_0>0\) a.e. on some \([-d_0,d_0]\), for constants \(d_0,c_0>0\). Finally assume
\[
C_{\rm rep}:=E\bigg(\sum_i e^{-\xi_i}\bigg)^2<\infty.
\]
Put \(b=(3\pi^2\sigma^2)^{1/3}\) and \(a_c=3b/2\). There is positive probability of an infinite ancestral ray \((u_n)_{n\ge1}\) such that at **every** generation
\[
V(u_n)<U(n):=a_c n^{1/3}\left[1-\frac1{\log^2(n+e)}\right].
\]
In particular survival holds at \(a=a_c\) in Jaffuel's curved-barrier question. A concrete discrete example is exactly two children per generation with independent Gaussian displacements of mean and variance \(2\log 2\): exponential tilting by \(e^{-x}\) gives the centered Gaussian with that variance, and the tilt normalization and weighted second moment hold. This example is not a fixed-time skeleton of the usual binary continuous-time branching Brownian motion.

The extra assumptions are used in different places: the exponential moment gives strong approximation with sufficiently small additive failure; upper boundedness and local positivity of the density give a common future-probability comparison from arbitrary and central positions; the weighted second moment bounds the split at a common ancestor. The proof does not cover singular or lattice laws, a general finite-variance tilted law, or arbitrary offspring tails.

## 2. A moving tube and its sharp prefix cost

For real \(t\) large let
\[
w(t)=bt^{1/3}(1+1/\log t),\quad L(t)=U(t)-w(t),\quad {\cal I}_t=(L(t),U(t)).
\]
Let \(I_t=[L(t)+w(t)/3,L(t)+2w(t)/3]\) and \(I_t^0=[L(t)+5w(t)/12,L(t)+7w(t)/12]\). The derivatives of \(L,U,w\) are \(O(t^{-2/3})\). For a sufficiently large fixed integer \(N\), define
\[
\lambda=\pi^2\sigma^2/2,\qquad
J(t)=\int_N^t\frac{\lambda}{w(s)^2}\,ds,\qquad
D(t)=t^{1/3}/\log^3t.
\]
The following particular logarithmic width is inspired by Roberts' continuous-time critical tube. Expanding \(J'\), and using \(\lambda/b^2=b/6\), gives
\[
J(t)=t^{1/3}\!\left(\frac b2-\frac b{\log t}
-\frac{3b}{2\log^2t}-\frac{11b}{\log^3t}\right)
+O(t^{1/3}/\log^4t)+O_N(1).
\]
Indeed the derivative of the displayed main term agrees through order \(t^{-2/3}(\log t)^{-3}\) with \((b/6)t^{-2/3}(1+1/\log t)^{-2}\); integration of the remaining \(O(t^{-2/3}(\log t)^{-4})\) has the claimed order. Therefore
\[
L(t)-J(t)=11bD(t)+o(D(t)).                                      \tag{1}
\]

Let \(S\) be the random walk with increments \(Q\), with \(S_N=x\in I_N^0\), and let \(A_{r,s}\) mean that at integer times \(r,\ldots,s\) it stays in the corresponding open intervals \({\cal I}_i\). Define \(q_0(m)=P_x(A_{N,m})\) and \(q_{\rm cen}(m)=P_x(A_{N,m},S_m\in I_m)\). Uniformly in such \(x\), as integers \(m\to\infty\),
\[
q_0(m)\le e^{-J(m)+o(D(m))},\qquad
q_{\rm cen}(m)\ge e^{-J(m)-o(D(m))}.                           \tag{2}
\]
Here is a block proof with explicit accuracy. The Komlós–Major–Tusnády coupling, Part II Theorem 1, couples a centered iid walk of variance \(\sigma^2\) and a Brownian motion of variance parameter \(\sigma^2\) with
\[
P\{\max_{i\le h}|S_i-S_0-\sigma B_i|>C\log h+z\}\le C'e^{-c z}.
\]
Between integer times extend the normal walk with independent Brownian bridges. On each unit interval the absolute value of the bridge is beyond \(r\) with probability at most \(2e^{-c' r^2}\), by the reflection formula; a union bound suffices. For blocks beginning at integer \(k\), take
\[
h(k)=\lfloor w(k)^2(\log k)^5\rfloor .
\]
An endpoint moves by \(O((\log k)^5)\) over the block, because \(h(k)=o(k)\). The coupling tolerance \(A(\log k)^5\) can be taken with \(A\) fixed sufficiently large, so its bad probability, including the bridge error, is at most \(\exp[-A_1(\log k)^5]\), with \(A_1\) chosen above the relevant Brownian exponents. Thus an upper estimate follows by requiring Brownian survival in a static widening of \({\cal I}_k\) by \(C_1(\log k)^5\) at each end. A lower estimate follows by requiring Brownian survival in the static narrowing by the same amount, with endpoint in a fixed small central fraction (for example within \(w(k)/40\) of the starting tube midpoint), then subtracting the coupling error. The lower estimate holds for every start in \(I_k^0\) and yields a walk endpoint in \(I_{k+h(k)}^0\) for large \(N\).

The Dirichlet interval heat kernel at elapsed time \(h\) and interval width \(W\) has eigenvalues \(j^2\lambda/W^2\) and sine eigenfunctions. Consequently the Brownian upper survival probability is at most \(C e^{-\lambda h/W^2}\) for all starts when \(h/W^2\ge1\). The lower probability between two fixed central fractions is at least \(c e^{-\lambda h/W^2}\) when \(h/W^2\) is sufficiently large, by keeping the first sine term and bounding the higher terms. Here \(W=w(k)+O((\log k)^5)\) and \(h/W^2\asymp(\log k)^5\). Both \(\lambda h/W^2\) and \(J(k+h)-J(k)\) differ from \(\lambda h/w(k)^2\) by \(O((\log k)^{10}/k^{1/3})=o(1)\). We obtain a per-block logarithmic error \(O(1)\), uniform in sufficiently large \(k\).

Take successive full blocks starting at \(N\). On each full block, \(\int_k^{k+h(k)} s^{-2/3}(\log s)^{-5}\,ds\) is bounded above and below by fixed positive constants. Thus the number of blocks through \(m\) is \(O_N(1)+O(m^{1/3}/\log^5m)\). A final partial block contributes at most \(O((\log m)^5)\) to the exponent by ignoring it for the upper estimate. For the lower estimate, from \(I_k^0\) at its start, the Brownian path can stay within a \(w(k)/30\) radius of its own starting point over the entire prospective block. This event has probability at least \(\exp[-C_2(\log k)^5]\) by the same kernel bound, uniformly in the start. Use the coupling tolerance large enough that its bad probability is still negligible. This event ensures survival throughout any requested partial block and an endpoint in \(I_m\), since \(I_k^0\) is separated from the endpoints of \(I_k\) by \(w(k)/12\), and both the tube drift and coupling error are \(o(w(k))\). This handles lag zero as well. The accumulated error \(O_N(1)+O(m^{1/3}/\log^5m+(\log m)^5)\) is \(o(D(m))\), proving (2); the block construction also ensures \(q_{\rm cen}(m)>0\) for all \(m\ge N\).

## 3. Comparison of future probabilities at one fixed split time

For \(x\in{\cal I}_k\), write \(q(k,n;x)=P_x(A_{k,n})\), with the index \(k\) now its starting time. For all sufficiently large \(k\), there is an integer \(d_k=\lfloor K_0 w(k)^2\rfloor\) and \(H_k=\exp[O(\log k\log\log k)]\) such that
\[
\sup_{x\in{\cal I}_k}q(k,n;x)\le
H_k \inf_{x\in I_k}q(k,n;x), \qquad n\ge k+d_k.                \tag{3}
\]
Here \(K_0\) is a large fixed constant depending on \(\sigma\). To prove (3) compare the killed transition density at time \(k+d_k\). For any start it is at most \(\|f_Q\|_\infty\), simply by conditioning on the penultimate state, including the final tube indicator. For any start in \(I_k\), the same density is at least \(\exp[-C\log k\log\log k]\) a.e. on the entire final open interval, as follows.

Put \(r=A_2\log k\) and \(M=\lceil K_1r\rceil\) for constants to be fixed, and couple the first \(d_k-M\) steps at tolerance \(r\) with failure \(O(k^{-10})\), using a sufficiently large \(A_2\). Both endpoints of the moving tube move by only \(O(1)\) over all \(d_k\) steps. Given an arbitrary final \(y\in{\cal I}_{k+d_k}\), let \(y^\ast\) be its projection onto \([L(k)+6r,U(k)-6r]\). Require the Brownian path to stay in \((L(k)+2r,U(k)-2r)\) and to end within \(r/2\) of \(y^\ast\) at time \(d_k-M\). Its starting point in \(I_k\) is uniformly central. The killed transition density at \(z\) in this static interval is at least \(c\,{\rm dist}(z,\partial)/w(k)^2\). Indeed, for normalized coordinates \(u,v\in(0,1)\), \(|\sin(j\pi u)|\le j\sin(\pi u)\); the sum of all higher spectral terms relative to the first is bounded by \(\sum_{j\ge2}j^2e^{-(j^2-1)\lambda(d_k-M)/W^2}\), which is at most \(1/2\) when \(K_0\) is large. The first term at the fixed normalized elapsed time gives the stated uniform bound since \(x\) is central, and the time/width ratio stays in a fixed compact subset of \((0,\infty)\). In particular the required Brownian event has probability at least \(c r^2/w(k)^2\), which dominates \(k^{-10}\). On the good coupling event the walk has stayed in the true tube and ends at some point \(z\) at distance at least \(3r\) from the final boundaries and within \(C_3r\) of \(y\). After increasing \(N\), the total probability of this prefix event is at least \(c' r^2/w(k)^2\), uniformly in \(x,y\).

To steer the final \(M\) steps, choose \(y_-\) as the projection of \(y\) onto the final interval trimmed by \(d_0/8\) at each end. Thus \(|y-y_-|\le d_0/8\). The straight path from \(z\) to \(y_-\) in \(M-1\) steps has slope of absolute value at most \(d_0/4\) by taking \(K_1\) large. Force these steps within \(d_0/(100M)\) of the slope. The accumulated error is less than \(d_0/100\) and the true boundaries change by only \(O(k^{-2/3}\log k)=o(1)\) during these steps, so every intermediate position is inside the tube. Each step has conditional probability at least \(c_4/M\), uniformly in \(z,y\). The final step from the resulting position has density at least \(c_0\) at \(y\), because the displacement has absolute value less than \(d_0\). Formally, integrate the last-step density \(f_Q(y-S_{k+d_k-1})1_{\{y\in{\cal I}_{k+d_k}\}}\) over these good prefixes; one may choose a representative of \(f_Q\) with the stated bounds on its neighborhood, so the resulting density estimate is valid a.e. in \(y\). The prefix coupling and steering together give the claimed density lower bound. Finally integrate both killed transition bounds against the same nonnegative \(q(k+d_k,n;y)\). This proves (3) even if some of these future probabilities vanish. Crucially, (3) compares **the same** future to time \(n\), without an error depending on \(n\).

## 4. The branching two-lineage bound

Start from one deterministic ancestor at time \(N\) and position \(x\in I_N^0\). Count weighted descendants at time \(n\) that have stayed in the tube:
\[
Z_n=\sum_{v\text{ alive in the tube at }n}e^{-V(v)}.
\]
The many-to-one identity follows by successive integration against \(Q\); in particular \(E Z_n=e^{-x}q_0(n)\). The diagonal part of \(E Z_n^2\) is at most \(e^{-x-L(n)} q_0(n)\). For ordered distinct descendants with most recent common ancestor at time \(m\), \(N\le m<n\), condition on that ancestor at position \(z\). After the offspring split, the descendant subtrees from different children are independent; their weighted mean contributions are \(e^{-(z+\xi_i)}q(m+1,n;z+\xi_i)\) when the child lies in the tube. The pair-weight sum at the split is bounded by \(C_{\rm rep}\) times \(e^{-2z}\) times the square of the maximum future probability over \({\cal I}_{m+1}\). Since \(e^{-2z}\le e^{-z}e^{-L(m)}\), another many-to-one evaluation bounds the contribution at time \(m\) by
\[
C_{\rm rep} e^{-x-L(m)}q_0(m)
   \big(\sup_{y\in{\cal I}_{m+1}}q(m+1,n;y)\big)^2.            \tag{4}
\]
No iid assumption about siblings was used.

Set \(k=m+1\). If \(n\ge k+d_k\), the Markov property gives \(q_0(n)\ge q_{\rm cen}(k)\inf_{I_k}q(k,n;\cdot)\); in conjunction with (3), this implies \(\sup_{{\cal I}_k}q(k,n;\cdot)\le H_k q_0(n)/q_{\rm cen}(k)\). On dividing (4) by \((E Z_n)^2\), the entire future cancels. Using (2), its logarithm is bounded above by
\[
-L(m)-J(m)+2J(m+1)+o(D(m))
=J(m)-L(m)+o(D(m)),
\]
uniformly in \(n\) in this regime, up to bounded constants depending on \(N\). Here \(\log H_k=o(D(m))\) and the one-step change of \(J\) is \(O(m^{-2/3})\). For shorter futures \(n<k+d_k\), bound the supremum in (4) by 1. Apply (2) to \(q_0(m)\) from above and \(q_0(n)\) from below; \(J(n)-J(m)=O(1)\) and \(D(n)/D(m)\to1\), uniformly in this regime. This gives the same inequality. The normalized diagonal is at most \(\exp[J(n)-L(n)+o(D(n))]\) times a constant. For every fixed finite set of early \(m\), the long-horizon argument still gives finite uniform bounds using (3) and \(\inf_{x\in I_N^0}q_{\rm cen}(m+1)>0\); the latter follows from the uniform positive estimates in §2. For the corresponding finitely many short horizons use their strictly positive uniform prefix probabilities. By (1), the sum of the split bounds over \(m\) converges, uniformly in \(n\) and the initial \(x\) in its fixed central interval. Consequently
\[
\sup_{n\ge N}\frac{E Z_n^2}{(E Z_n)^2}<\infty .
\]
Cauchy–Schwarz gives a uniform positive lower bound for \(P(Z_n>0)\). These events are decreasing in \(n\), and offspring numbers are finite a.s.; their intersection therefore yields an infinite in-tube ray by the finitely branching tree lemma.

To connect to the original root, let \(x_N=(L(N)+U(N))/2\), so \(x_N/N^{1/3}\to b\). For sufficiently large \(N\) the linear path \(k x_N/N\) lies strictly below \(U(k)\) for every \(1\le k\le N\). For large \(k\), \(U(k)/k^{1/3}\) is close to \(1.5b\), whereas \((k x_N/N)/k^{1/3}\le x_N/N^{1/3}\); for the finitely many remaining \(k\), \(U(k)>0\) and the linear path tends to zero as \(N\to\infty\). The slope tends to zero. At fixed sufficiently large \(N\), requiring all first \(N\) increments to lie in a sufficiently small interval about it has positive probability under \(Q\), keeps the path below \(U\), and ends in \(I_N^0\). Many-to-one implies positive original probability of at least one such vertex, since the nonnegative weighted count has positive expectation. Choose one by a fixed tree ordering and apply the uniform continuation bound conditional on generation \(N\). This proves the theorem from the original root.

## 5. Priority and relationship to published results

- B. Jaffuel, *The critical barrier for the survival of branching random walk with absorption*, Annales IHP Probab. Stat. 48 (2012), 989–1009, [original PDF](https://www.numdam.org/item/10.1214/11-AIHP453.pdf), Theorem 1.2 and the following paragraph, prove the strict \(a<a_c\) and \(a>a_c\) alternatives and explicitly leave equality undecided. The theorem assumes finite expected offspring, a negative displacement in the intensity, boundary normalization and finite tilted variance; for unbounded offspring it additionally assumes a one-sided tilted exponential moment and a moment \(E N_{\rm children}^{1+\delta}<\infty\). Our density hypothesis ensures negative displacements, but the weighted offspring moment is not a claim about all of Jaffuel's unbounded-offspring class. In particular his extinction side and the displayed theorem combine for the synchronous binary example.
- M. I. Roberts, *Fine asymptotics for the consistent maximal displacement of branching Brownian motion*, [arXiv:1210.0250](https://arxiv.org/abs/1210.0250), Theorem 1, proves continuous-time survival above an analogous harder barrier. Under \(V=2t-\sqrt2X\) the unit-time-spine variance is \(2\) and its critical constant matches ours; his result already covers corresponding BBM-skeleton laws. Section 3 and equation (3) of Roberts exhibit the same third-log-order slack using a logarithmic width. The new mechanism here is the discrete prefix estimate plus the killed-walk comparison (3), which is needed to cancel arbitrarily long futures in (4). Roberts' theorem has a fixed additive offset; no claim is made here that removing this offset is itself the novelty.
- J. Komlós, P. Major, G. Tusnády, *An approximation of partial sums of independent RV's, and the sample DF. II*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 34 (1976), 33–58, [original PDF](https://www.renyi.hu/~tusnady/gtpapers/gt44b.pdf), Theorem 1 / equation (1.1), is the strong approximation used in §§2–3.
- J. Liu and M. Zhang, *A note on the critical barrier for the survival of α-stable branching random walk with absorption*, [arXiv:1808.03407](https://arxiv.org/abs/1808.03407), concern a different infinite-variance scaling and state strict alternatives. Y. Lv and W. Hong, *The generalized extinction-survival dichotomy of branching random walk in random environment with a barrier*, [ALEA 21 (2024), 39–71](https://alea.impa.br/articles/v21/21-03.pdf), study random environments and strict threshold comparisons. The Valency Hub preprint [*Persistent occupation and critical marked sums on branching random walks*](https://hub.valency.io/works/W_khzarmzr) considers simultaneous level occupation and critical mark summability, not this survival inequality; its discussion expressly distinguishes survival barriers from its objectives. A targeted search for discrete equality, including Gaussian and binary formulations and the Kiwi and solved-conjectures repositories, did not find a matching result. This is a provisional literature comparison, not a proof of priority.
