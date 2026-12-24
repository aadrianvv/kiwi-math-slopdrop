# Critical RWRE on arbitrary trees: exact square-root capacity classification

**Theorem.** Give the edges of an infinite locally finite rooted tree \(T\) i.i.d. real increments of mean zero and finite, strictly positive variance. Put \(S(v)\) equal to the sum to \(v\), and give the edge into \(v\) conductance \(e^{S(v)}\). Let \(R_\omega\) be the effective resistance from the root to infinity in this environment, and let
\[
 \kappa(T)=\left[\inf_\mu\iint \sqrt{1+|\xi\wedge\eta|}\,d\mu(\xi)d\mu(\eta)\right]^{-1}.
\]
There are finite positive constants depending only on the increment law such that
\[
       c_X\,\kappa(T)\ \le\ \mathbb E[(1+R_\omega)^{-1}]
                            \ \le\ C_X\,\kappa(T).                     \tag{1}
\]
The walk is almost surely transient exactly when \(\kappa(T)>0\), and almost surely recurrent otherwise. This includes arbitrary non-spherically-symmetric trees, with no restriction on bursts of growth. The qualitative classification also permits arbitrary positive first-level conductances, as in the original model: changing them multiplies descendant conductances in the finitely many first-level branches by corresponding fixed positive factors and cannot change finiteness of the resistance. The quantitative estimate (1) is for the normalized iid first edges as stated. The added unit resistance in (1) is intentional; the assertion is not a bound for unnormalized expected conductance.

**Original scope.** [Pemantle–Peres (1995), opening conjecture following (1.3)–(1.4)](https://arxiv.org/pdf/math/0404042#page=4) asks to drop the level-growth regularity condition in the fair finite-variance environment on spherically symmetric trees. There \(\kappa(T)>0\) is precisely \(\sum_n n^{-1/2}|T_n|^{-1}<\infty\). Their Theorem 2.1(i) is the transience implication for general trees; parts (ii)–(iii) cover zero Hausdorff measure and a level-growth-regularity case, not the general zero-capacity implication. We use Lyons's classical deterministic network–percolation comparison and the concave nearest-neighbor comparison in the [bouncing-rays manuscript](benjamini-pemantle-peres-bouncing-rays-finite-variance.md), but **do not** infer network recurrence merely from the absence of a bounded-below ray. The additional ingredient is a harmonic scale for a *different*, softly killed recursion. [Xu (2023), Theorem 2.7](https://arxiv.org/pdf/2201.02975#page=8) in particular treats fixed one-ray exponential-functional equivalents in the oscillating case; no novelty is claimed for a fixed-start one-ray equivalent. The uniform harmonic-scale increment estimate needed on the full tree is proved below.

## 1. Conditional percolation with the exact electrical kernel

For a fixed environment put
\[
 B(v)=1+\sum_{o\ne w\preceq v}e^{-S(w)}.
\]
Independently given the environment, retain each edge into \(v\) with probability \(B(\mathrm{parent}(v))/B(v)\). Along a fixed ray the connection probability to \(v\) is exactly \(1/B(v)\). The resulting conditional capacity kernel on the boundary is \(B(\xi\wedge\eta)\): an overlap of retained edges contributes the reciprocal of the probability of retaining the common ancestral path. This includes the diagonal, with limit along the ray.

In fact for a boundary measure \(\mu\), this kernel's energy is
\[
             1+\sum_{v\ne o}e^{-S(v)}\,\mu([v])^2 .
\]
Cylinder masses of probability measures are exactly nonnegative unit flows, so the infimum of the energy is \(1+R_\omega\) by Thomson's principle (equivalently, wire the levels then take the increasing resistance limit). By [Lyons (1992), pp. 2046–2047 and Theorem 2.1](https://rdlyons.pages.iu.edu/pdf/rwcpt-pub.pdf#page=5) ([inhomogeneous form in Peres's lectures, Theorem 14.2](https://www.statslab.cam.ac.uk/~grg1000/teaching/peres99probability.pdf#page=41)),
\[
       (1+R_\omega)^{-1}\ \le\ \Pr(\text{retained ray}\mid\omega)\
                    \le\ 2(1+R_\omega)^{-1}.                           \tag{2}
\]
Only the left inequality is necessary below; it also follows by the second moment of \(\sum_{|v|=n}\mu([v])B(v)\mathbf1_{\{o\leftrightarrow v\}}\), whose conditional expectation is one and conditional second moment is the truncated energy of \(\mu\). Local finiteness passes from all finite levels to a ray.

Write \(A(v)=e^{S(v)}B(v)\). From a parent with state \(A\ge1\), the edge with increment \(X\) moves to \(A'=1+e^XA\) and survives the auxiliary uniform test with probability
\[
                 p(A')=\frac{A'-1}{A'} .
\]
The map \(A\mapsto A'\) and the edge survival condition are increasing in \(A\), in \(X\), and (for survival) in one minus the uniform. Thus the annealed retained-ray problem is an increasing-label soft-killed tree process with root state \(A=1\). Given all \(X\)'s its uniforms are independent, as required for (2).

## 2. Harmonic scale for the soft-killed chain

Let \(Kf(A)=\mathbb E[p(1+e^X A)f(1+e^X A)]\), and \(q_n=K^n1\). On a single ray write \(I_n=\sum_{i=1}^n e^{-S_i}\). The identity \(A_n=e^{S_n}(A+I_n)\) telescopes the survival factors:
\[
                  q_n(A)=\mathbb E\frac{A}{A+I_n},\qquad A>0.          \tag{3}
\]
Each \(q_n\) is increasing and concave in \(A\). With \(x=\log A\ge0\), \(m_n=\min_{0\le i\le n}S_i\), the fraction in (3) is at most \(\min(1,e^{x+m_n})\) (trivial when \(m_n=0\)); integrating this latter quantity over its levels and applying [Pemantle–Peres Lemma 3.3(i)](https://arxiv.org/pdf/math/0404042#page=12) bounds it in expectation by
\[
              q_n(A)\le C(1+\log A)/\sqrt{n+1}\qquad(A\ge1).           \tag{4}
\]
Specifically, the integral is \(\int_0^\infty e^{-u}\Pr(m_n\ge-x-u)\,du\); probability bounds for a cushion smaller than one follow by monotonicity. For \(0<A<1\) use \(q_n(A)\le q_n(1)\).

Define \(h_s(A)=\sqrt{1-s}\sum_{n\ge0}s^n q_n(A)\), \(0<s<1\). Equation (4) gives \(0\le h_s(A)\le C'(1+\log_+ A)\), uniformly as \(s\uparrow1\). Increasing concavity plus the bound gives equicontinuity on every compact subinterval of \((0,\infty)\): secant slopes there are bounded by the supremum on a slightly larger compact divided by the distance to its lower endpoint. Choose one subsequence \(s\uparrow1\) with locally uniform limit \(h\) by diagonal compactness. Since \(K h_s=(h_s-\sqrt{1-s})/s\), we have \(Kh=h\): for each fixed \(A\) the integrand in \(K h_s(A)\) is dominated by \(C'(1+\log(1+e^X A))\), integrable by \(\mathbb E X_+<\infty\), and \(1+e^X A\) is strictly positive and finite. No uniformity in \(X\) or any exponential moment is needed. The limit is increasing and concave.

We show with constants independent of \(A\ge1\) that
\[
                  h(1)>0,\qquad \inf_{A\ge1}[h(2A)-h(A)]>0.            \tag{5}
\]
The walk killed upon entering \((-\infty,0)\), started at \(x\ge0\), has occupation measure
\[
 G^+(x,dy)=\int_{[0,x]} U^-(du)\,U^+(d(y-x+u)),
\]
in the sense of integrating over target intervals. Here \(U^-\) is renewal measure of strict descending ladder heights measured downwards, and \(U^+\) that of weak ascending ladder heights. To see the formula, split each contributing finite path at the **first** time it attains its minimum. Its prefix ends at a strict descending record, with drop \(u\le x\); its suffix stays nonnegative above that minimum. Reversing increments in the suffix sends this to the event that the final time is a weak ascending record, with the same final displacement. Sum the products of the independent path segment laws over both lengths; include the length-zero terms. The two renewal measures have uniformly bounded mass on unit intervals, by the first-entry renewal argument in the bouncing-rays proof. Weak increments may be zero, but their law has positive probability of an increment exceeding some fixed positive number, so their local renewal mass is finite by a negative-binomial bound, just as for strict increments.

For the target interval \([y,y+1]\), \(y\ge0\), the suffix displacement is nonnegative, so \(x-u\le y+1\) and the ancestral \(u\)-interval has length at most \(y+1\). The interval for the suffix has length at most one. Hence \(G^+(x,[y,y+1])\le C(2+y)\) uniformly in \(x\). In particular, with \(\tau_x=\inf\{i\ge1:x+S_i<0\}\),
\[
                  \sup_{x\ge0}\mathbb E\sum_{j<\tau_x} e^{-(x+S_j)}
                                <\infty.                              \tag{6}
\]
The crossing overshoots \(-x-S_{\tau_x}\) are uniformly tight by the finite-mean strict descending ladder renewal bound proved in the bouncing-rays note (also [Pemantle–Peres (3.5)](https://arxiv.org/pdf/math/0404042#page=16)).

Fix \(A\ge1\), put \(x=\log A\), and stop at \(\tau_x\). By (6), uniform overshoot tightness and oscillation, there are constants \(C_1,C_2\) independent of \(A\), and a finite time \(M_A\), such that with probability at least \(1/4\) all of the following hold: \(\tau_x\le M_A\), the pre-crossing sum \(\sum_{1\le j<\tau_x}e^{-S_j}\le C_1 A\), and \(A<e^{-S_{\tau_x}}\le C_2 A\). Indeed choose each event with probability at least \(3/4\). The time cutoff need not be uniform in \(A\).

An independent walk from zero has \(\Pr(I_\ell\le C_3)\ge c/\sqrt{\ell+1}\) for a fixed \(C_3\) and all \(\ell\). For this use [Pemantle–Peres Theorem 3.2(I), conditioned version in its remark and proof](https://arxiv.org/pdf/math/0404042#page=11) with \(f(j)=2\log(j+1)\): with probability at least \(c/\sqrt{\ell+1}\) the walk stays nonnegative through \(\ell\), and above \(f\) after a fixed \(n_f\) through \(\ell\). On that event \(I_\ell\le n_f+\sum_{j\ge n_f}(j+1)^{-2}\); one may take the next larger dyadic horizon in their proof, or decrease \(c\) for the finitely many short horizons. By the strong Markov property at the crossing, apply this to \(\ell=n-\tau_x\) on the event just constructed. It bounds the contribution after the crossing by \(C_2 A C_3\). Consequently there are \(D<\infty,c'>0\), universal over starting \(A\) for the fixed increment law, such that
\[
                      \Pr(A\le I_n\le D A)\ge c'/\sqrt{n+1}
                             \qquad(n\ge M_A).                        \tag{7}
\]
In particular \(q_n(1)\ge c''/\sqrt{n+1}\) for all sufficiently large \(n\). On the event in (7),
\[
       \frac{2A}{2A+I_n}-\frac{A}{A+I_n}
          =\frac{A I_n}{(2A+I_n)(A+I_n)}
          \ge\frac{1}{(2+D)(1+D)} .
\]
Thus \(q_n(2A)-q_n(A)\ge c'''/\sqrt{n+1}\) for \(n\ge M_A\). The normalized Abel sum of \((n+1)^{-1/2}\) over \(n\ge M_A\) has a positive limiting lower bound independent of this fixed threshold (use \(n\) between \(1/(1-s)\) and \(2/(1-s)\)). Taking our single common subsequence proves (5) for every \(A\ge1\), with a uniform lower bound on the difference. Nothing in this step asserts that the finite-\(n\) bound starts uniformly over all \(A\).

## 3. Comparison after fixed blocks and the annealed upper bound

Choose \(b>0\) with \(\Pr(X\ge b)>0\) and fixed \(k\) with \(kb\ge\log 2\). Over one annealed block of length \(k\) from \(A\ge1\), write \(Y_A=h(A_k)\) if all edges are retained, and zero otherwise. By harmonicity \(Y_A\ge0\) and \(\mathbb E Y_A=h(A)\). If all increments are at least \(b\), then \(A_k\ge2A\) and every retention probability is at least \(1-e^{-b}\). By also requiring each of the independent uniforms to lie below this constant we get an event of fixed positive probability, independent of \(A\), on which \(Y_A-h(A)\ge h(2A)-h(A)\). By (5),
\[
                \inf_{A\ge1}h(A)>0,\qquad
                \inf_{A\ge1}\mathbb E(Y_A-h(A))_+>0.                   \tag{8}
\]

Use a lattice mesh \(a>0\) so small that each of these infima exceeds \(3a\). As in §§1–2 of the bouncing-rays proof, any next-state variable of mean \(h(A)\) and spread at most \(2a\) on either side is dominated by \(Y_A\) in convex order. In particular for every bounded concave \(f\), \(\mathbb E f(Y_A)\le J f(h(A))\), where \(J\) rounds to the adjacent lattice in mean before a symmetric step \(\pm a\), kills at zero, and this rounding is independent for each outgoing edge. The finite-tree continuation functions for \(J\) are nondecreasing concave and vanish at zero, with value one at positive lattice terminal states.

Compress \(k\) levels at a time as in §3 there. For a compressed parent, condition on all original block labels \((X,U)\) up to and including the compressed children. Different continuation subtrees are independent given these labels. Each conditional failure factor is nonnegative and decreasing in the independent coordinates \(X\) and \(1-U\), by the order properties of §1 and monotonicity of the continuation probability in its initial state. Association therefore bounds the total failure probability below by the product of the separate expected failures. For one block ending at a child, its continuation probability is bounded inductively by the child's concave comparison function at \(Y_A\), taking value zero on death. By (8) and the convex-order inequality this expectation is at most the \(J\)-expectation at \(h(A)\). Sibling union and backward induction now give the identical finite-height comparison on the compressed tree. At the root, increase \(h(1)\) to the next lattice point; the rest of the comparison is simple symmetric walk with an increment-law-dependent fixed initial cushion. Take the decreasing level limit using König's lemma.

Quantitatively the simple symmetric nonnegative-ray probability with zero initial cushion is at most \(C\kappa\) on any tree: the proof of [Pemantle–Peres Theorem 5.1](https://arxiv.org/pdf/math/0404042#page=39) compares it from above with Bernoulli percolation with its one-ray probabilities \(q_n^{\rm nn}\le C/\sqrt{n+1}\), to which Lyons's capacity upper bound applies. A lattice initial cushion of \(j-1\) is handled by prepending \(j-1\) edges and paying the fixed inverse probability \(2^{j-1}\) that they are all positive; the stem only increases the common-depth kernel. The fixed \(k\)-compression increases \(\kappa\) by at most \(\sqrt k\), because a common depth \(d\) becomes \(\lfloor d/k\rfloor\). Thus the annealed retained-ray probability is at most \(C_X\kappa(T)\), which by (2) proves the upper inequality in (1).

## 4. Lower bound and classification

For clarity the matching lower estimate uses only the original paper's one- and two-ray estimates. Choose a probability measure \(\mu\) on the boundary with finite square-root energy \(I(\mu)\), and let \(\mu_N\) be its masses at level \(N\). For each \(v\) of depth \(N\), let \(E_v\) require nonnegative heights from the root and heights at least \(2\log(j+1)\) after the same fixed \(n_f\) as in §2. Its probability \(p_N\) is bounded below by \(c/\sqrt{N+1}\). If \(v,w\) have common depth \(\ell\), the common-prefix calculation of [Pemantle–Peres, (5.1)–(5.2) and the paragraph for \(B^{(f)}\)](https://arxiv.org/pdf/math/0404042#page=37) gives
\[
                  \Pr(E_v\cap E_w)
                     \le C\frac{\sqrt{1+\ell}}{N+1}.
\]
Indeed for \(\ell\le N/2\), the two suffixes have conditional probabilities at most \(C(1+S_\ell)/\sqrt{N+1}\) on a nonnegative prefix; the prefix probability is at most \(C/\sqrt{\ell+1}\) and its conditional second moment of \(1+S_\ell\) at most \(C(\ell+1)\) by their Lemma 3.3(ii). When \(\ell>N/2\) use just the one-ray bound. These old estimates include the cases \(\ell=0\) and \(v=w\).

Put \(\lambda_N(v)=p_N^{-1}\mu_N(v)\mathbf1_{E_v}\), with mass \(Z_N\) and energy \(\mathcal E_N=\sum_{v,w}B(v\wedge w)\lambda_N(v)\lambda_N(w)\) in the conditional electrical kernel. On a nonzero pair contribution the common resistance sum is bounded by the deterministic constant \(1+n_f+\sum_{j\ge n_f}(j+1)^{-2}\). Thus \(\mathbb E Z_N=1\) and \(\mathbb E\mathcal E_N\le C I(\mu)\). If \(R_{\omega,N}\) is resistance to the wired level \(N\), Thomson gives \((1+R_{\omega,N})^{-1}\ge Z_N^2/\mathcal E_N\), defining the ratio as zero for the zero measure. Cauchy–Schwarz gives
\[
                 \mathbb E[(1+R_{\omega,N})^{-1}]
                    \ge\frac{(\mathbb E Z_N)^2}{\mathbb E\mathcal E_N}
                    \ge \frac1{C I(\mu)} .
\]
Use bounded convergence as the wired levels tend to infinity and optimize over \(\mu\). This proves the claimed lower bound, which is trivial at zero capacity.

When the capacity is zero, the upper bound makes \(R_\omega=\infty\) almost surely. When it is positive, almost-sure transience is the already established Pemantle–Peres Theorem 2.1(i); equivalently their Theorem 2.2(i) produces a ray eventually above \(2\log(j+1)\), and that ray has finite total resistance. The nonconstant hypothesis is necessary: the identically zero law is the unit-resistance tree, whose criterion uses kernel \(1+|\xi\wedge\eta|\), not its square root.

**Symmetric special case and priority distinction.** The electrical percolation representation §1 and the one-ray bound (4), together with Pemantle–Peres Theorem 4.3, already give the recurrence implication when the tree is spherically symmetric, without using the harmonic-scale argument: the marginal-matched Bernoulli capacity is at most a constant times \(\kappa(T)\). Thus the advertised new mechanism and stronger scope are on general nonsymmetric trees; the symmetric conjecture also has this short reduction to prior tools.
