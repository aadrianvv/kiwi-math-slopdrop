# Stationary heavy traffic for first-buffer-first-served reentrant lines

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

[Dai, Ji and Miyazawa (DJM), v3, introduction and §4.3](https://arxiv.org/pdf/2404.13651v3) ask whether steady-state convergence holds for reentrant lines under first-buffer-first-served (FBFS) priorities. They exhibit an FBFS example whose reflection matrix is not tight in the algebraic sense. We prove convergence **without** requiring the linear system to have a unique solution among all monotone arrays. Actual limiting probabilities satisfy more than monotonicity.

References to equations and assumptions below are to [Braverman, Dai and Miyazawa (BDM), 2023 preprint](https://arxiv.org/pdf/2302.05791), [published in 2025](https://doi.org/10.1287/stsy.2023.0011). We use their asymptotic BAR calculation up through (7.13), not their final tightness assumption. BAR means basic adjoint relationship.

A [separate pathwise argument](FINITE-SECOND.md) treats finite second moments and possibly singular covariance under its own stationary-process hypotheses.

## 1. Statement

Consider a finite reentrant line with an external renewal stream into class 1. Each job visits classes $1,\ldots,K$ in order, once each, at specified single-server stations $s(k)$, and then departs. At each station use preemptive-resume static priorities, earlier classes always ahead of later classes, head of line within class. Use BDM's independent primitive sequences with fixed unitized laws, finite $(2+\delta)$ moments for some $\delta>0$, and their affine heavy-traffic scaling (5.4)–(5.8). In particular the arrival rate $\lambda^{(r)}$ tends to $\lambda>0$, service means tend to $m_k>0$, and at each station
$$
              \lambda^{(r)}\sum_{s(k)=i}m_k^{(r)}
                    =1-rb_i+O(r^2),\qquad b_i>0 .
$$
As in BDM Corollary 5.1, assume the interarrival law is unbounded and spread out in the sense of Dai (1995) and the reduced diffusion quadratic form (5.19)–(5.21) is positive definite. It suffices throughout to take sufficiently small $r>0$.

Let $L$ consist of the **last** class at each station and let $H$ be the others. Let $Z^{(r)}$ be stationary counts. With $R$ defined by (5.15)–(5.18), the conclusion (5.10) holds:
$$
                  (rZ_L^{(r)},rZ_H^{(r)})\Rightarrow (Z_L^*,0).
$$
The low limit is the unique stationary distribution of the reflecting Brownian motion specified by BDM (4.2), (5.19)–(5.21), with reflection matrix $R$ and drift $-Rb$. To avoid any factor-of-two convention, the quadratic term used in its BAR is exactly $q(\theta_L,\theta_H)$ in (7.13).

## 2. A probability lemma

Let $R$ be lower triangular with positive diagonal, $b>0$. Write $N=\{1,\ldots,d\}$ and suppose $\mu,\mu_1,\ldots,\mu_d$ are probability laws on the compactification $[0,\infty]^d$. Assume $\mu_j\{x_j=0\}=1$. For $\theta\le0$ let $\phi,\phi_j$ be their Laplace transforms using $e^{0\cdot\infty}=1$, $e^{-c\infty}=0$ for $c>0$, coordinate by coordinate. Suppose
$$
 Q(\theta)\phi(\theta)+
       \sum_j b_j\langle\theta,R_{\cdot j}\rangle
                    (\phi_j(\theta)-\phi(\theta))=0              \tag{1}
$$
for every $\theta\le0$, where $Q$ is quadratic homogeneous. Then **all these probabilities give mass one to the finite orthant**.

Indeed, let $x_D$ be the probability under $\mu$ that every coordinate in $D$ is finite, and define $x_D^{(j)}$ similarly for $\mu_j$. Put $\theta=-\epsilon c$ for $c$ strictly positive on $D$, zero elsewhere. Divide (1) by $-\epsilon$ and let $\epsilon$ decrease to zero. Bounded convergence and variation of the positive entries of $c$ give
$$
                 \sum_j R_{ij}b_j(x_D^{(j)}-x_D)=0
                                  \qquad (i\in D).               \tag{2}
$$
In particular, with $[k]=\{1,\ldots,k\}$, triangularity and invertibility on each prefix imply
$$
                      x_{[k]}^{(j)}=x_{[k]}\qquad(1\le j\le k).  \tag{3}
$$
Induct on $k$. Assume $x_{[k-1]}=1$, automatic at $k=1$. By (3) we have this same prefix probability one for every boundary law with $j<k$. Consequently
$$
 x_{\{k\}}=x_{[k]},\qquad
 x_{\{k\}}^{(j)}=x_{[k]}^{(j)}=x_{[k]}=x_{\{k\}}\qquad (j<k).
$$
The row $k$ equation of (2) on the singleton now reduces to $R_{kk}b_k(1-x_{\{k\}})=0$, since the $k$th boundary law has coordinate $k$ zero. This proves $x_{[k]}=1$ and completes the induction. Equation (3) for the full set gives the boundary conclusion. The key use of actual probabilities is that adjoining a probability-one event does not change a probability. Monotonicity alone would not give that equality.

## 3. The FBFS matrix

Number stations by increasing last visit $\ell_1<\cdots<\ell_d$ along the route. In BDM notation $A=(I-P^\top)\operatorname{diag}(1/m)(I-B)$, where $B$ points from each class to its immediately higher-priority neighbor at the same station. Hence
$$
 (A^{-1})_{\ell_i,\ell_j}
 =\left[(I-B)^{-1}\operatorname{diag}(m)(I-P^\top)^{-1}\right]_{\ell_i,\ell_j}
 =\sum_{\substack{k\ge\ell_j\\s(k)=i}}m_k.                      \tag{4}
$$
The row of $(I-B)^{-1}$ at $\ell_i$ selects all classes at $i$, and the route inverse selects the suffix starting at $\ell_j$. The resulting $L,L$ block is lower triangular with diagonal $m_{\ell_i}>0$. Since $A$ is invertible, so is $A_{HH}$ by the complementary minor identity, and the Schur complement $R$ is the inverse of (4). This is also the specialization of DJM Proposition 4.1. Thus $R$ is lower triangular with positive diagonal. It is completely $\mathcal S$: for any principal submatrix choose a strictly positive vector recursively so each new coordinate dominates the preceding row contributions. No assertion of algebraic tightness is used.

## 4. Applying the asymptotic BAR

We detail what is imported to distinguish this argument from an invocation of a theorem with an unmet hypothesis.

* Stability for each sufficiently small $r$ follows by the same fluid criterion used in BDM Corollary 5.1: [Dai and Weiss, Theorem 4.3](https://people.orie.cornell.edu/jdai/publications/daiWeiss96.pdf#page=10) is the FBFS case; then use [Dai (1995), Theorem 4.1](https://people.orie.cornell.edu/jdai/publications/dai95a.pdf). The steady-state high-priority moment bound for FBFS is the FBFS application of [Cao, Dai and Zhang (2022)](https://doi.org/10.1007/s11134-022-09864-6), also noted explicitly in BDM's introduction, p. 3. Thus BDM Assumptions 5.1–5.4 hold. Alternatively the result applies directly under those four assumptions.
* For each $r$ take the unconditional law of $rZ^{(r)}$ and all its conditional laws given $Z^{(r)}_{H(k)}=0$ as in (6.39); $H(k)$ consists of the classes at that station with priority at least that of $k$. In particular a boundary law for $k=\ell_j$ puts probability one at zero in coordinate $\ell_j$. These events have positive probability at subcritical loads. From every sequence $r\downarrow0$ extract simultaneous weak limits on the **compact** product $[0,\infty]^K$. This achieves the extraction (7.9) including every face of the closed negative orthant: for each fixed vector of arguments the exponential extended as in §2 is continuous. Taking high arguments zero uses only the low-count transforms, unaffected by truncating high coordinates.
* The calculation in BDM §§7–8 through Lemma 7.3 yields (1) for the low marginals of these limits. Although Proposition 7.1 and Lemma 7.3 are stated under the blanket assumptions of the main theorem, the argument through (7.13) does not use the algebraic tight-system condition. Specifically the prelimit expansion (7.1) and its proof in §8 use the primitive assumptions, stationarity and high moment control; Steps 2–5 expand it and pass to low-coordinate transforms using (7.10). In Step 6 the matrix requirement for the test directions (7.37)–(7.38) and (5.20) is invertibility of $A_{HH}$, verified in §3 above. This yields (7.13) for all $\theta_L\le0$, including coordinates equal to zero. The tight-system assumption enters in obtaining full mass via Lemma 4.2 and Appendix A **after** this relation. We replace precisely that argument by §2.

The resulting low measures and their boundary measures are genuine probabilities on the finite orthant. By BDM Lemma 4.1, complete $\mathcal S$ and the nondegenerate quadratic form now identify the unique stationary law from (1). All subsequences give the same law, so the low stationary vectors converge. Assumption 5.4 gives $rZ_H^{(r)}\to0$ in probability, completing the joint statement.

In particular the non-tight FBFS matrix in DJM Example 4.1 is not an obstruction to this limit under the stated hypotheses. The proof addresses steady-state convergence; it does not turn that example into an algebraically tight matrix.
