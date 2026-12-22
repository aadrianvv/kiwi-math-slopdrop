# Exact scalar defect in concave unitary subadditivity
Research draft, 19 December 2026. Finite positive semidefinite matrices. The old yes/no answer is prior; the result here is the exact universal correction and corresponding classification of every concave function.

**Source and priority.** Bourin–Lee, *Unitary orbits of Hermitian operators with convex or concave functions*, [Remark 3.13](https://arxiv.org/pdf/1109.2384#page=19), Bourin–Harada–Lee, *Subadditivity inequalities for compact operators*, [Question 1.3, the finite matrix clause on printed p.26](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/223D29F61734BD21EA58FE540B333224/S0008439500007438a.pdf/div-class-title-subadditivity-inequalities-for-compact-operators-div.pdf#page=2), and Audenaert–Kittaneh, *Problems and conjectures in matrix and operator inequalities*, [Problem 4, printed p.17](https://www.impan.pl/shop/en/publication/transaction/download/product/111309#page=3), ask whether monotonicity can be omitted from unitary-orbit subadditivity of concave f with f(0) ≥ 0. Teng Zhang, [arXiv:2602.01463, Question 1.6 and its explicit answer in §2](https://arxiv.org/pdf/2602.01463#page=11), already answered no via f(t)=t−t² and two rank-one projections. [The MI-26 note](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-inequalities-and-norms/MI-26/README.md) records the same negative answer with a rational Lean-certified example. We generalize that obstruction and match it with an upper bound from the convex orbit inequality. The adjacent two-sided Problem 5 is not addressed; compare [Aouichaoui–Lee](https://arxiv.org/abs/2609.20094).

## 1. Exact theorem

Let f:[0,∞)→R be finite-valued and concave, c=f(0), and k≥2. Define b_k(f) to be the least **real** b for which, in every finite dimension and for every positive semidefinite tuple A_1,…,A_k, there exist unitaries U_i with
\[
 f\!\left(\sum_i A_i\right)\preceq
 \sum_i U_i f(A_i)U_i^* + b I.                                    \tag{1}
\]
Then
\[
 b_k(f)=
 \begin{cases}
  -(k-1)c, & f\ \text{nondecreasing},\\[2pt]
  \sup_{t\ge0} f(t)-kc, & f\ \text{not nondecreasing}.
 \end{cases}                                                     \tag{2}
\]
The supremum in the second line is finite. The same formula holds over the reals with orthogonals. No continuity at t=0 is required.

In particular, when c≥0, the uncorrected k-fold inequality holds for all positive semidefinite tuples exactly when f is nondecreasing or \(\sup_{t\ge0}f(t)\le kc\). At c=0 this consists precisely of the nondecreasing and the nonincreasing concave functions. The least nonnegative correction is \(\max(0,b_k(f))\). Both the positive defect and the failure of uncorrected subadditivity are determined already by two nonzero, equally scaled rank-one projections in dimension two (the remaining arguments are zero); in the zero-peak or nondecreasing cases all zero inputs give sharpness.

## 2. Orbit inequality used in the proof

We use the nondecreasing convex superadditivity and concave subadditivity of Aujla–Bourin, [arXiv:math/0601757, Theorem 2.1 and (1)](https://arxiv.org/pdf/math/0601757#page=3), published in *Linear Algebra and its Applications* 424 (2007), 25–35. Here is the short simultaneous finite-fold argument, also valid at a discontinuous endpoint for the concave version.

Let S=Σ_i A_i, P be its support projection, S^{+1/2} the inverse of S^{1/2} on P and zero on its kernel, and C_i=A_i^{1/2}S^{+1/2}. Then \(C_i S C_i^*=A_i\), and \(\sum_i C_i^*C_i=P\), so each C_i is a contraction. For nondecreasing convex h with h(0)=0, scalar Jensen on the spectral weights of \(C_i^*x\) (the missing mass is placed at 0) gives, for unit x,
\[
 h(\langle A_i x,x\rangle)\le \langle C_i h(S)C_i^*x,x\rangle.
\]
Use the span of the n−j+1 bottom eigenvectors of \(C_i h(S)C_i^*\). Monotonicity then bounds the jth decreasing eigenvalue of h(A_i) by that of \(C_i h(S)C_i^*\), via the min–max formula for \(A_i\). Also \(C_i h(S)C_i^*\) has the same eigenvalues as \(h(S)^{1/2} C_i^* C_i h(S)^{1/2}\), since both arise as \(XX^*\) and \(X^*X\) for the same square matrix. Matching ordered eigenvectors gives a unitary with
\[
 U_i h(A_i)U_i^*\preceq h(S)^{1/2} C_i^* C_i h(S)^{1/2}.
\]
Their sum is \(\preceq h(S)\). For nondecreasing concave h with h(0)=0, use reversed Jensen, top j eigenvectors, and the max–min formula to reverse all these inequalities. In both cases h≥0 by normalization. All steps use orthogonals for real inputs.

## 3. Proof of the exact bound

Put g=f−c. If g is nondecreasing, §2 gives (1) with b=−(k−1)c. Taking all A_i=0 shows optimality. Otherwise some forward secant of g has negative slope, and concavity bounds g eventually by the continuation of that secant. Thus g(t)→−∞ and \(M=\sup_{t\ge0}g(t)\) is finite and nonnegative. Finiteness near 0 follows from the interior secant between 1 and 2, which bounds g from above on (0,1).

Write g=u−v, where \(0\le u\le M\) and v is convex nondecreasing with v(0)=0. To see the decomposition, if the maximum is attained at a positive t_0, put u=g up to t_0 and u=M thereafter. Concavity gives g≥0 before t_0 and g nonincreasing after t_0; \(v=u-g\) is zero up to t_0, then convex nondecreasing starting at zero, hence convex on the full half-line. If M=0, g is nonincreasing since for 0<s<t, \(g(s)\ge (s/t)g(t)\ge g(t)\); take u=0. In the remaining case the supremum can be approached only at 0+, and \(g(t)\to M\) as t↓0 by the finite one-sided limit for concave functions. Concavity makes g nonincreasing on (0,∞): for any 0<s<t choose a point r<s with g(r)>g(s), and compare the two secants. Set u(0)=0, u(t)=M for t>0, and v=u−g. Convexity at 0 follows by continuity of v there.

Choose §2's unitaries for v. Since u(A_i)≥0 and \(u(S)\preceq MI\),
\[
 g(S)=u(S)-v(S)
 \preceq MI-\sum_i U_i v(A_i)U_i^*
 \preceq MI+\sum_i U_i g(A_i)U_i^* .                               \tag{3}
\]
After replacing g by f−c, this gives the second line of (2) as an upper bound.

If M=0, the all-zero tuple gives equality in the universal bound. If M>0, continuity on (0,∞) and g(t)→−∞ give R>0 with g(R)=0 and g(s)>0 for some 0<s<R. The negative secant from s to R ensures g≤0 to the right of R, so \(\sup_{0<t<R}g(t)=M\). For any such t, take real rank-one orthogonal projections P,Q on two lines with absolute inner product \(1-t/R\); then the two eigenvalues of \(R(P+Q)\) are t and 2R−t (trace and determinant, or the sum and difference of the two generating unit vectors). Set A_1=RP, A_2=RQ and the remaining A_i=0. Because f(R)=f(0)=c, every f(A_i)=cI regardless of conjugation. Testing (1) on an eigenvector of \(R(P+Q)\) for t forces \(b\ge f(t)-kc\). Take t approaching the supremum from within (0,R). This includes a maximizing sequence t↓0 when the endpoint jumps. This proves sharpness.

For comparison, in dimension one the normalized scalar g is always subadditive by concavity along each segment from 0 to Σ a_i. Thus any positive excess over the scalar bound in (2) is specifically noncommutative, despite being witnessed in dimension two.