# Joint stable limits for the lower and upper space-time random-walk hull lengths

[Alsmeyer–Kabluchko–Marynych–Vysotsky, EJP 25 (2020), Remark 1.4](https://arxiv.org/pdf/1909.12322#page=3) leave joint convergence of the two hull lengths open in cases (A), centered finite variance, and (B), stable attraction with \(1<\alpha<2\). The [finite-variance companion](alsmeyer-kabluchko-marynych-vysotsky-joint-convex-hull-gaussian.md) handles case (A). Here we prove the joint case (B) with the limiting pair tied to one stable path. We also cover the arbitrary slowly varying Cauchy scale under uncentered functional attraction, resolving the gap pointed out in their [Remark 1.7](https://arxiv.org/pdf/1909.12322#page=4), which uses functional convergence only when \(a_n/n\to c\in(0,\infty)\). Their case (C), \(\alpha<1\), was already joint (Theorem 1.3). The [continuous-time Lévy majorant work of Bang–González Cázares–Mijatović (2022), §1.3](https://www.numdam.org/item/10.5802/ahl.136.pdf#page=10) does not give the centered sampled-walk pair. The individual stable energy laws below are the known marginal laws, not a new stick-breaking identification.

Let \(\xi_i\) be iid, \(S_j=\sum_{i\le j}\xi_i\), and \(L_n^-,L_n^+\) the lower and upper hull lengths of \((j,S_j)_{j=0}^n\). Assume \(0<\alpha<2\), \({\bf P}(|\xi|>x)\) is regularly varying with exponent \(-\alpha\), \(a_n\) is the corresponding stable norming (so \(n{\bf P}(|\xi|>a_n)\) is bounded above and below by positive constants eventually), and
\[
             F_n(t)=S_{\lfloor nt\rfloor}/a_n\ \Longrightarrow\ X(t)
                   \quad\text{in }D[0,1]_{J_1}
\]
for a nondegenerate stable Lévy process of index \(\alpha\), **without subtracting a linear centering**. In particular this includes the exact centered case (B), case (C), and symmetric Cauchy attraction with any slowly varying factor. It does not impose or claim a result for the genuinely skewed case at \(\alpha=1\) requiring centering.

Put \(\epsilon_n=a_n/n\), \(b_n=a_n^2/(n+a_n)\). For \(0<c<\infty\), set \(q_c(u)=(1+c)(\sqrt{1+c^2u^2}-1)/c^2\), and set \(q_0(u)=u^2/2,\ q_\infty(u)=|u|\). If \(C^-,C^+\) are the lower convex and upper concave boundaries of the closed space-time hull of \(X\) on \([0,1]\), put
\[
         G_c(X)=\left(\int_0^1q_c((C^-)'(t))\,dt,
                      \int_0^1q_c((C^+)'(t))\,dt\right).
\]
**Theorem.** Along every subsequence on which \(\epsilon_n\to c\in[0,\infty]\), jointly with \(F_n\) the scaled pair \(((L_n^--n)/b_n,(L_n^+-n)/b_n)\) converges to \(G_c(X)\), constructed with that same limiting path. Even when \(\epsilon_n\) oscillates, the bounded-Lipschitz distance of its pair law to the law of \(G_{\epsilon_n}(X)\) tends to zero. In (B), \(c=0\): the limit is the pair of convex and concave slope energies, each with a factor \(1/2\), not independent copies of the stable stick-breaking sum. The perimeter excess \(L_n^-+L_n^+-2n\) follows by adding. In (C), \(c=\infty\) recovers the known vertical total-variation limit.

## 1. A uniform stable maximal moment

We give one version that also covers the small Cauchy scale without an absolute first moment. For any \(0<p<\alpha\),
\[
       \sup_n{\bf E}\left[\frac{\max_{j\le n}|S_j|}{a_n}\right]^p<\infty.   \tag{1}
\]
By Karamata, \(n{\bf E}[\xi^2;|\xi|\le a_n]/a_n^2\) is bounded. The count of jumps above \(a_n\) is tight and their maximum divided by \(a_n\) is tight by the usual union bound and a Potter bound. Thus the sum of removed jumps divided by \(a_n\) is tight. The centered truncated sum divided by \(a_n\) is tight by its variance bound, while \(S_n/a_n\) is tight by the hypothesis. Their difference proves the deterministic bound \(n|{\bf E}[\xi;|\xi|\le a_n]|/a_n\le C\).

For \(y\ge1\) use the cutoff \(ya_n\). Potter gives \(n{\bf P}(|\xi|>ya_n)\le C_\delta y^{-\alpha+\delta}\) for small \(\delta>0\). The absolute accumulated truncated drift divided by \(a_n\) is bounded above by \(C_\delta(1+\int_1^y u^{-\alpha+\delta}\,du)=o(y)\) uniformly in \(n\), by the first deterministic bound and integration of the tail on \([a_n,ya_n]\). The variance bound at \(ya_n\), Karamata, and Kolmogorov's maximal inequality for the centered truncated increments give, together with the union bound for any removed increment, \({\bf P}(\max_{j\le n}|S_j|>ya_n)\le C_\delta y^{-\alpha+\delta}\) for all large \(y\). Finitely many small \(n\) can be included by their own regular-variation tail bounds. Integrating with \(\delta<\alpha-p\) proves (1).

## 2. Maxima integrals and tightness of steep slopes

For a path \(f\) with \(f(0)=0\), define
\[
 m_\pm(v;f)=\sup_{0\le s\le1}(\pm f(s)-vs),\qquad
 r_\pm(v;f)=\sup_{0\le s\le1}(\pm[f(1)-f(s)]-v(1-s)).
\]
For \(F_n\) take the suprema over mesh vertices. As in the Gaussian companion, by conjugate slope layer-cake and integration by parts the normalized symbol for the lower excess is
\[
 \frac{L_n^--n}{b_n}
 =(1+\epsilon_n)\int_0^\infty
        \frac{m_-(v;F_n)+r_+(v;F_n)}
             {(1+\epsilon_n^2v^2)^{3/2}}\,dv,                            \tag{2}
\]
and the upper symbol uses \(m_++r_-\). This follows from the original-time maxima formula on slopes \(w\) by \(w=\epsilon_n v\); the right sign follows by reversal in horizontal time. For each fixed compact slope interval all four suprema converge jointly under \(J_1\) to their full-path versions on \(X\). Indeed any \(J_1\) time change changes each bounded slope penalty by \(O(\|\lambda-\mathrm{id}\|_\infty)\) and endpoints converge. Passing from the step path to mesh suprema costs at most \(v/n\).

We record unweighted slope tail tightness, used when \(\epsilon_n\) is bounded. On a left endpoint block of times \(H\le j<2H\) with \(H\) dyadic, set \(W_H=\max_{j\le (2H)\wedge n}|S_j|\). The contribution of \(j\le\delta n\) to the integral of a positive maximum is bounded by the sum of the integrals of \((W_H/a_n-vH/n)_+\) over positive \(v\), namely at most \(\frac{n}{2a_n^2}\sum_{H\le\delta n} W_H^2/H\). For \(0<p<\alpha\), \(p/2<1\), subadditivity, (1) and Potter give
\[
 {\bf E}\left[\frac{n}{2a_n^2}\sum_{H\le\delta n} W_H^2/H\right]^{p/2}
 \le C\sum_{H\le\delta n}(H/n)^{p(1/\alpha-1/2-\varepsilon)}
 \le C'\delta^{p(1/\alpha-1/2-\varepsilon)}                               \tag{3}
\]
with a small \(\varepsilon>0\). Right-end reversed increments have the original law, so the same bound applies at the other end. For all remaining \(j\ge\delta n\), their positive score is zero whenever \(v>\|F_n\|_\infty/\delta\) (using the reversed sup norm for the right end). Those sup norms are tight by functional convergence. First take \(\delta\) small in (3), then take the large-slope cutoff to infinity: this gives slope-tail tightness in probability, uniformly for large \(n\) in each of the four unweighted integrals.

## 3. Identification, including all Cauchy scales

The closed hull of the graph (including limiting values at jumps) of \(X\) has unchanged support suprema. Almost surely it has single endpoint values at 0 and 1, by stochastic continuity and the Lévy convention. For its lower boundary \(C^-\) one has, deterministically,
\[
 m_-(v;X)=\int_0^1(-(C^-)'(t)-v)_+\,dt,\qquad
 r_+(v;X)=\int_0^1((C^-)'(t)-v)_+\,dt .
\]
This follows because replacing the path by its minorant does not change the appropriate affine supporting maximum, and its derivative is nondecreasing. Integrate the derivative from the endpoint up to the point where the relevant slope threshold is passed. Finite continuous convex/concave functions on the closed interval here are absolutely continuous: convexity gives finite variation and integrating their monotone derivatives to the endpoints gives the total increments. The upper-boundary identity follows by replacing \(X\) by \(-X\).

The two slope energies are finite a.s.: by [Pitman–Uribe Bravo, Theorem 1](https://arxiv.org/pdf/1011.3069#page=3), the minorant face lengths \(l_i\) in size-biased order have uniform stick-breaking law, with conditional independent increments distributed as \(X(l_i)\). The stable marginal is continuous and self-similar; lack of centering in the functional attraction gives the strict scaling \(X(t)\stackrel d=t^{1/\alpha}X(1)\). For any \(0<s<\alpha/2\), \(s<1\), the \(s\)-moment of the sum of squared slopes times face lengths is bounded by
\({\bf E}|X(1)|^{2s}{\bf E}\sum_i l_i^{(2/\alpha-1)s}<\infty\).
The sticks sum to one, and \({\bf E}\sum l_i^\beta=1/\beta\) for \(\beta>0\) by geometric summation. The same holds for the majorant by reflection. This is the known finite-energy computation (compare AKMV Lemma 3.2).

If \(\epsilon_n\to c<\infty\), apply the compact-slope joint convergence in (2), then remove the cutoff using (3). The displayed supporting identities and Tonelli give \(G_c(X)\): for \(c>0\), \(\int_0^\infty (1+c^2v^2)^{-3/2}(|u|-v)_+\,dv=(\sqrt{1+c^2u^2}-1)/c^2\), with the limit \(u^2/2\) at zero. If \(\epsilon_n\to\infty\), substitute \(w=\epsilon_n v\) in (2). The reduced weight is \((1+w^2)^{-3/2}\), integrable, and its prefactor tends to one. The support maxima at \(w/\epsilon_n\) tend to their values at zero jointly on bounded \(w\) intervals; their full envelope is given by the tight path sup norms. The limits are the vertical total variations of the two boundaries, giving \(G_\infty(X)\). Both arguments are joint with the actual \(J_1\) limit path.

Finally \(G_c(X)\) is a.s. continuous in \(c\in[0,\infty]\), by \(q_c(u)\le u^2\) for \(c\le1\) and \(q_c(u)\le2|u|\) for \(c\ge1\), and the finite slope energies just proved. Subsequence compactness in the extended scale now gives the bounded-Lipschitz approximation for arbitrary oscillation, including the slowly varying Cauchy factor. This supplies joint limits on both still-open original cases when combined with the finite-variance theorem.
