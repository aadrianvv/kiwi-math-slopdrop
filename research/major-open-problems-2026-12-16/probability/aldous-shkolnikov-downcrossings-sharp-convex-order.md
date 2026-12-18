# Sharp geometric convex-order bound for martingale downcrossings

Research draft, 18 December 2026. Proposed proof for independent review, not externally refereed.

[Aldous–Shkolnikov, *Fluctuations of Martingales and Winning Probabilities of Game Contestants*, EJP 18 (2013), no. 47, printed p. 12, Conjecture 5.2](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-18/issue-none/Fluctuations-of-martingales-and-winning-probabilities-of-game-contestants/10.1214/EJP.v18-2422.pdf#page=12) ask whether the variance of the total number \(D_{ab}\) of downcrossings of \([a,b]\) in every 0-feasible process is at most that of their geometric construction. The answer is yes, with the stronger sharp convex-order comparison and an exact variance-deficit identity. No assumption on the correlations or diffusion coefficients of the component martingales is needed. This is distinct from the exact counts in their Problem 6.1 for the specific neutral 0-Wright–Fisher diffusion. Targeted searches found no earlier proof of Conjecture 5.2 or of the convex-order statement.

Fix \(0<a<b<1\), and put \(c=b-a\), \(H=1-a\), and \(p=c/H\). A geometric random variable \(G\) here has law \(P(G=k)=p(1-p)^{k-1}\) for \(k=1,2,\ldots\).

**Theorem.** In every 0-feasible process, and in every \(\mathbf p_0\)-feasible process with all initial probabilities strictly below \(b\),
\[
          D_{ab}+1\ \le_{\rm cx}\ G .
 \tag{1}
\]
In particular
\[
 \operatorname{Var}(D_{ab})\le \frac{(1-a)(1-b)}{(b-a)^2}
  =\left(\frac{1-b}{b-a}\right)^2+\frac{1-b}{b-a},
\]
exactly the conjectured bound. The geometric law is attained in the 0-feasible class by Aldous–Shkolnikov's Proposition 5.1. Equality in the variance bound holds if and only if each activation occurs singly with zero **pre-activation excess mass above \(a\)** in the other active components; equivalently \(D_{ab}+1\) has the stated geometric law.

## 1. The active excess above the lower level

Start with a \(\mathbf p_0\)-feasible process \((M_i)\) and all components below \(b\). Let \(J_i\) be its active flag in the convention of the source: it becomes active at a hit of \(b\), inactive at the next hit of \(a\) (completing a downcrossing), and repeats. Denote its number of activations by \(U_i(t)\). For a finite set \(I\) of indices write
\[
 W_I(t)=\sum_{i\in I}J_i(t)(M_i(t)-a),\qquad
 L_I(t)=\sum_{i\in I}\int_0^t J_i(s-)\,dM_i(s),\qquad
 U_I(t)=\sum_{i\in I}U_i(t).
\]
The lower-level subtraction is decisive: an activation jumps \(W_I\) up by \(c\) per activated component, but a deactivation at \(a\) makes **no jump**. Thus
\[
                 W_I=L_I+cU_I,\qquad 0\le W_I\le H.                 \tag{2}
\]
The upper bound holds since a nonempty active set has a subtraction of at least one \(a\) from total mass at most one. Each coordinate has finitely many alternations before the almost-sure finite fixation time, by continuity and the positive level gap. \(L_I\) is a continuous square-integrable martingale up to infinity: the integrands are bounded and each \(M_i\) is a bounded continuous martingale. Endpoint choices for the integrands do not change the integrals, since the switches are countable and continuous brackets have no atoms.

At fixation there is one winner and only its flag is active. Let \(P_I=\sum_{i\in I}p_{0,i}\), the probability the winner belongs to \(I\). Thus \(W_I(\infty)=H\mathbf1_{\{\mathrm{winner}\in I\}}\), and because \(E L_I(\infty)=0\), (2) gives \(E U_I(\infty)=HP_I/c\). Every activation except the winner's final one has a subsequent downcrossing. Monotone summation over all labels gives \(U(\infty)=D_{ab}+1<\infty\) almost surely and \(E U(\infty)=H/c=EG\).

## 2. Geometric comparison for every convex test

It suffices to use the nonnegative stop-loss tests \(\phi(n)=(n-k)_+\), \(k\ge0\) an integer, together with equality of means: discrete convex functions are affine plus nonnegative combinations of these tests. Let \(g(n)=E\phi(n+G)\), and define for \(n\) a nonnegative integer and \(0\le x\le H\)
\[
             B(n,x)=\frac{x}{H}\phi(n)+\left(1-\frac{x}{H}\right)g(n).
\]
This is the value of the test when a future count is zero with probability \(x/H\) and an independent geometric count otherwise. The geometric recursion gives \(B(n,0)=B(n+1,c)\). For \(0\le x\le H-c\), it follows that
\[
 B(n+1,x+c)-B(n,x)
    =\frac{x}{H}\big(\Delta\phi(n)-E\Delta\phi(n+G)\big)\le0,          \tag{3}
\]
since the discrete derivative of \(\phi\) is nondecreasing. If several activations occur simultaneously, apply (3) successively at the intermediate values \(x+jc\) between the original and final values; by (2) they all lie in \([0,H]\).

Between jumps of \(U_I\), the function \(B(U_I,W_I)\) is affine in the continuous martingale increment \(dL_I\). Its slope in \(x\) is bounded in modulus by \(EG/H=1/c\), using that \(\phi\) is 1-Lipschitz. Equation (3) says that its jumps at activations are nonpositive. Consequently \(B(U_I,W_I)\) is a nonnegative supermartingale starting at \(g(0)=E\phi(G)\); one may equivalently apply the finite-variation chain rule in \(U_I\) and the stochastic integral in \(L_I\). Since \(B(n,x)\ge\phi(n)\), Fatou at fixation gives \(E\phi(U_I(\infty))\le E\phi(G)\). Monotone convergence over \(I\) gives the comparison for \(U=D_{ab}+1\). This argument allows arbitrary joint martingale laws; in particular no sign is presumed for any pairwise covariation.

## 3. Exact variance deficit and equality

The same active excess also gives the following identity, independent of the convex test argument:
\[
 H(1-b)-c^2\operatorname{Var}(D_{ab})
   =2c\,E\!\int_0^\infty W(t-)\,dU(t)
       +c^2 E\!\sum_t \Delta U(t)(\Delta U(t)-1),                    \tag{4}
\]
where \(W\) and \(U\) are the full active excess and activation count. For a finite \(I\), apply Itô's formula to (2). The stochastic integral of the bounded \(W_I(t-)\) against \(L_I\) has zero mean. At fixation \(E W_I^2=H^2P_I\), and \(E U_I=HP_I/c\) as above. Hence
\[
 H(1-b)P_I-E L_I(\infty)^2
   =2c\,E\!\int W_I(t-)\,dU_I(t)
       +c^2 E\!\sum_t \Delta U_I(t)(\Delta U_I(t)-1).
\]
One can first apply Itô at finite times and let time increase to infinity; all terms on the right are nonnegative, and \(L_I\) is square integrable. This implies the \(L^2\) tail bound \(E L_I(\infty)^2\le H(1-b)P_I\), valid for every finite subset. Thus the sum of the terminal integrals converges in \(L^2\) over increasing finite subsets, and its value is
\[
 L(\infty)=H-cU(\infty)=1-b-cD_{ab}.
\]
The terms on the right of the subset identity increase to the full terms, since \(W_I\) and the jump counts are nonnegative and increasing in \(I\). This gives (4). Its nonnegative terms vanish exactly when each activation is single and \(W(t-)=0\) there. Finally (1) and equality of means imply that equality of variances forces equality of the laws: for an integer-valued \(U\ge0\),
\[
 E[U(U-1)]=2\sum_{k\ge1}E[(U-k)_+],
\]
and all the individual stop-loss inequalities must therefore be equalities if their sums agree.

## 4. Transfer to the zero entrance

In the original definition, at any positive time the countable continuous paths have sum one. This makes their maximum continuous on \((0,\infty)\): at a given time retain a finite subset with mass \(>1-\epsilon\), and near it the other paths have total mass at most \(2\epsilon\) by continuity of the finite sum. The maximum tends to zero at the entrance by the defining assumption. At the first time the maximum reaches \(b/2\) we therefore have a strictly positive finite stopping time, all masses are below \(b\), and no activation has happened. Eventual fixation gives finiteness. Conditional on the ranked masses, the restarted labeled family is an ordinary \(\mathbf p_0\)-feasible process by [the source's formula (3.2), printed p. 6](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-18/issue-none/Fluctuations-of-martingales-and-winning-probabilities-of-game-contestants/10.1214/EJP.v18-2422.pdf#page=6). All the proofs above apply conditionally, with the same mean and the same geometric comparator. Averaging proves (1) and (4) for the exact 0-feasible class. For sharpness choose \(b_0\le b\) in [their Proposition 5.1](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-18/issue-none/Fluctuations-of-martingales-and-winning-probabilities-of-game-contestants/10.1214/EJP.v18-2422.pdf#page=12).

The same mechanism at \(a=0\) gives the geometric convex-order domination of \(N_b\): each losing activated component later reaches zero, the winning component is the only final activation not followed by a visit to zero, and \(U(\infty)=N_b\). This strengthens the variance comparison for \(N_b\) in their Corollary 1.3(c); the sharp geometric comparator itself is their construction.