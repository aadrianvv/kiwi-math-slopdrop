# Fixed-city dynamics converge, but can have arbitrarily many distinct attracting equilibria

[Aldous, *Technical notes on a spatial model of city growth* (25 April 2007), §6.4, Conjecture 32(b), printed p. 40](https://www.stat.berkeley.edu/~aldous/Research/OP/cities-notes.pdf#page=40) predicts that the deterministic fixed-city area equation, for \(0<\alpha<1\) and \(\beta>2\alpha\), converges to positive weights independent of the initial weights. The convergence and positivity parts hold, but the independence from initial weights fails robustly throughout this range. In fact we show convergence for every positive ratio and construct arbitrarily many hyperbolic attracting equilibria in the balanced range, with their small-separation asymptotics and whole invariant majority regions in their basins. These are statements about the deterministic fixed-site equation, **not** the stochastic model with new cities in §2 of the notes or in [Aldous–Huang (2012)](https://arxiv.org/abs/1209.5120).

## 1. Statement and regularity

Let \(D=[0,1]^d\), \(d\ge1\), have unit Lebesgue volume. Fix \(n\ge2\) distinct sites \(x_i\in D\). Write \(\gamma=\alpha/\beta>0\), and \(p=d\gamma\). Given \(z_i>0,\ \sum_i z_i=1\), let \(A_i(z)\) be the volume of the cell where \(z_i^\gamma/|y-x_i|\) is largest. At a boundary share vector, zero-weight sites have cell volume zero. Ties between positive sites occur on a Lebesgue-null union of spheres or hyperplanes. The equation is
\[
                 \dot z_i=A_i(z)-z_i.                                  \tag{1}
\]
(For \(n=1\) the constant solution is immediate.)

**Convergence.** Every strictly positive initial share vector has a unique global solution, which converges to a single equilibrium for every \(\gamma>0\) and every distinct-site configuration. Its square-root coordinate path has finite length. When \(p<1\) all limiting shares are positive.

**Multistability.** Suppose \(p<1\). For any \(n\) distinct offsets \(\xi_1,\ldots,\xi_n\in\mathbb R^d\) and any interior \(x_*\), put \(x_i=x_*+\epsilon\xi_i\) with sufficiently small \(\epsilon>0\). For each \(i\), the open majority region \(z_i>3/4\) of positive shares is in the basin of a single equilibrium \(z^{(i)}\), which is an interior hyperbolic sink. The \(n\) sinks are distinct. Writing \(\omega_d\) for unit-ball volume and \(s=\epsilon^{d/(1-p)}\), their small shares satisfy
\[
 z_j^{(i)}
   =s\left(\omega_d|\xi_j-\xi_i|^d\right)^{1/(1-p)}+o(s)
   \quad(j\ne i),\qquad z_i^{(i)}=1-\sum_{j\ne i}z_j^{(i)}.               \tag{2}
\]
The phenomenon persists under small perturbations of the sites. In particular it does not rely on symmetric or nongeneric positions.

For local regularity of (1), put \(v_i=z_i^{2\gamma}\). An \(i,j\) comparison is the sign of the polynomial
\[
       F_{ij}(v,y)=v_j|y-x_i|^2-v_i|y-x_j|^2.
\]
At its zero set and for \(v_i,v_j>0\), direct expansion gives
\[
         |\nabla_yF_{ij}|^2=4v_i v_j|x_i-x_j|^2>0.
\]
Thus on any compact set of positive weights, the volume of \(\{|F_{ij}|\le r\}\cap D\) is \(O(r)\) uniformly as \(r\downarrow0\). To see this without any boundary smoothness assumption, finitely cover the compact joint zero set by parameter–spatial boxes where one of the \(y\)-derivatives has a fixed sign and absolute value bounded below. Fubini along that coordinate on each spatial box gives \(O(r)\); sufficiently thin slabs are contained in this cover by compactness. A comparison can change under \(v\to v'\) only in such a strip of width \(O(\|v-v'\|)\), and there are finitely many comparisons. Therefore \(A_i\) is locally Lipschitz at all positive weights, including those with equal shares, and it is continuous on the simplex, including its boundary, by dominated convergence off the sites and positive-weight ties. Since \(\sum A_i=1\) and \(A_i\ge0\), finite-time positivity follows from \(z_i(t)\ge z_i(0)e^{-t}\). Mass remains one, hence local uniqueness and continuation give the global solution.

## 2. An exact gradient and convergence all the way to the boundary

The elementary local lower bound
\[
                       A_i(z)\ge c_i z_i^p,\qquad c_i>0,                 \tag{3}
\]
comes from the ball \(|y-x_i|\le r_i z_i^\gamma\) about \(x_i\) with fixed \(r_i\le \min(1/2,\min_{j\ne i}|x_i-x_j|/4)\). Every competitor is farther than \(r_i\) there and has share at most 1. The inward orthant from \(x_i\) in the cube retains at least a \(2^{-d}\) fraction of the ball. This is the familiar protected-neighborhood argument, not the novelty of the proof. For \(p<1\), integrating \((z_i^{1-p})'\ge(1-p)(c_i-z_i^{1-p})\) shows uniform persistence of all shares. This step is also in the quantitative persistence work cited below.

Write \(q_i=\sqrt{z_i}\). Consider on \(\mathbb R^n\setminus\{0\}\) the potential
\[
 {\cal J}(q)=\int_D \log\!\left(\max_i\frac{|q_i|^{2\gamma}}{|y-x_i|}\right)\,dy .
 \tag{4}
\]
A zero numerator simply does not contribute to the maximum. Values at the sites themselves can be assigned arbitrarily. On compact subsets away from \(q=0\), the logarithm has a uniform lower bound and an integrable upper bound using the finitely many \(|\log|y-x_i||\) singularities. The potential is continuous there. At each nonzero coordinate \(q_i\), the pointwise envelope derivative off ties is \(2\gamma/q_i\) if \(i\) wins and zero otherwise; its difference quotients are bounded for \(q_i\) in a small interval away from zero by the Lipschitz bound on \(\log|q_i|\). Thus \(\partial_i{\cal J}=2\gamma A_i/q_i\) for \(q_i\ne0\), with cell weights defined using \(|q|^2\).

The potential is definable in the o-minimal structure \(\mathbb R_{\mathrm{an},\exp}\) for every real \(\gamma>0\). This needs a weight substitution **before integrating**; arbitrary definability alone does not imply closure under integrals. Use independent parameters \(v_i=|q_i|^{4\gamma}\). The function \(H(v,y)=\max_i v_i/|y-x_i|^2\) is positive semialgebraic on \(v\ge0,\ v\ne0,\ y\in D\setminus\{x_i\}\), and may be set to 1 at the sites and outside \(D\). Then \(\frac12\log H\) is constructible (a log of a positive globally subanalytic function) and integrable in \(y\) at each allowed \(v\). [Cluckers–Miller, Theorem 1.3](https://arxiv.org/pdf/0911.4373#page=3) shows that its \(y\)-integral is a constructible function of \(v\), hence definable in \(\mathbb R_{\mathrm{an},\exp}\). Composing afterwards with the definable power map gives (4).

When \(p\ge1\) we need \(C^1\) regularity also at vanishing coordinates since persistence is not assumed there. Near a point \(q_i=0,\ q\ne0\), choose \(j\ne i\) with \(|q_j|\) bounded below in a neighborhood. A point in the \(i\)-cell necessarily satisfies
\[
 |y-x_i|\le \bigl(|q_i|/|q_j|\bigr)^{2\gamma}|y-x_j|
                 \le C |q_i|^{2\gamma}.
\]
So \(A_i=O(|q_i|^{2p})\) locally uniformly, and \(\partial_i{\cal J}=O(|q_i|^{2p-1})\) at nonzero nearby \(q_i\). The mean-value theorem along the \(i\)-direction, using continuity at zero, now gives \(\partial_i{\cal J}=0\) there with continuous extension. At other, nonzero coordinates continuity of the derivative follows from continuity of the cell volume (the tie-set argument also works when other weights tend to zero). Thus (4) is \(C^1\) on the sphere neighborhood needed at all boundary points when \(p\ge1\). When \(p<1\), only its \(C^1\) interior restriction is needed by (3).

On the unit sphere and along the actual strictly positive trajectory, \(\sum A_i=1\) gives
\[
 \operatorname{grad}_{S}{\cal J}
       =2\gamma\left(\frac{A_i}{q_i}-q_i\right)_{i=1}^n,
 \qquad
          \dot q=\frac1{4\gamma}\operatorname{grad}_{S}{\cal J}.           \tag{5}
\]
The trajectory stays in a compact region of the sphere where the relevant potential is \(C^1\) and definable: take the full sphere in the boundary-regular case and a compact interior neighborhood in the persistent case. The Kurdyka–Łojasiewicz gradient inequality for \(C^1\) definable functions ([Kurdyka 1998](https://www.numdam.org/item/AIF_1998__48_3_769_0/)) applies in a definable smooth sphere chart; on a small chart the Euclidean and sphere gradients are comparable, so its desingularizing function can absorb the comparison constant.

For clarity, \({\cal J}(q(t))\) increases to a finite value \(L\). The continuous gradient along the path tends to zero: its squared norm is integrable by (5), and it is uniformly continuous because the gradient is uniformly continuous on the compact region and (5) bounds the path speed. Choose any accumulation point \(q_*\). In a chart at it, at points near \(q_*\) with \({\cal J}<L\) and close to \(L\), the gradient inequality gives \(\psi'(L-{\cal J})\|\operatorname{grad}_S{\cal J}\|\ge1\), with \(\psi\) increasing, continuous at 0 and \(\psi(0)=0\). Equation (5) then bounds the length of the path before exiting this neighborhood by \(\psi(L-{\cal J}(q(t_0)))\) from an entering time \(t_0\). Choose \(q(t_0)\) close enough to \(q_*\) and the energy gap small enough that such length cannot reach the boundary of the neighborhood. The path stays there, has finite remaining length and converges to \(q_*\). If the energy ever reaches \(L\), the path is constant thereafter by (5). This establishes convergence of \(z=q^2\). If its limit is on a face, every vanishing coordinate has zero cell volume, and at the other coordinates the zero limit gradient in (5) gives \(A_i=z_i\). The limit is therefore an equilibrium of (1).

## 3. Several robust basins at every balanced ratio

Fix \(p<1\) and \(x_j=x_*+\epsilon\xi_j\) as in the statement. On the closed majority region \(z_i\ge 3/4\), a point won by another city \(j\) must satisfy
\[
 |y-x_j|\le r_j |y-x_i|,
 \qquad r_j=(z_j/z_i)^\gamma\le3^{-\gamma}<1 .
\]
Consequently \(|y-x_j|\le r_j |x_j-x_i|/(1-r_j)\), and
\[
         A_j(z)\le B\epsilon^d z_j^p\quad(j\ne i)                        \tag{6}
\]
with a uniform constant depending on the fixed offsets and \(\gamma\). For sufficiently small \(\epsilon\), \(\sum_{j\ne i}A_j(z)<1/8\) throughout this region. On its frontier \(z_i=3/4\), one has \(\dot z_i>1/8\), so the region is positively invariant. The \(n\) regions for the different \(i\) are disjoint.

A lower bound \(A_j(z)\ge A\epsilon^d z_j^p\) for all \(j\) follows from (3) with radius a fixed constant times \(\epsilon\) since the minimum site separation is \(\epsilon\min_{j\ne l}|\xi_j-\xi_l|\). Thus at **any equilibrium** of the \(i\)-majority region lying in the positive simplex, (6) and this lower bound imply
\[
           a\le u_j:=z_j/s\le b\quad(j\ne i),
           \qquad s=\epsilon^{d/(1-p)},                                \tag{7}
\]
where \(a,b\) are fixed positive constants. All limits from positive shares there remain positive by persistence, so (7) applies to all such limits.

In the compact rescaled range (7), the candidate region where \(j\) beats \(i\) is exactly the ball with center \((x_j-r_j^2 x_i)/(1-r_j^2)\) and radius \(r_j|x_j-x_i|/(1-r_j^2)\). Here \(r_j=O(s^\gamma)\), the center shift is \(O(\epsilon s^{2\gamma})\), and the radius is \(O(\epsilon s^\gamma)\), while different sites are separated by a constant times \(\epsilon\) and are a fixed positive distance from \(\partial D\). Thus all these balls are contained in \(D\) and pairwise disjoint. In each such ball, all the other weak cities lose to \(i\), so that ball is exactly the actual \(j\)-cell up to ties. Disjointness is strict and holds on an open neighborhood in the variables used below as well. Write \(c_j=\omega_d|\xi_j-\xi_i|^d\), and \(z_i=1-s\sum_{j\ne i}u_j\). Since \(\epsilon^d s^{p-1}=1\), the exact rescaled dynamics in this neighborhood is
\[
  \dot u_j=
     c_j u_j^p
     \left(1-s\sum_{\ell\ne i}u_\ell\right)^{-p}
     \left[1-s^{2\gamma}
       \left(\frac{u_j}{1-s\sum_{\ell\ne i}u_\ell}\right)^{2\gamma}
     \right]^{-d}
      -u_j .                                                           \tag{8}
\]

At \(s=0\) this decouples into \(c_j u_j^p-u_j\), with the unique positive equilibrium \(u_j^*=c_j^{1/(1-p)}\) and Jacobian \((p-1)I\). Apply the implicit function theorem to (8) near \(u^*\), treating \(s\) and the displayed \(s^{2\gamma}\) as **independent** small parameters and only afterwards using the prescribed pair \((s,s^{2\gamma})\). This avoids any differentiability assumption on \(s^{2\gamma}\) at zero. It produces a locally unique positive equilibrium near \(u^*\); its Jacobian is close to \((p-1)I\), making it a hyperbolic sink. There cannot be another positive equilibrium in the majority region for a sequence \(\epsilon\downarrow0\): by (7) a subsequence in the fixed positive box limits to the decoupled positive equilibrium \(u^*\), contradicting local uniqueness uniformly in the parameters. This proves that the entire open majority region with positive shares converges to this sink, rather than just remaining in a trapping set. Formula (2) follows. The finite-\(\epsilon\) disjoint balls and the hyperbolic Jacobian persist for all sufficiently small perturbations of the sites, as do the uniform bounds and basin result (or equivalently take the offsets in a sufficiently small compact neighborhood of a fixed distinct tuple in the preceding argument). This permits ordinary generic site configurations.

## Priority and boundary of the claim

[Alec Kriebel, *Quantitative persistence in a fixed-city area equation* (15 October 2026)](https://aleckriebel.com/research/fixed-city-quantitative-persistence/) already proves the protected-neighborhood persistence in the planar balanced regime, credits the earlier Aldous mechanism, and uses it to disprove the \(\alpha>1,\beta>2\alpha\) collapse claim in literal Conjecture 32(a). That result explicitly does not address convergence or uniqueness. [Alper Ferudun (14 October 2026), §§4, 8](https://eulersolve.org/papers/amr-096-0023/paper.pdf#page=13) studies robust two-city noncollapse in other parameter regimes, notes the ratio incompatibility in Conjecture 32, and gives a symmetric two-city derivative from which a close-pair instability can also be inferred. Neither is claimed here as a fresh discovery. The new scope here is convergence of all positive trajectories for arbitrary finite site number, dimension and ratio, together with the arbitrarily many robust basins with hyperbolic sinks and explicit offsets for subcritical \(d\alpha/\beta<1\). In \(d=2\) this proves convergence/positivity but refutes independence of the initial shares in the exact Conjecture 32(b). No result is claimed for stochastic city founding, its exponents, or the remaining collapse classification.
