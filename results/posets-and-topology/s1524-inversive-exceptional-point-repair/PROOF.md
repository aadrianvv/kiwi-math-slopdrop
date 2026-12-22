# Pair-sensitive exceptional-point criterion for inversive completion

The [exceptional-points gluing theorem](inversive-plane-exceptional-points.md) has a pair-sensitive variant. Retain its assumptions \(0\le b\le q\), a completable derived affine plane at every good point, and \(e_x+e_y+b\le q+1\) for distinct good points. For a bad pair \(y,z\), let
\[
 h_{yz}=q+1-\#\{\text{original circles containing }y,z\}.
\]
This is nonnegative by original triple linearity: there are \(q^2-1\) possible third points and each circle through the pair uses \(q-1\) of them.

For \(b\ge2\), the sufficient cubic inequality in that theorem may be replaced by
\[
 \sum_{\{y,z\}\subseteq B}
 \min\left\{
   \left\lfloor\frac{q(b-2)}{q+1-b}\right\rfloor,
   \left\lfloor\frac{(b-2)h_{yz}}{q+1-b}\right\rfloor
 \right\}<\binom{q+1}{2}.
 \tag{1}
\]
For \(b<2\) no bad pair condition is needed. In particular for fixed \(D\) and \(0<\alpha<1\) with \(D\alpha^3<1-\alpha\), arbitrarily deficient vertices in a set of size \(b\le\alpha q\) can be exempted, provided every bad pair has \(h_{yz}\le D\). This genuinely allows a linear-size exceptional set, but uses pair information not assumed in the cubic theorem.

**Proof.** Glue the candidates at good points exactly as in §1 of the companion, obtaining a family with exact coverage on every triple meeting the good set. For a bad pair let \(N_{yz}\) be the number of added candidates through it, and \(d_{yz}\) its total pair multiplicity minus \(q+1\); then \(d_{yz}=N_{yz}-h_{yz}\). Each of the added candidates through this pair supplies at least \(q+1-b\) *distinct good* missing third points, and no two candidates can share a good third point after gluing. Since the original missing third-point count is exactly \((q-1)h_{yz}\),
\[
 N_{yz}(q+1-b)\le(q-1)h_{yz},
 \qquad
 d_{yz}\le\left\lfloor\frac{(b-2)h_{yz}}{q+1-b}\right\rfloor .
\]
The lower bound \(d_{yz}\ge0\), the worst-case upper bound in (1), and the fact their sum is a nonnegative multiple of \(\binom{q+1}{2}\) all remain as in §2. Thus (1) forces all pair multiplicities exact, and the degree-based repair of §3 finishes including uniqueness. For the linear-size corollary the sum in (1) is at most \(\binom b2 D(b-2)/(q+1-b)\); the displayed strict inequality for \(\alpha\) beats \(\binom{q+1}{2}\) at large \(q\). \(\square\)
