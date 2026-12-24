# Single crossings of almost affine subharmonic functions

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r534.md). This is not peer review or formal verification.

Proposed proof, independently reviewed internally; not externally refereed. [Eremenko, *Problems of potential theory arising in the value distribution theory of meromorphic functions* (2008), Problem 2](https://www.math.purdue.edu/~eremenko/dvi/potvd.pdf#page=1) asks whether, for subharmonic functions tending uniformly to $x$ in the square, the negative components other than the one containing $-1/2$ can meet every horizontal segment. The answer is **no**. We prove a quantitative local result which only needs integral closeness and also works in higher dimensions. The potential-theoretic question is our target here; we do not assume or prove a separate reduction to the entire-function problem mentioned in the source. The date refers to this exact accessible formulation, not necessarily the first posing. Eremenko also lists an earlier [1994 contribution to a workshop problem collection](https://link.springer.com/chapter/10.1007/978-94-011-1138-6_34), pp. 464–466; those pages were not available for an exact wording comparison.

For related potential estimates, [Cufí and Verdera](https://arxiv.org/abs/1605.03388) establish capacitary differentiability, and [Verdera, §4](https://arxiv.org/pdf/1812.11419#page=11) and [Ambrosio, Ponce and Rodiac](https://arxiv.org/abs/1810.03924) establish vanishing assertions for the absolutely continuous part of the Laplacian on level sets. These are different from controlling every point on the remaining parallel rows after a quantitatively small set of transverse parameters has been discarded.

## 1. The local estimate and the square

Write $Q_b=(-b,b)^d$, $d\ge2$, and use coordinates $z=(x,t)\in\mathbb R\times\mathbb R^{d-1}$. Suppose $u$ is subharmonic on $Q_1$ and
$$
 \varepsilon=\|u-x\|_{L^1(Q_1)}
$$
is sufficiently small depending on $d$. Then, except on a set of transverse parameters $t\in[-1/2,1/2]^{d-1}$ of outer measure at most $C_d\varepsilon$, there exists $g(t)\in(-1/4,1/4)$ such that
$$
 u(g(t),t)=0,\qquad
 |u(x,t)-(x-g(t))|\le\tfrac12|x-g(t)|\qquad (|x|\le1/2).
 \tag{1}
$$
In particular the crossing is unique on this interval.

For Eremenko's problem take $d=2$ and $u=u_k$. For large $k$, uniform convergence ensures that $x\le-1/2$ belongs to the negative set throughout the square, and $x\ge1/2$ is disjoint from it. By (1), on all but a set of lengths tending to zero among $|t|\le1/2$, every negative point on that entire row can be joined horizontally to $(-1/2,t)$ inside the negative set, and then vertically to $(-1/2,0)$. This precludes the property in Problem 2.

The proof below extracts a Lipschitz graph only **after** selecting a disjoint family of bad scales. No regularity or even measurability of a choice of zeros is needed.

## 2. Potentials and projected densities

Use the fundamental solution $\Phi$ of $\Delta$ with
$\nabla\Phi(z)=z/(|\mathbb S^{d-1}|\,|z|^d)$: it is $(2\pi)^{-1}\log|z|$ in dimension two and $-|z|^{2-d}/((d-2)|\mathbb S^{d-1}|)$ otherwise. Put
$$
 \mu=(\Delta u)|_{Q_{3/4}},\qquad v=\Phi*\mu.
$$
The positive measure $\mu$ has mass at most $C_d\varepsilon$ by testing $\Delta(u-x)$ against a nonnegative smooth cutoff equal to one on $\overline Q_{3/4}$ and supported in $Q_1$. Thus $\|v\|_{L^1(Q_1)}\le C_d\varepsilon$ by local integrability. In $Q_{3/4}$ we have
$$
 u=x+h+v,\qquad h\ \text{harmonic},\qquad
 \sup_{\overline Q_{1/2}}(|h|+|\nabla h|)\le C_d\varepsilon.
 \tag{2}
$$
Indeed, the representation is distributional by Weyl's lemma. The integral defining the potential is its subharmonic representative: the kernel is locally bounded above uniformly on the compact support of the measure, so upper semicontinuity follows by reverse Fatou and the submean inequality follows by integration. Both representatives equal the limit of their shrinking ball means, even at points of value \(-\infty\), giving pointwise equality. The estimate follows from the interior bounds for harmonic functions.

Fix a small constant $\eta>0$, depending only on $d$, to be chosen. Discard all $t$ for which
$$
 \sup_{s>0}s^{1-d}\mu\{(y,t'):|t'-t|\le s\}>\eta.
$$
By the maximal inequality applied to the projected measure, the discarded set has measure at most $C_d\varepsilon/\eta$. Call the other parameters admissible. On **every** point $z$ of a row with admissible parameter,
$$
 \mu(B(z,s))\le\eta s^{d-1}\qquad(s>0).
 \tag{3}
$$
In particular $v$ is continuous along such a row and $|v|\le C_d\eta$ there in $\overline Q_{1/2}$. Indeed (3) bounds the absolute integral over radius $s<1/2$ by $C_d\eta s$ for $d>2$, or $C\eta s(1+|\log s|)$ for $d=2$, uniformly along the row, by summing dyadic shells; the remaining bounded-scale integrals are controlled by (3) or the total mass. Thus for small $\eta,\varepsilon$ every admissible row under consideration has a zero in $(-1/4,1/4)$ by (2).

## 3. The field and two estimates

Take a nondecreasing smooth cutoff $\chi$ equal to zero on $[0,1]$ and one on $[2,\infty)$. Put
$$
 F_s(z)=\int\chi(|z-a|/s)\nabla\Phi(z-a)\,d\mu(a).
$$
We will use the classical weak bound on Lipschitz graphs: if $\Sigma$ is a graph over the transverse plane with Lipschitz constant at most $1/2$, then
$$
 \mathcal H^{d-1}\{z\in\Sigma:\sup_{s>0}|F_s(z)|>\tau\}
 \le C_d\|\mu\|/\tau .
 \tag{4}
$$
For example, this follows directly from [Albert Mas, *Variation for singular integrals on Lipschitz graphs: $L^p$ and endpoint estimates*, Theorem 1.4](https://arxiv.org/pdf/1110.0633#page=3). Use graph dimension $d-1$, slope less than one, variation exponent $3$, the components of the odd smooth kernel $\nabla\Phi$, and the finite ambient measure $\mu$, not a restriction to the graph. Hard truncations tend to zero at infinite scale, so their maximal function is bounded by variation, and the displayed smooth truncation at scale \(s\) is their average against \(\chi'(u)\,du\) at scales \(us\), \(1<u<2\). In the plane see also [Mattila–Melnikov (1994)](https://doi.org/10.1090/S0002-9939-1994-1160305-3).

For $z,z'$ on admissible rows, $\ell=|z-z'|>0$, we have
$$
 |v(z')-v(z)-(z'-z)\cdot F_{2\ell}(z)|
 \le C_d\eta\ell .
 \tag{5}
$$
In fact on $|z-a|>4\ell$ the Taylor remainders are bounded by $C_d\ell^2|z-a|^{-d}$, whose integral is $O_d(\eta\ell)$ by (3) and dyadic shells. Inside that ball the cutoff gradient term costs at most $C_d\ell\ell^{1-d}\mu(B(z,4\ell))$. For the difference of the potentials, both endpoints have (3) and the integration is within $5\ell$ of each. For $d>2$ integrate $C_d|z-a|^{2-d}$ and its counterpart at $z'$; in dimension two subtract the same constant $(2\pi)^{-1}\log\ell$ from **both** logs first. Summing the inner shells then costs $C_d\eta\ell$ also in dimension two.

If only $z$ is on an admissible row, then
$$
 |F_s(z')-F_s(z)|\le C_d\eta \quad\text{for } |z-z'|\le2s .
 \tag{6}
$$
Indeed the translated kernels are bounded by $C_d s^{1-d}$ within $4s$ of $z$, and their difference elsewhere by $C_d s|z-a|^{-d}$. Again use (3).

## 4. Stopping at the last bad scale

Fix $\tau=1/10$. Take $\eta$ and then $\varepsilon$ so small that the errors in (2), (5) after division by $\ell$, and (6) are each less than $\tau/4$, and the zero existence assertion above holds. For every zero $z=(x,t)$ in $\overline Q_{1/2}$ with admissible $t$ and $\sup_s |F_s(z)|>\tau$, let $s_z$ be the largest scale with $|F_{s_z}(z)|\ge\tau$. This exists by continuity in positive scale and vanishing at infinity. All these scales are bounded since $|F_s|\le C_d\|\mu\|s^{1-d}$.

Apply the fivefold covering lemma to the transverse balls $B(t,s_z)$ for all these zeros. Select pairwise disjoint balls $B(t_j,s_j)$ with corresponding zeros $z_j=(x_j,t_j)$ whose fivefold enlargements cover the bad parameters. For distinct selected zeros let $\ell=|z_i-z_j|$. Then $\ell\ge |t_i-t_j|\ge s_i+s_j$. In particular $|F_{2\ell}(z_i)|<\tau$. Using $u(z_i)=u(z_j)=0$ in (2) and (5), we obtain
$$
 |x_i-x_j|\le (\tau+\tau/4+\tau/4)\ell \le \tfrac14\ell .
$$
Thus the selected zeros form part of the graph of a function with Lipschitz constant at most $1/2$ over the transverse plane. Extend that function with the same bound, for example by the infimum of the upward cones of slope $1/2$, and denote the resulting graph by $\Sigma$. If there were no bad zeros there is nothing to estimate.

Every point of $\Sigma$ above $B(t_j,s_j)$ lies within $2s_j$ of $z_j$. Hence by (6) its field at scale $s_j$ has magnitude greater than $\tau/2$. The projected balls are disjoint and orthogonal projection cannot increase Hausdorff measure. By (4),
$$
 \sum_j |B(t_j,s_j)|\le C_d\|\mu\|/\tau .
$$
The fivefold cover therefore puts all the bad parameters in a set of outer measure $O_d(\varepsilon)$. Together with the discarded parameters in §2 this costs only $O_d(\varepsilon)$.

On each remaining row choose a zero $z=(g(t),t)$ as above. Now $|F_s(z)|\le\tau$ at **every** scale. Applying (2) and (5) to $z$ and any other point of this row in $\overline Q_{1/2}$ proves (1).
