# The sharp Hölder endpoint for variational mean curvature

Use (1) of [TRACE.md](TRACE.md) for a global variational mean curvature (VMC). This note concerns **general**, not necessarily convex, $C^{1,\alpha}$ domains. The negative result below is independent of the trace theorem.

[Schmidt–Schütt, *Variational mean curvatures for general $C^{1,\alpha}$ domains*, Theorems 1.2–1.3 and p. 3](https://arxiv.org/pdf/2610.24224#page=3) give the strong integrability range below the critical exponent and counterexamples above it, explicitly leaving open strong integrability at the exponent itself. Their [equation (4.25) and ensuing level-set estimate](https://arxiv.org/pdf/2610.24224#page=31), with Lemma 3.9 for localization, already give the positive weak-type bound. The new claims here are failure in strong type and the matching one-sided lower tails.

**Theorem.** In every $d=m+1\ge2$, for $0<\alpha<1$, set
$$
                         p_*=\frac{1+\alpha}{1-\alpha}.
$$
Every bounded $C^{1,\alpha}$ domain has a compactly supported global VMC in weak $L^{p_*}$. There is a bounded $C^{1,\alpha}$ domain admitting **no** global VMC in strong $L^{p_*}$. In fact for this example every weak-$L^{p_*}$ global VMC $H$ satisfies, separately on either side $A=\Omega$ and $A=\mathbb R^d\setminus\Omega$,
$$
              \liminf_{\lambda\to\infty}\lambda^{p_*}
                |\{x\in A: |H(x)|>\lambda\}|>0 .
$$
The lower bounds come from variations confined to a fixed graph neighborhood.

## 1. An endpoint counterexample by centered translations

Construct a smooth bounded domain with a flat horizontal patch large enough to contain the box $[-\pi-3,\pi+3]^m$ in its base, with domain below. For instance take a ball of sufficiently large radius $R$, replace the upper graph $b(x)=\sqrt{R^2-|x|^2}$ by $b+\zeta(R-b)$ for a smooth cutoff $0\le\zeta\le1$ equal to one on $|x|\le R/4$ and zero for $|x|\ge R/3$, and translate down by $R$. In that flat patch replace the zero height by
$$
         f(x)=\chi(x)\sum_{j=1}^\infty
                           2^{-j(1+\alpha)}\cos(2^j x_1)
$$
where $\chi$ is smooth, valued in $[0,1]$, supported inside $(-\pi-2,\pi+2)^m$ and equal to one on $[-\pi-1,\pi+1]^m$. The gradient series before cutoff is uniformly convergent. It is $\alpha$-Hölder: at separation $h\le1$ the gradient difference is bounded by a constant times $\sum_j2^{-j\alpha}\min(1,2^j h)=O(h^\alpha)$ by splitting at $2^j h=1$. Thus this defines a bounded connected $C^{1,\alpha}$ domain $\Omega$.

Set $r_k=\pi\,2^{-k-1}$ and use the competitor heights
$$
 f_k(x)=\tfrac12(f(x+r_k e_1)+f(x-r_k e_1)).
$$
Taylor's formula with Hölder gradient gives $\|f_k-f\|_\infty\le C r_k^{1+\alpha}$. The gradients are uniformly bounded. On this bounded slope range $\Phi(b)=\sqrt{1+|b|^2}$ is uniformly convex. Thus, integrating the midpoint deficit and using translation invariance for $\Phi(\nabla f)-1$,
$$
 \int_{\mathbb R^m}\big(\Phi(\nabla f)-\Phi(\nabla f_k)\big)
 \ \ge\ c\int_{\mathbb R^m}
       |\nabla f(x+r_k e_1)-\nabla f(x-r_k e_1)|^2\,dx
 \ \ge\ c' r_k^{2\alpha}.
$$
For the last bound restrict to $[-\pi,\pi]^m$. The first component of the difference there is
$$
          -2\sum_{j\ge1}2^{-j\alpha}\cos(2^j x_1)\sin(2^j r_k).
$$
Orthogonality retains at least the squared contribution of $j=k$, where $\sin(2^k r_k)=1$.

To obtain **one-sided** tests, take a fixed smooth nonnegative cutoff $\varphi$ supported in the flat patch and identically one on the supports of $f$ and of all sufficiently large $k$ translates used above. Replace $f$ by $f_k\pm C r_k^{1+\alpha}\varphi$, increasing $C$ if necessary. These graphs lie respectively above and below $f$ everywhere. The added perimeter cost is at most $C r_k^{1+\alpha}\|\nabla\varphi\|_1=o(r_k^{2\alpha})$ by the Lipschitz bound for $\Phi$. Each gives a competitor differing from $\Omega$ only in a set $S_k$ on the corresponding side, with
$$
    |S_k|\le C_0 u_k,\qquad
    \int_{S_k}|H|\ge c_0 u_k^{1-1/p_*},
        \qquad u_k=r_k^{1+\alpha}.
 \tag{E1}
$$
Indeed the integral bound follows from (1) and the perimeter saving, since $(1+\alpha)(1-1/p_*)=2\alpha$. If $H$ were in strong $L^{p_*}$ on the indicated side near this patch, absolute continuity of its $p_*$-power integral and Hölder would give $o(u_k^{1-1/p_*})$, a contradiction.

Suppose $H$ belongs to weak $L^{p_*}$ on that side. For large $\lambda$ choose $k$ so that $u_k$ lies between $2^{-(1+\alpha)}a\lambda^{-p_*}$ and $a\lambda^{-p_*}$ for fixed sufficiently small $a>0$. The part of (E1) from $|H|\le\lambda$ is at most $C_0\lambda u_k\le(c_0/4)u_k^{1-1/p_*}$ by choice of $a$. By the weak bound and layer cake the part from $|H|>M\lambda$ is $O_H((M\lambda)^{1-p_*})$, at most $(c_0/4)u_k^{1-1/p_*}$ for fixed sufficiently large $M$. Therefore $M\lambda |\{|H|>\lambda\}\cap S_k|\ge(c_0/2)u_k^{1-1/p_*}$, proving the stated positive liminf.

## 2. Weak endpoint by the adaptive extension

Use the local construction of TRACE §§2–4. The cutoff graph extension has $\alpha$-Hölder gradient, and its smooth mollifications have the same uniform bound. Choose the weighted kernel there with finite second moment. The weighted oscillations satisfy $a_r\le C r^\alpha$ by comparison with the actual slope at the center, so $b_r\le C' r^\alpha$. The divergence of the local field at $(x,Y_\pm(x,r))$ has absolute value at most $C r^{\alpha-1}$ by (3) of TRACE, and
$$
         |Y_\pm(x,r)-f(x)|\le C r^{1+\alpha}
$$
by the vertical derivative bound. Consequently each mollified local divergence satisfies
$$
             |H(x,y)|\le C |y-f(x)|^{-1/p_*}
$$
off its own graph. Pass to the limit as in TRACE §4, using any fixed $1<p<p_*$ for weak compactness. The pointwise bound is preserved almost everywhere off the limiting graph: on compact subregions there the upper envelopes converge uniformly, so test the two signed inequalities against nonnegative functions. The graph itself is Lebesgue-null. This gives weak $L^{p_*}$ on bounded charts by vertical integration. The finitely many cutoff derivatives in the gluing argument are bounded, so the compactly supported global divergence has the asserted weak bound and is a global VMC.
