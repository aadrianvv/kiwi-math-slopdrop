# Full perimeter near a convex obstacle and the tail of variational curvature

This proof is independent of the random-hull results. It concerns **total perimeter in the ambient space**, including the part of the boundary lying on the container, not relative perimeter.

## 1. Statement

Let $K\subset\mathbb R^d$ be any compact convex body with interior, $d\ge2$. Write $P$ for Euclidean perimeter, $|\cdot|$ for volume and $B$ for the Euclidean unit ball. Write
$$
 K_t=K\ominus tB=\{x:x+tB\subset K\},\qquad O_t=K_t+tB,\qquad
 q(K)=-\frac12\left.\frac{d}{dt}P(K_t)\right|_{0+}-\pi V_{d-2}(K).
 \tag{C1}
$$
For $\lambda>h(K)=\inf_{E\subset K,\ |E|>0}P(E)/|E|$, let $C_\lambda$ minimize $P(E)-\lambda |E|$ over subsets of $K$, using the closed convex representative. The minimizer is unique up to null sets. Put
$$
           H(x)=\inf\{\lambda>h(K):x\in C_\lambda\}\qquad(x\in K).
$$
This is the **nonnegative** convention for the magnitude of the inner variational mean curvature, with $+\infty$ allowed on the boundary.

**Theorem.** The number $q(K)$ exists, is finite and nonnegative. As $\lambda\to\infty$,
$$
 \begin{aligned}
     \lambda^2|\{x\in K:H(x)>\lambda\}|
      &=\lambda^2|K\setminus C_\lambda|\longrightarrow q(K),\\
     \lambda\,[P(K)-P(C_\lambda)]&\longrightarrow 2q(K).
 \end{aligned} \tag{C2}
$$
In particular $H$ belongs to weak $L^2(K)$, and if $q(K)>0$ then $H\notin L^2(K)$. The full constrained perimeter profile, allowing **all finite-perimeter subsets**, satisfies
$$
 \boxed{\quad
 P(K)-\inf_{\substack{E\subset K\\ |K\setminus E|=\epsilon}} P(E)
              =2\sqrt{q(K)\epsilon}+o(\sqrt\epsilon)\qquad(\epsilon\downarrow0).
 \quad} \tag{C3}
$$
When $q(K)=0$ these statements assert vanishing at the indicated scales, not a further equivalent. We also have
$$
       C_{1/t}\subset O_t,\qquad |O_t\setminus C_{1/t}|=o(t^2)
                         \quad(t\downarrow0).
 \tag{C4}
$$
In the plane the exact opening formula for the penalized minimizer is already known; see [Leonardi–Saracco, Theorem 2.3](https://arxiv.org/pdf/1912.09462#page=5) and the planar summary in [Gallo–Petitta–Squassina, Lemma 2.4](https://arxiv.org/pdf/2610.28321#page=7). We do not claim exact equality with $O_t$ in higher dimensions.

## 2. Convexity and rolling inputs

We use [Alter–Caselles, *Uniqueness of the Cheeger set of a convex body*, linked manuscript Theorem 3 and Remarks 2.4–2.5](https://benasque.org/2007pde/talks_contr/072cheeger8.pdf#page=6): $C_\lambda$ exists, is unique and convex, increases continuously with $\lambda>h(K)$, and tends to $K$. These facts also show $|\{H>\lambda\}|=|K\setminus C_\lambda|$ by continuity from above of volumes. Their sign convention in (9) is negative. A second known input is the interior rolling radius $1/\lambda$ of $C_\lambda$, explicitly stated with its proof references in [Gallo–Petitta–Squassina, Remark 4.1](https://arxiv.org/pdf/2610.28321#page=13).

For clarity, the curvature bound giving that rolling radius follows directly from minimality. Write the convex minimizer locally above a convex Lipschitz graph $f$ in an interior-facing coordinate direction. For $\varphi\ge0$ smooth and compactly supported in a smaller base chart, replacing $f$ by $f+s\varphi$ for small $s\ge0$ is an inward variation. It gives
$$
               \operatorname{div}\frac{\nabla f}{\sqrt{1+|\nabla f|^2}}
                                  \le\lambda
$$
in distributions. Indeed the perimeter derivative is the integral of the displayed flux against $\nabla\varphi$, and the volume penalty gives $+\lambda\int\varphi$. For smooth convex mollifications of $f$, the left-hand expression is at least $c\Delta f_{\rm moll}$ by the local Lipschitz bound and positive semidefiniteness of the Hessian. Passing to distributions, $0\le\Delta f\le C\lambda$. Since the Hessian is a positive semidefinite matrix of measures it has locally bounded density, giving $C^{1,1}$ regularity. The sum of the nonnegative principal curvatures is at most $\lambda$ almost everywhere, so each is at most $\lambda$. The $C^{1,1}$ Blaschke rolling theorem, as used in [Alter–Caselles, Lemma 4.3](https://benasque.org/2007pde/talks_contr/072cheeger8.pdf#page=11), now gives the stated radius.

Hence, for sufficiently small $t>0$,
$$
                C_{1/t}=D_t+tB,\qquad
                D_t=C_{1/t}\ominus tB\ \subset K_t .
 \tag{C5}
$$
Indeed the inner opening contains all boundary points by rolling and is convex. We have the useful inclusion $K_{(d+1)t}\subset D_t$. Every ball $U\subset K$ of radius $(d+1)t$ lies in $C_{1/t}$: the functional $J(E)=P(E)-|E|/t$ on subsets of $U$ is uniquely minimized by $U$ up to null sets, since $P(E)\ge d|E|/((d+1)t)$ by the divergence theorem with the normalized radial vector field. Perimeter submodularity gives
$$
          J(C_{1/t}\cup U)+J(C_{1/t}\cap U)\le J(C_{1/t})+J(U).
$$
By minimality of the union comparison, the intersection must agree with $U$ up to null sets, hence $U\subset C_{1/t}$ for closed representatives. This proves the inclusion. In particular $D_t$ and $K_t$ are both within $O_K(t)$ of $K$ in Hausdorff distance: after centering an inball of radius $R$, use $(1-s/R)K\subset K_s\subset K$.

## 3. The opening comparison

For convex bodies write Steiner's polynomial as
$$
             |D+sB|=\sum_{i=0}^d\kappa_i V_{d-i}(D)s^i,\qquad
             P(D+sB)=\frac d{ds}|D+sB|.
$$
Consider the gain
$$
  \Phi(t)=\sup_{E\subset K}\left[P(K)-P(E)-\frac{|K\setminus E|}{t}\right]
$$
and the same expression $\Phi_O(t)$ evaluated at $E=O_t$. Define
$$
          \Delta_i(t)=\kappa_i[V_{d-i}(K_t)-V_{d-i}(D_t)] .
$$
These numbers are nonnegative by inclusion and $O_K(t)$ by the homothetic bounds in §2. Subtracting the two Steiner polynomials and their derivatives at $s=t$ gives
$$
      0\le\Phi(t)-\Phi_O(t)
        =-\frac{\Delta_0(t)}t+
               \sum_{i=2}^{d}(i-1)\Delta_i(t)t^{i-1}
        \le C_K t^2.
 \tag{C6}
$$
The cancellation of the entire $i=1$ term is essential. This also shows $\Delta_0(t)=O_K(t^3)$.

The right derivative in (C1) exists: $P(K_t)^{1/(d-1)}$ is concave up to the inradius by the Brunn–Minkowski inequality for $V_{d-1}$ and $(1-u)K_s+u K_t\subset K_{(1-u)s+ut}$. The homothetic bounds give finiteness. Write $P(K_t)=P(K)-2A t+o(t)$. By coarea for the inner distance function, $|K|-|K_t|=\int_0^t P(K_s)\,ds=P(K)t-A t^2+o(t^2)$. Steiner's formula yields
$$
       |K|-|O_t|=(A-\pi V_{d-2}(K))t^2+o(t^2),\qquad
       P(K)-P(O_t)=2(A-\pi V_{d-2}(K))t+o(t).
 \tag{C7}
$$
This proves $q=q(K)\ge0$ since $O_t\subset K$. From (C6) we obtain $\Phi(t)=qt+o(t)$.

## 4. Recovering the tails and the constrained profile

Write $f(\lambda)=\Phi(1/\lambda)$, $m_\lambda=|K\setminus C_\lambda|$. The active affine function in $f$ has slope $-m_\lambda$, so for any fixed $0<\delta<1$,
$$
 \frac{f(\lambda)-f((1+\delta)\lambda)}{\delta\lambda}
       \le m_\lambda\le
 \frac{f((1-\delta)\lambda)-f(\lambda)}{\delta\lambda}.
$$
Since $f(\lambda)=q/\lambda+o(1/\lambda)$, multiplying by $\lambda^2$ bounds the liminf and limsup by $q/(1+\delta)$ from below and $q/(1-\delta)$ from above. Let $\delta\downarrow0$. From $P(K)-P(C_\lambda)=f(\lambda)+\lambda m_\lambda$ we obtain (C2), and comparison with (C7) gives (C4). The integrability conclusions follow by the distribution function formula.

For any admissible $E$ of missing volume $\epsilon$, the perimeter gain is bounded by $\Phi(t)+\epsilon/t$ for all small $t$. When $q>0$, take $t=\sqrt{\epsilon/q}$. To attain the leading term use $O_t$ with $|K|-|O_t|=\epsilon$, possible by continuity and (C7) with $t\sim\sqrt{\epsilon/q}$. When $q=0$, take $t=M\sqrt\epsilon$ for fixed $M>0$ and then let $M\to\infty$. The profile gain is always nonnegative by homothetic contraction. This proves (C3).
