# The inverse-volume recurrence clock for reflected Brownian motion on growing domains

Research manuscript, 19 December 2026 UTC. [Dembo–Huang–Sidoravicius, *Walking within growing domains: recurrence versus transience*, Definition 1.14, Theorem 1.15 and Remark 1.16](https://arxiv.org/pdf/1312.4610#page=5) prove the recurrent side for homothetic domains with smooth star shape and restrictions on the speed of growth, and the transient side under only a suitable inner radius bound, given existence of the reflected process. This note proves the recurrent side for arbitrary shapes in the piecewise smooth class below. Its soft-killing identity is the continuum counterpart of the accumulated-current argument of [Li–Park, Lemmas 2.1–2.3](https://arxiv.org/pdf/2609.28848#page=6) and the [discrete volume clock](dembo-huang-sidoravicius-growing-domains-recurrence-volume-clock.md). Li–Park treat jump networks. The moving-boundary forward law is from [Burdzy–Chen–Sylvester, Ann. Probab. 32 (2004), 775–804, Theorems 2.1, 2.2, 2.5 and 2.9](https://doi.org/10.1214/aop/1079021464); the exact forward boundary condition is [(2.17), author PDF page 13](https://digital.lib.washington.edu/server/api/core/bitstreams/5ba4a756-3844-4a2d-896d-fd64290cd816/content#page=13). Targeted searches located no same-scope recurrence theorem.

## 1. Geometric setting and result

Let \((D_t:t\ge0)\) be deterministic nested bounded connected open subsets of \(\mathbb R^d\), exhausting \(\mathbb R^d\). On each compact time interval allow finitely many instantaneous enlargements. Between them assume that the family, up to each one-sided endpoint, has a compact \(C^3\) lateral space-time boundary with spatial normal component bounded away from zero on that finite slab, as in the smooth Burdzy–Chen–Sylvester setting. More explicitly one may take each closed smooth slab to be a \(C^3\) deformation of a fixed bounded \(C^3\) domain, with \(C^3\) lateral boundary and bounded normal velocity on that slab. Assume the domains are right-continuous at the enlargements; the particle's position is unchanged there, and the processes are concatenated at these deterministic times. This defines the continuous time-inhomogeneous normally reflected Brownian motion \(X\) (generator \(\Delta/2\) in the interior), with any starting point in the initial closure. No uniformity of the geometric constants as \(t\to\infty\) is assumed. The proof does not cover arbitrary rough lateral boundaries with unspecified notions of reflection.

**Theorem.** If \(\int_0^\infty |D_t|^{-1}\,dt=\infty\), then almost surely \(X\) spends infinite total time in every nonempty open ball. In particular it makes infinitely many excursions to every arbitrarily small ball, in the sense of DHS Definition 1.14. For \(d\ge3\), when \(B_{f(t)}\subset D_t\subset B_{Cf(t)}\) with \(f>0\) nondecreasing and unbounded, combine this with DHS Theorem 1.15(a): in the specified piecewise smooth class this gives the recurrence/transience iff according as \(\int^\infty f(t)^{-d}\,dt\) diverges or converges. No homothety, uniform shape, or integrability condition on the boundary speed over the infinite time horizon is needed.

## 2. Forward law and the stopped-current identity

Start for now at a deterministic time \(a\) with a bounded probability density \(h\) on \(D_a\). Choose \(q\in C_c^\infty(\mathbb R^d)\) with \(0\le q\le1\) and \(q=1\) on a ball containing \(\overline{D_a}\). Give the path an independent mean-one exponential variable and let \(\tau\) be the time when \(\int_a^t \kappa q(X_s)\,ds\) first exceeds it, for any fixed \(\kappa>0\). Write \(\rho_t\) for the alive density, \(S_t=\int_{D_t}\rho_t=\mathbb P_h(\tau>t)\), and let \(\mu_t\) be the density of \(X_{t\wedge\tau}\), with \(\mu_t=h\) at \(t=a\). Densities below are understood as zero outside their current domain. The elementary conditional hazard formula gives
\[
  \mu_t=\rho_t+\int_a^t g_s\,ds,\qquad  g_s(x)=\kappa q(x)\rho_s(x).
  \tag{1}
\]
The integrand is the joint density of the position and the killing-time increment; in particular \(\mu_t\ge\rho_t\) and \(\int_a^t\int g_s=1-S_t\).

Here are the weak evolution and integrability used in the current argument. Let \(U(t,s)\) denote forward propagation of an un-killed density from \(D_s\) to \(D_t\). On a smooth slab, with \(v_t\ge0\) the outward boundary normal velocity, the forward boundary condition for \(u=U(t,s)u_s\) is
\[
 \partial_{n_{\rm out}}u=-2v_t u .
\]
This is (2.17) of Burdzy–Chen–Sylvester: their space-time inward time-normal component divided by the magnitude of the spatial component is \(v_t\), and their spatial \(n\) is inward. In particular the forward density does not satisfy the static Neumann condition at a moving boundary. Reynolds' formula and spatial integration by parts give, for a fixed smooth spatial test \(\varphi\), and in the second identity for the squared norm,
\[
 \frac{d}{dt}\int_{D_t}u_t\varphi
      =-\tfrac12\int_{D_t}\nabla u_t\cdot\nabla\varphi,\qquad
 \frac{d}{dt}\int_{D_t}u_t^2
      =-\int_{D_t}|\nabla u_t|^2-\int_{\partial D_t}v_tu_t^2.
 \tag{2}
\]
The boundary term in the first identity cancels completely. These formulas can first be integrated for smooth compactly supported initial densities on a smooth slab (compatible initial condition for the forward equation; the forward representation is also given by Burdzy–Chen–Sylvester Theorem 2.10). The second formula gives \(L^2\) contraction and an \(L^2(dt\,dx)\) gradient bound by the initial \(L^2\) norm. Approximating general \(L^2\) initial data by smooth compactly supported data gives the same integrated weak identity and bound, by applying the energy estimate to differences. This extension coincides with propagation of the transition density, which is an \(L^1\) contraction on signed densities. At an enlargement the density is extended by zero into the new part, so both global pairings with fixed tests and the \(L^2\) norm are unchanged at the jump. Concatenation gives the estimates on any finite interval.

For the soft-killed process the elementary Feynman–Kac expansion, or just conditioning on the time and place of the first kill and then continuing the un-killed process, gives
\[
    \rho_t=U(t,a)h-\int_a^t U(t,s)g_s\,ds.
\]
Indeed the law of the un-killed particle at \(t\) is its alive part plus all killed parts propagated without killing from their respective kill time. Pointwise \(0\le\rho_t\le U(t,a)h\), so \(\sup_{t\le T}\|\rho_t\|_2\le\|h\|_2\). The gradient bound in (2) and Minkowski give
\(\|\mathbf1_{D_t}\nabla\rho_t\|_{L^2([a,T]\times\mathbb R^d)}
 \le \|h\|_2+\int_a^T\|g_s\|_2ds<\infty\).
Gradients here are taken **inside** each domain, before extending the vector fields by zero. Apply the first identity in (2) to this propagation formula and add the killed density in (1). Fubini gives, for fixed \(\varphi\),
\[
 \langle h-\mu_t,\varphi\rangle
           =\tfrac12\int_a^t\int_{D_s}\nabla\rho_s\cdot\nabla\varphi\,ds .
 \tag{3}
\]
The source terms cancel because killed paths remain at their kill location in \(\mu_t\). The finite-interval gradient and \(L^2\) density bounds justify the integrations. For a fixed \(t\), (3) extends to tests in \(H^1(D_t)\) by density of smooth restrictions, since \(D_s\subset D_t\) for \(s\le t\), \(D_t\) is Lipschitz, and both endpoints on the left are \(L^2\) densities.

Set \(I_t=\tfrac12\mathbf1_{D_t}\nabla\rho_t\) and \(J_T=\int_a^T I_tdt\) as vector fields on \(\mathbb R^d\). For almost every \(t\), substitute the **fixed spatial function** \(\rho_t\) in (3). For \(s<t\), the common support in the cross term \(\langle I_s,I_t\rangle\) is \(D_s\), by nesting. The pair integral is absolutely integrable on each finite time square by the \(L^2\) gradient estimate. Thus we get the continuum stopped-current identity
\[
 0\le\|J_T\|_2^2
    =2\int_a^T\int_a^t \langle I_s,I_t\rangle\,ds\,dt
    =\int_a^T\langle h-\mu_t,\rho_t\rangle\,dt .
 \tag{4}
\]
There is no diagonal term in the time double integral. From (1), \(h\le\|h\|_\infty q\), and Cauchy–Schwarz on \(D_t\), it follows that
\[
 \boxed{\quad
   \int_a^\infty \frac{S_t^2}{|D_t|}\,dt
       \le\int_a^\infty\|\rho_t\|_2^2dt
       \le\frac{\|h\|_\infty}{\kappa}.
       \quad} \tag{5}
\]
Indeed (4) bounds the middle integral up to \(T\) by \(\int_a^T\langle h,\rho_t\rangle dt\le\|h\|_\infty (1-S_T)/\kappa\); then let \(T\to\infty\). Under divergence \(S_t\downarrow0\). By the conditional law of the independent exponential mark,
\[
  0=\mathbb P_h(\tau=\infty)=\mathbb E_h\exp\!\left(-\kappa\int_a^\infty q(X_t)dt\right).
\]
Consequently the un-killed path spends infinite time in the fixed bounded ball containing \(\operatorname{supp}q\).

## 3. From an arbitrary start to every ball

For a point start, choose any deterministic positive time in the first smooth slab. The transition density exists there by Burdzy–Chen–Sylvester Theorems 2.2 and 2.5. If necessary decompose this density into a countable mixture of bounded densities by its value levels on \(D_a\). All are supported in the same bounded \(D_a\), so the preceding conclusion holds for the same ball under every mixture component. This also applies to an arbitrary starting law.

Let \(B\) be that bounded ball and \(O\) a target open ball. Take a fixed larger ball containing \(\overline B\), a smaller closed ball strictly inside \(O\), and all straight joining segments with a positive buffer. It is contained strictly in every \(D_t\) after a deterministic time, by nesting and exhaustion. From any point of \(\overline B\) after that time, standard Brownian motion can stay in a fixed-width tube about the joining segment over one unit of time and then stay a further unit inside \(O\), with a probability uniformly bounded below. For instance the allowed linear drift vectors lie in a bounded set, so the Cameron–Martin density has a positive uniform lower bound on the relevant fixed Brownian small-ball event; use independent second-unit increments. On this trial the path stays strictly inside the domain, so reflection never alters it. Infinite occupation of \(B\) provides successive stopping times of entrance in \(\overline B\) separated by at least two time units, all finite. By the time-inhomogeneous strong Markov property these are trials with conditional success probability at least a constant \(p_O>0\). Conditional Borel–Cantelli gives infinitely many successes, hence infinite occupation of \(O\). A countable rational ball basis makes the conclusion simultaneous. Visits to a fixed distant ball and to each arbitrarily small ball occur at unbounded times, so successive visits separated by exits beyond a fixed outer radius also occur. This proves the claimed DHS excursion convention, not merely an expected-occupation or one-return statement.
