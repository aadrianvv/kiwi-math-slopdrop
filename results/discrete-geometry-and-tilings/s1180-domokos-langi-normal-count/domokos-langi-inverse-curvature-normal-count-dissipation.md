# Domokos–Lángi inverse-curvature conjecture: the planar mean decreases

Research proof, 19 December 2026. A planar theorem on the exact outward law. No conclusion in higher dimensions is asserted.

Domokos–Lángi, [2014 preprint, §4, p. 13](https://arxiv.org/pdf/1406.0813#page=13), [revised manuscript, p. 13](https://real.mtak.hu/16578/1/DomokosLangi_revised.pdf#page=13), Conjecture 2 asks for increasing mean normal count $n(K_t)$ under outward speed $1/\kappa^r$, $r>0$, from a body containing all its curvature centers. For the constant outward speed of their Theorem 4 (p. 8), the displayed conclusion already inadvertently says increasing, but the proof explicitly obtains $n(K_{t_2})<n(K_{t_1})$ when $t_2>t_1$ and the body is not a ball. We credit that constant-speed result; the theorem below proves the decreasing direction for all inverse powers in the plane, including invariance for the moving centers. Thus the literal Conjecture 2 is false and its constant-speed sign correction extends throughout this planar class. This is separate from Conjecture 1 on boundary vs volume averages, for which [Talia, 27 November 2026](https://projectdiderot.com/papers/2e260fde-825f-44c5-a2eb-5c6e63b84611) gives a counterexample.

**Theorem.** Let $K_t$ be a smooth plane convex body of positive curvature moving at outward normal speed $V(\rho)$, where $\rho$ is curvature radius and $V$ is a positive, nondecreasing $C^2$ function. If $K_0$ contains all its curvature centers, then this inclusion persists at every time of smooth positive-curvature existence, and is strict for $t>0$. At every time,
\[
 \frac{d}{dt}n(K_t)
 =\frac{(2-n(K_t))\int_{S^1}\rho V(\rho)\,d\theta
         -2\int_{S^1} V'(\rho)(\partial_\theta\rho)^2\,d\theta}
        {|K_t|}.
\]
It is strictly negative unless $K_t$ is a disk. In particular there is an explicit analytic noncircular example for the conjecture's $r=1$, defined and strictly decreasing on $0\le t<\infty$.

## 1. The count inside the curvature-center class

Use outer normal angle $\theta$, unit normal $u=(\cos\theta,\sin\theta)$, and $e=u'=(-\sin\theta,\cos\theta)$. For the support function $h$, the boundary and curvature centers are
\[
 x=h u+h'e,\quad \rho=h+h''>0,\quad x'=\rho e,\qquad
 c=x-\rho u=-h''u+h'e .
\]
Primes on $h,\rho$ denote $\theta$ derivatives. For $p$ in the interior, the normals counted in the original definition are the critical points of $g_p(\theta)=|x(\theta)-p|^2/2$, counted by their originating boundary point. At a critical point $p=x-s u$ with $s>0$ (by the support-plane inequality) and $g_p''=\rho(\rho-s)$. The image of the smooth curve $c$ is Lebesgue null, so for a.e. $p$ all critical points are nondegenerate and finite in number. Maxima and minima alternate, hence $n(K,p)$ is twice the number of minima.

By convexity and the inclusion $c(\theta)\in K$, the open normal segment $0<s<\rho(\theta)$ is in the interior of $K$. Its parametrization $(\theta,s)\mapsto x(\theta)-s u(\theta)$ has positive absolute Jacobian $\rho-s$. The area formula with multiplicity (also the method of Domokos–Lángi, §3.2 and Theorem 6) therefore gives
\[
 n(K)=\frac{2}{|K|}\int_{S^1}\int_0^{\rho}(\rho-s)\,ds\,d\theta
     =\frac{\int_{S^1}\rho^2\,d\theta}{|K|}.                         \tag{1}
\]
The usual area identity $2|K|=\int h\rho$ also follows from $\tfrac12\int \det(x,x')$. Consequently $\int\rho^2-2|K|=\int((h'')^2-(h')^2)\ge0$ by the circle Wirtinger inequality for $h'$ of mean zero; equality means $h$ is a constant plus first harmonics, precisely a translated disk.

## 2. Preservation of the defining geometry

The geometric speed at fixed Gauss angle gives $h_t=V(\rho)$. In particular $c_\theta=-\rho' u$ and
\[
 c_t=-\partial_\theta^2(V(\rho))u+\partial_\theta(V(\rho))e .
\]
Use the maximum
\[
 M(t)=\max_{\theta,\phi}\{c(\theta,t)\cdot u(\phi)-h(\phi,t)\}.
\]
The desired property is $M(t)\le0$. At any maximizing pair with $M(t)\ge0$, let $w=u(\phi)$. Since $x=c+\rho u(\theta)$ is in $K_t$, we have $\rho u(\theta)\cdot w\le-M(t)$. In fact $u(\theta)\cdot w<0$: equality would mean $M(t)=0$ and $x$ is in the support face of normal $w$, in conflict with its unique outward unit normal $u(\theta)$ being perpendicular to $w$. Now the first and second $\theta$ derivatives of the maximized expression give
\[
 -\rho'(\theta)u(\theta)\cdot w=0,\qquad
 -\rho''(\theta)u(\theta)\cdot w\le0 .
\]
So $\rho'=0$, $\rho''\le0$ at the contact. The time derivative of that expression is
\[
 -V'(\rho(\theta))\rho''(\theta)\,u(\theta)\cdot w -V(\rho(\phi))
 \ \le\ -V(\rho(\phi))<0.                                          \tag{2}
\]
For a compact maximum of a smoothly time-dependent function, its upper right derivative is at most the largest time derivative over current maximizers; likewise at a first hitting time from below each maximizing branch has nonnegative derivative from the left (it was negative at earlier times and is zero now). If initially $M(0)=0$, (2) and the upper right derivative imply $M(t)<0$ for all sufficiently small $t>0$. Starting either there or with $M(0)<0$, a first return to zero contradicts (2). This proves strict containment at every positive time of the solution.

## 3. Dissipation and explicit counterexample

The variation of $A=|K|=\tfrac12\int h\rho$ under $h_t=V(\rho)$ gives $A'=\int\rho V(\rho)$ by self-adjointness of $1+\partial_\theta^2$. If $I=\int\rho^2$, then
\[
 I'=2\int\rho(1+\partial_\theta^2)V(\rho)
    =2\int\rho V(\rho)-2\int V'(\rho)(\rho')^2 .
\]
Combine (1) with these identities to obtain the displayed dissipation formula. For $V(\rho)=\rho^r$ this covers every $r>0$ and every smooth solution in the initial class. For each fixed power such solutions exist locally from any smooth support with strictly positive $\rho$ by the scalar uniformly parabolic short-time theorem, since the leading coefficient in the support equation is $r\rho^{r-1}>0$ in a neighborhood of the initial datum.

For an explicit whole-time example take $r=1$ and
\[
 h(\theta,t)=e^t+\varepsilon e^{-3t}\cos(2\theta),\qquad 0<\varepsilon<1/5 .
\]
Here $h_t=h+h''$ exactly, $\rho\ge e^t-3\varepsilon e^{-3t}>0$, and $|c|\le4\varepsilon e^{-3t}<e^t-\varepsilon e^{-3t}$, the latter a lower bound for the radius of a centered ball in $K_t$. To match the original purely normal parametrization, the support parametrization has velocity $V(\rho)u+\partial_\theta(V(\rho))e$; composing it with the circle diffeomorphisms generated by $-\partial_\theta(V(\rho))/\rho$ removes precisely the tangential term. Thus this is a solution of the exact printed flow, not only a formal support evolution. In fact (1) gives
\[
 n(K_t)=\frac{2+9\varepsilon^2e^{-8t}}
                 {1-\tfrac32\varepsilon^2e^{-8t}},
\]
strictly decreasing to $2$.