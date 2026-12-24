# Green superlevel sets need not be linearly accessible

## 1. The problem and the counterexample theorem

J. L. Lewis's Problem 7.48 in Hayman–Lingham, *Research Problems in Function Theory* (Springer 2019), p. 202 ([book DOI](https://doi.org/10.1007/978-3-030-25165-9)), calls a domain linearly accessible if every point outside it has some straight ray to infinity disjoint from the domain. It asks if every positive Green superlevel of such a domain has the same property. The source records an affirmative result in dimension two and no reported progress on the higher-dimensional question.

**Theorem.** For every \(n\ge3\) there is a bounded smooth domain \(U\subset\mathbb R^n\), smoothly diffeomorphic to a ball and with every vertical fiber an interval or empty, and a pole \(p\in U\) with the following property. For a positive regular value \(\lambda\) of its Dirichlet Green function \(G_U(\cdot,p)\), the origin lies outside \(\{G_U(\cdot,p)>\lambda\}\), but every ray from the origin meets that open superlevel set. In particular \(U\) is linearly accessible (all access rays can be taken vertical) and its Green superlevel is not.

The nearby planar literature includes Hengartner–Schober, *A remark on level curves for domains convex in one direction*, Appl. Anal. **3** (1973), 101–106, about conformal-map images of concentric circles in vertically convex plane domains. Gergen, *Note on the Green Function of a Star-Shaped Three Dimensional Region*, Amer. J. Math. **53** (1931), 746–752 ([primary](https://www.jstor.org/stable/2371223)), studies the stronger hypothesis of a star-shaped domain with the pole at its star center. J.-M. Wu, *Level sets and the Green function*, in *Potential Theory (Nagoya, 1990)*, de Gruyter, pp. 141–145 ([author scan](https://www.researchgate.net/profile/Jang-Mei-Wu/publication/365260982_Level_sets_and_the_Green_function/links/65f6503632321b2cff84d626/Level-sets-and-the-Green-function.pdf)), treats level lengths, gradient integrability, and covering maps, not ray accessibility of potential superlevels.

Write a point as \((x,z)\in\mathbb R^{n-1}\times\mathbb R\), with first horizontal coordinate \(x_1\), and fix \(p=(2e_1,0)\). We use the Dirichlet Green function of \(-\Delta\) (value \(+\infty\) at the pole), with free-space upper bound \(\Phi(v)=a_n|v|^{2-n}\), \(a_n=[(n-2)|S^{n-1}|]^{-1}\). Brownian stopping comparisons use the usual harmonic mean-value property, independent of its generator's factor \(1/2\).

## 2. A vertically convex prototype with high Green values in all directions

For \(0<\eta<1/8\), define
\[
\begin{split}
 A&=\{(x,z):|x|>1\},\\
 D_\eta&=A\ \cup\ \{|x_1|<\eta,\ |z|<2\}\\
       &\hspace{1.75em}\cup\ \{x_1>-\eta,\ 1<z<2\}
                       \ \cup\ \{x_1<\eta,\ -2<z<-1\}.
\end{split}
\tag{1}
\]
Since \(n-1\ge2\), \(A\) is connected, and all three other sets meet it. If \(|x|>1\) the vertical fiber is all of \(\mathbb R\); otherwise the fiber is \((-2,2)\) for \(|x_1|<\eta\), \((1,2)\) for \(x_1\ge\eta\), and \((-2,-1)\) for \(x_1\le-\eta\). Thus the complement has a vertical access ray from each point. All domains under consideration admit Green functions because \(n\ge3\).

We claim that every ray issuing from \(0\) contains a point \(y\) with \(|y|\le 10/\eta\) such that
\[
                              G_{D_\eta}(y,p)\ge c_n\eta^n ,
\tag{2}
\]
where \(c_n>0\) is independent of \(\eta\) and direction. There are two cases.

**Directions with horizontal speed at least \(\eta/4\).** Write the unit direction as \((v,b)\), \(v\in\mathbb R^{n-1}\). At horizontal radius 2 the point on this ray is \(y=(2u,z)\) with \(u\in S^{n-2}\), \(|z|\le8/\eta\). We use
\[
                          G_A((2u,z),p)\ge c_n(1+|z|)^{-n}.
\tag{3}
\]
For \(|z|\ge1\), use Green symmetry and the Harnack inequality in the pole variable along an arc joining \(p\) to \(q=(2u,0)\) on \(\{|x|=2,z=0\}\). The arc has length at most \(2\pi\), and a bounded number of balls of a fixed radius (for example \(1/4\)) cover it in \(A\) and avoid \(y\). Thus \(G_A(y,p)\ge c_n G_A(y,q)\). The half-space \(P_u=\{x\cdot u>1\}\) lies in \(A\), so reflection across its boundary gives
\[
 G_A(y,q)\ge G_{P_u}(y,q)
       =a_n\big[|z|^{2-n}-(z^2+4)^{(2-n)/2}\big]
       \ge c_n(1+|z|)^{-n}.
\]
The last inequality follows by integrating the derivative of \(s^{(2-n)/2}\) from \(z^2\) to \(z^2+4\). For \(|z|\le1\), the compact set of targets in \(A\) has a uniform positive lower bound, using continuity and positivity away from \(p\) and the pole singularity near \(p\). This proves (3); monotonicity \(G_{D_\eta}\ge G_A\) proves (2) in this case.

**The remaining directions.** Here \(|v|<\eta/4\) implies \(|b|>3/4\). At height \(z=\operatorname{sgn}(b)\,3/2\) we have \(|x|<\eta/2\). Take the ball of radius \(1/4\) centered at
\[
          a_\pm=\big(\pm(1/4-\eta)e_1,\,\pm3/2\big)
\]
of the matching sign. The upper ball lies in the upper slab of (1), the lower in the lower slab. The distance of the target to the matching ball's boundary is at least \(\eta/2\) by the triangle inequality. At the center, \(G_{D_\eta}(a_\pm,p)\) is bounded uniformly below: compare with the Green function on the fixed connected open set
\[
          A\ \cup\ \{\ \pm x_1>0,\ 1<\pm z<2\ \},
\]
and use the compact subsegment \(1/8\le\pm x_1\le1/4,\ z=\pm3/2\). In the preceding ball \(G_{D_\eta}(\cdot,p)\) is positive harmonic (the pole is outside it). The lower ball Harnack inequality, or the ratio of minimum to central Poisson kernel in the ball, gives \(G_{D_\eta}(y,p)\ge c_n\eta\). This implies (2) since \(\eta<1\).

The existence of a connected route in the *exterior* horizontal cylinder is the dimension-\(n\ge3\) feature. It keeps both top and bottom portions well connected to the pole without traversing the thin central strip.

## 3. A smooth bounded domain preserving these witnesses

Fix \(0<\epsilon<1/8\) and put \(\eta=\epsilon/4\). Choose a radius \(R_0>10/\eta+3\) sufficiently large that \(a_n(R_0-2)^{2-n}\le(c_n/2)\eta^n\) with \(c_n\) from (2). The Green function for \(D_\eta\cap B(0,R_0)\) retains at least \((c_n/2)\eta^n\) at every witness from (2). In fact the strong Markov Green decomposition at the first exit of \(B(0,R_0)\) gives, off the pole,
\[
  0\le G_{D_\eta}(y,p)-G_{D_\eta\cap B(0,R_0)}(y,p)
        \le \sup_{w\in\partial B(0,R_0)\cap D_\eta} G_{D_\eta}(w,p)
        \le a_n(R_0-2)^{2-n}.
\tag{4}
\]
This decomposition follows equally by applying the killed occupation decomposition against test functions supported near \(p\), then using continuity in the pole. At a witness equal to \(p\) the conclusion is automatic.

Let \(\theta:\mathbb R\to[0,1]\) be smooth with \(\theta(s)=0\) for \(s\le1/2\) and \(\theta(s)=1\) for \(s\ge1\), and set
\[
         a_0(s)=-3+\tfrac72\theta(s/\epsilon),
             \qquad b_0(s)=3-\tfrac72\theta(-s/\epsilon).
\]
At most one cutoff is nonzero and \(b_0-a_0\ge5/2\). Choose a smooth radial cutoff \(0\le\chi(x)\le1\) that is zero on \(|x|\le3/4\) and one on \(|x|\ge1\). For \(B\ge2(R_0+1)\) interpolate the endpoints by
\[
 a(x)=(1-\chi(x))a_0(x_1)-\chi(x)B,\qquad
 b(x)=(1-\chi(x))b_0(x_1)+\chi(x)B,\qquad
 m=(a+b)/2,\quad w=(b-a)/2>0.
\]
For \(R\ge3R_0\) take the domain
\[
                U_\epsilon
                   =\left\{(x,z): |x|^2/R^2+
                                  [(z-m(x))/w(x)]^2<1\right\}.
\tag{5}
\]
The smooth global diffeomorphism \((x,z)\mapsto(x/R,(z-m(x))/w(x))\) takes this to the unit ball. In particular the domain is smooth, bounded and connected, with interval vertical fibers. It contains both the origin and \(p\).

Here is the exact inclusion needed for the Green lower bound:
\[
                         D_\eta\cap B(0,R_0)\ \subset\ U_\epsilon.
\tag{6}
\]
For \(|x|\le R_0\), put \(\alpha(x)=(1-|x|^2/R^2)^{1/2}>0.9\). The vertical fiber in (5) has endpoints \(m(x)\pm\alpha(x)w(x)\); these are respectively convex combinations of the endpoints of the interval \((a_0(x_1),b_0(x_1))\) shrunk about its midpoint by \(\alpha(x)\), and the endpoints of \((-\alpha(x)B,\alpha(x)B)\). The latter contains \([-R_0,R_0]\). The shrinkage of the former moves each endpoint inward by at most \(3(1-\alpha)<0.3\). When \(|x_1|<\eta\) its original endpoints are \(-3,3\), hence the shrunk interval contains \((-2,2)\). When \(x_1>-\eta\) its upper endpoint is \(3\) and its lower endpoint is \(\le1/2\), hence it still contains \((1,2)\); the lower slab is symmetric. If \(|x|>1\), then \(\chi=1\) and the entire truncated vertical fiber of \(A\) is included. These implications prove (6). By monotonicity and (4), every ray from 0 now has a point at which \(G_{U_\epsilon}(\cdot,p)\ge (c_n/2)(\epsilon/4)^n\).

## 4. Exponential suppression at the origin and failure at a regular level

Write \(v=(x_2,\ldots,x_{n-1},z)\) and let
\[
                 Q_\epsilon=\{|x_1|<\epsilon,\ |v|<1/2\}.
\]
On the lateral sides \(|x_1|=\epsilon,\ |v|\le1/2\) one has \(|x|<3/4\), so \(\chi=0\). At \(x_1=+\epsilon\) the unshrunk lower endpoint \(a_0\) is \(1/2\); at \(x_1=-\epsilon\) the unshrunk upper endpoint \(b_0\) is \(-1/2\). Shrinkage in (5) moves these endpoints inward. Therefore neither lateral side belongs to \(U_\epsilon\). This use of the sides does not require that all of \(Q_\epsilon\) lie in the domain.

Start standard \(n\)-dimensional Brownian motion at 0 and stop it on leaving \(U_\epsilon\cap Q_\epsilon\). The pole is outside \(\overline{Q_\epsilon}\); the Green function vanishes on the smooth boundary of \(U_\epsilon\) and is bounded on \(\overline{Q_\epsilon}\) by the free-space bound. A positive contribution at the stopping time can only exit through \(|v|=1/2\) before hitting \(|x_1|=\epsilon\). Hence
\[
  G_{U_\epsilon}(0,p)
       \le C_n\mathbb P_0(\tau_{\{|v|=1/2\}}\le \tau_{\{|x_1|=\epsilon\}})
       \le C_n e^{-c_n'/\epsilon}.
\tag{7}
\]
For the second inequality split at deterministic time \(\epsilon\). The transverse Brownian motion crosses distance \(1/2\) before that time with probability \(\le C_n e^{-c_n'/\epsilon}\) by the coordinate reflection bound. The first coordinate stays in \((-\epsilon,\epsilon)\) through that time with probability \(\le q^{\lfloor1/\epsilon\rfloor}\) for an absolute \(q<1\): sample at increments of time \(\epsilon^2\); each normal increment of standard deviation \(\epsilon\) has conditional probability at most \(2/\sqrt{2\pi}<1\) to put the current position in that interval, uniformly in the previous one. These two events cover the event in (7).

For small \(\epsilon\), the upper bound (7) is strictly less than \((c_n/2)(\epsilon/4)^n\). Choose \(\lambda\) inside that interval, avoiding critical values of \(G_{U_\epsilon}(\cdot,p)\) on \(U_\epsilon\setminus\{p\}\) by Sard's theorem. The origin is outside the open superlevel, but each ray from it meets the superlevel at one of the witnesses above. Thus no ray from 0 is an access ray for this superlevel, although \(U_\epsilon\) has access rays at all complement points. The superlevel is a domain: every component must contain the pole by the maximum principle, since its closure lies inside \(U_\epsilon\) and each finite boundary value is \(\lambda\). At the chosen regular value its boundary is itself smooth. This proves the theorem.
