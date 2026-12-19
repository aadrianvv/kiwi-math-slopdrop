# Nonuniform great-sphere belts: implicit critical window and Funk minima

This extends the corrected uniform great-sphere extreme law for [Aldous H11 (1989), Eq. (H11a)](https://www.stat.berkeley.edu/users/aldous/Book2/book.pdf#page=171) to a nonuniform law of normals. Previous spherical [Crofton-cell results](https://doi.org/10.1112/mtk.70049) are about an individual cell, and ordinary nonuniform point-cap coverage has different directional shadows. The [isotropic companion](aldous-great-circle-empty-belt-corrected-gumbel.md) proves the common geometric certificate and Palm comparison tools used below. This is a same-problem extension, not a second closure.

## 1. Statement

On $S^m$, $m\ge2$ fixed, sample normals with a positive continuous even density $f$ relative to the uniform probability measure $\sigma_m$, taking either $n$ iid normals or a Poisson count of mean $n$. As before count antipodal cell pairs once, with pole $u_C\in\mathbb {RP}^m$ and angular inradius $\rho_C$. Define
\[
 q_u(t)=\int_{|v\cdot u|<t} f(v)\,d\sigma_m(v),\qquad h(u)=q_u'(0)
   =\frac{2|S^{m-1}|}{|S^m|}\int_{S^{m-1}\subset u^\perp}f(v)\,d\sigma_{m-1}(v),\qquad h_0=\min h>0.
 \tag{1}
\]
Here and below $\bar\sigma_m$ is uniform probability on $\mathbb {RP}^m$. To describe the inball contact intensity write $J_f(u)$ for the integral
\[
 \int 1_{\{0\in\operatorname{int}\operatorname{conv}(v_1,\ldots,v_{m+1})\}}
     |\det[\,1,v_j^{\mathsf T}\,]_{j=1}^{m+1}|\,
     \prod_{j=1}^{m+1} f(v_j)\,d\sigma_{m-1}(v_j)
\]
over $(S^{m-1}\subset u^\perp)^{m+1}$, using any orthonormal basis of $u^\perp$. In $J_1$, $f$ is replaced by one; its value is pole-independent. Set $h_{\rm iso}=2|S^{m-1}|/|S^m|$, $a_0(u)=h_{\rm iso}J_f(u)/(m!J_1)$ and $A(u)=a_0(u)/h(u)$. These are positive continuous functions. Define a deterministic level $t_n$ by the unique equation
\[
 n^m\int_{\mathbb {RP}^m} A(u)e^{-n q_u(t_n)}\,d\bar\sigma_m(u)=1,
 \qquad d\nu_n=n^m A(u)e^{-nq_u(t_n)}d\bar\sigma_m .
 \tag{2}
\]
Then $n h_0t_n\sim m\log n$ and $\nu_n$ concentrates on the minimizers of $h$. The mark $Z_{C,n}=n h_0(\sin\rho_C-t_n)$ has global maximum converging to standard Gumbel. More precisely, for any sequence of measurable pole maps $\Phi_n$ into a fixed Polish space for which $(\Phi_n)_*\nu_n\Rightarrow\nu$, the point process of $(\Phi_n(u_C),Z_{C,n})$ above each fixed lower mark cutoff converges to the Poisson process of intensity $\nu(dx)e^{-z}dz$ (equivalently all finite disjoint continuity-rectangle counts converge, with tight total counts). This formulation does not require the untransformed $\nu_n$ to have a limit.

If $f$ is $C^2$ and $h$ has exactly finitely many global minima $u_i$ with positive definite intrinsic Hessians $H_i$, then the level becomes explicit:
\[
 n h_0t_n=m\log n-\frac m2\log\log n+
 \log\left[\frac{2}{|S^m|}\left(\frac{2\pi h_0}{m}\right)^{m/2}
                   \sum_i\frac{A(u_i)}{\sqrt{\det H_i}}\right]+o(1).
 \tag{3}
\]
The projective pole of the winning inball selects minimum $i$ with probability asymptotically proportional to $A(u_i)/\sqrt{\det H_i}$, independently of its Gumbel mark. Around the selected minimum, whiten the displacement by $\sqrt{(n h_0t_n)/h_0}\,H_i^{1/2}\exp_{u_i}^{-1}(u_C)$; this converges to a standard $m$-dimensional Gaussian independent of the Gumbel mark and the selected index. The same description holds for the full marked extreme process.

## 2. First intensity and centering

Use the positive-contact certificates and the full contact map $w_j=t u+\sqrt{1-t^2}\,v_j$ of the uniform theorem. The oriented normal density simply multiplies the area formula by $\prod_j f(w_j)$ (sign reversals are harmless by evenness). The $t=0$ Jacobian in the remaining pole/height coordinates is $|\det[1,v_j^{\mathsf T}]|$, with product angular volume convention as in the uniform theorem, so the ratio of the two shape integrals is $J_f(u)/J_1$. The uniform calibration from the projective chamber count gives $a_{\rm iso}(0)=h_{\rm iso}/m!$. The full-contact intensity is therefore
\[
 n^{m+1} a_f(u,t)e^{-n q_u(t)}dt\,d\bar\sigma_m(u),\qquad
 a_f(u,t)\longrightarrow a_0(u)
 \tag{4}
\]
uniformly as $t\downarrow0$, by continuous shape integrands in local frames and compactness. Again very large fixed heights have exponentially small total tuple intensity. Using coordinates $v=s u+\sqrt{1-s^2}v'$ and the projection density of $\sigma_m$ in $s$, we have $q'_u(t)\to h(u)$ uniformly. The functions $q_u$ are strictly increasing. This proves unique solvability of (2) for large $n$. Bounds using all poles and then a fixed positive-measure neighborhood of any minimizer yield $n h_0t_n\sim m\log n$. More explicitly, $q_u(t)=(h(u)+o(1))t$ uniformly; the all-pole upper bound on the integral in (2) with $h_0-o(1)$ bounds $t_n$ from above, and the restricted lower bound with $h(u)\le h_0+\epsilon$ bounds it from below. It follows that $\nu_n(h\ge h_0+\epsilon)\to0$ for every $\epsilon>0$, since the integral there after multiplication by $n^m$ is exponentially smaller in $\log n$.

For $t=t_n+z/(nh_0)$, uniformly on bounded $z$ ranges,
\[
 n(q_u(t)-q_u(t_n))= z h(u)/h_0+o(1).
\]
Using (2) and (4), the intensity in $(u,z)$ relative to $\nu_n(du)\,dz$ is
$(a_f(u,t)/(h_0 A(u)))\exp[-z h(u)/h_0+o(1)]$, approaching $e^{-z}$ in $L^1(\nu_n)$ uniformly on bounded $z$ intervals. This proves the claimed first intensity even after moving pole maps. Using $q'_u(t)\ge c>0$ uniformly through a fixed small-height range, integration in (4) also bounds expected counts with $Z_{C,n}\ge z$ by $C e^{-c' z}+o(1)$ for every fixed $z>0$, uniformly as needed to remove a large fixed upper cutoff.

Low-contact candidates are negligible. For $j\le m$ signed independent normals forming columns of a matrix $W$, distance $T_j$ of their affine span from zero satisfies $s_{\min}(W)\le\sqrt j\, T_j$, since any affine combination's coefficient vector has norm at least $1/\sqrt j$. If $s_{\min}(W)\le C\epsilon$, at least one column is within $C'\epsilon$ of the span of the others: take the largest absolute coordinate in a unit coefficient vector that witnesses the small singular value. Conditional on the other columns this is an $O(\epsilon^2)$ probability by bounded density and codimension at least two. This holds for every sign choice and $j$ (the one-contact case cannot be small). For heights from the bottom of the window up to $K\log n/n$, Mecke now bounds the low-contact contribution by $C n^j n^{-m+o(1)}O((\log n/n)^2)=o(1)$. Choose $K$ so large that beyond this height $n q_u(t)\ge(m+2)\log n$ uniformly, and use the trivial tuple bound. For fixed-count samples all these bounds remain uniform with counts $k=n+O(n^{3/4})$, since the belt exponent for the relevant heights acquires only $O(n^{-1/4}\log n)$ error, and $(k)_{m+1}/n^{m+1}\to1$.

## 3. Uniform control of anisotropic Palm differences

Here are the changes required in the uniform proof's pair and Palm estimates. Fix a compact height-mark window, of physical width $O(1/n)$ about $t_n$ and with upper/lower height ratio tending to one. Write $q_*=\min_{u}q_u(t_-)$ for the lower height's smallest belt mass; $n q_*=m\log n+o(\log n)$. The positive-volume sector in a belt of the second ball missed by the first's belt still works for distinct disjoint inballs. Since $f$ is bounded above and below, the sector has mass at least a fixed positive fraction of $q_*$. Thus the union mass lower bound remains $(2-\gamma)q_*$ for some $\gamma<1$. Similarly the far overlap upper bound is at most $\|f\|_\infty$ times the uniform bound. The shared-contact conditional Jacobian bounds are multiplied by at most fixed constants $\|f\|_\infty^{m+1-k}$. Choose again $\gamma<\alpha<1$ for separation cutoff $D=n^{-\alpha}$. All near bounds for ordered pairs (disjoint or with $k$ shared normals) have exactly the negative powers from the uniform theorem, multiplied by $n^{o(1)}$ in place of exact void constants. All far shared-contact powers remain negative. For far disjoint pairs, use the product of the two *actual* one-point intensity densities and the overlap ratio $\exp(n\mu_f(B_1\cap B_2))=1+o(1)$, where $\mu_f=f\sigma_m$. Thus the far pair integral is bounded by the squared total expected count in the window times $1+o(1)$; no crude bound by $n^{o(1)}$ is required.

To estimate old candidates lost after the root's normals are inserted or its open belt is deleted, use (4) before integrating over contact shapes. The resulting unnormalized full-candidate measure in the window is bounded by $n^{o(1)}$ times a rotationally invariant reference measure of bounded total mass: take normalized Lebesgue height law on the compact window, base uniform pole and independent uniform equatorial directions. The assertion follows from the uniform boundedness of the contact map Jacobian, $\prod_j f(w_j)$, height-width $O(1/n)$, and $e^{-nq_*}=n^{-m+o(1)}$. Under the reference law the pole and every contact normal separately has uniform direction, so the rate of olds lost through a fixed inserted normal or a fixed root belt is $O(n^{o(1)}t_n)=o(1)$ uniformly in the chosen root. New candidates that use inserted normals are covered by the shared-contact estimates. The other new candidates require a deleted normal in their belt, giving the same extra factor $1-\exp[-n\mu_f(B_1\cap B_2)]$, hence negligible for far pairs and harmless for near pairs. Averaged over a root category of positive limiting intensity the same Palm symmetric-difference bound therefore holds. The bounded-window Laplace argument and fixed-count prefix coupling of the uniform theorem now apply unchanged, using the intensity conclusions above and $q_u(t_+)=O(\log n/n)$ uniformly to bound newly inserted lines hitting old optimal inballs. This proves the Gumbel and full marked assertions.

## 4. Explicit nondegenerate minima

For $f\in C^2$, symmetric latitude integration gives $q_u(t)=h(u)t+O(t^3)$ uniformly: at fixed $u$ expand the smooth slice density in signed latitude, integrate over $[-t,t]$, and the linear term integrates to zero. Consequently $nq_u(t_n)=n h(u)t_n+o(1)$ uniformly; here the extra power matters for an additive-constant centering. Write $b_n=n h_0t_n$. The local Taylor expansion of $h$ at each minimum and fixed positive gap off their neighborhoods give the Laplace equivalent
\[
 \int A(u)e^{-nq_u(t_n)}d\bar\sigma_m(u)
 \sim e^{-b_n}\frac{2}{|S^m|}
              \left(\frac{2\pi h_0}{b_n}\right)^{m/2}
                       \sum_i\frac{A(u_i)}{\sqrt{\det H_i}}.
\]
The factor $2/|S^m|$ is the density of projective uniform measure in normal coordinates at any pole (local lift with two representatives on the sphere). The same expansion with a bounded continuous test in the whitened displacement yields the mixture of standard Gaussians with the stated weights. Finally (2), $b_n\sim m\log n$ and the displayed equivalent give (3). Product intensity of the marked process implies the corresponding independence for the extreme winner as well.
