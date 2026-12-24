# Voter model with new opinions: Poisson census and mutation-age process on the torus

**Campaign priority.** The [earlier spatial diversity manuscript](aldous-fill-voter-opinion-diversity-functional-central-limit.md) already gives the positive-strength mean and variance, joint age–abundance Brownian fluctuations, and deterministic Poisson coupling for early ages. The increments here are the total-count shifted-Poisson total variation law and the treatment uniform through vanishing mutation strength; do not count another positive-strength Gaussian result.

**Source and prior.** [Aldous–Fill, §§14.3.4–14.3.6](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch14.S3.html) define the infinite-allele voter model and give the coalescing/death representation. They state the macroscopic size-biased component law in Proposition 14.17 under \(\lambda\tau_0\to\theta\), but §14.3.6, “Number of components,” is a placeholder. The present subject is this total number, not a new GEM claim. [Bramson–Cox–Durrett, 1996](https://doi.org/10.1214/aop/1041903204), Theorems 2–3, treat a square of area \(\alpha^{-r}\) **in the infinite \(\mathbb Z^2\) equilibrium**, obtaining the leading in-probability count for \(r\ge1\) (including \(r=1\)) and a bounded-scale distribution for fixed \(r<1\). Their discussion on p.1730 explicitly anticipates the Poisson counting mechanism for raw early mutations, and their proof controls depletion and the density to first order. [Bramson–Cox–Durrett, 1998](https://doi.org/10.1214/aop/1022855647), Theorems 1–3, use boxes of side \(L\ge c\alpha^{-1/2}\) (and \(L\ge c\alpha^{-1/2}(\log(1/\alpha))^2\) for the refined theorems) in infinite \(\mathbb Z^d\), \(d\ge2\), for the log-abundance profile and histogram results; their Lemma 2.1 gives Poisson domination of active killing counts. The log-size profiles \(u^2\) in \(d=2\), \(u\) in \(d\ge3\), are prior in that setting; below the variable is mutation *age*, with a process fluctuation theorem. Neither paper gives the whole finite torus law in the \(\alpha\tau_0=O(1)\) regime below, its total variation, or the actual variance. In \(d=2\) at positive fixed \(\alpha\tau_0\) the side length here is smaller than the 1998 box scale by order \(\sqrt{\log L}\). The proof exploits the finite torus and its final common ancestry; it does not claim their infinite-box theorems.

**Model and theorem.** On the nearest-neighbour side-\(m\) torus with even \(m\to\infty\), fixed \(d\ge2\), put \(n=m^d\). Every site copies a uniformly selected neighbour at rate one and mutates at rate \(\mu_m>0\) to a fresh type. Let \(D_m\) be the number of types present over the *whole torus* at stationarity. Write \(\tau_{0,m}=\mathbb E_\pi H_0\) for the mean hitting time of zero from a uniform start of the rate-one walk and \(\theta_m=\mu_m\tau_{0,m}\). For every sequence \(0<\theta_m=O(1)\), put \(a_2=1/2\) and \(a_d=1\) for \(d\ge3\). Then
\[
 \mathbb E D_m-1\sim a_d\theta_m\log n,\qquad
 \operatorname{Var}(D_m)\sim a_d\theta_m\log n,\qquad
 d_{\rm TV}\bigl(\mathcal L(D_m),\,\mathcal L(1+\operatorname{Poi}(\mathbb E D_m-1))\bigr)\longrightarrow0.          \tag{1}
\]
The two relative asymptotics include \(\theta_m\log n\to0\). In particular \(\theta_m\log n\to z<\infty\) gives \(1+\operatorname{Poi}(a_d z)\) in TV, while \(\theta_m\to\theta>0\) gives a Gaussian centered by the actual mean at scale \(\sqrt{a_d\theta\log n}\). The factor \(1/2\) in \(d=2\) differs from what extrapolating the macroscopic Ewens/GEM law down to all microscopic types would suggest.

Each represented type has a unique age, the backward time of its founding mutation. Let \(K_t\) be the number of particles in ordinary **unkilled** coalescing walks started fully occupied, and \(T=n/(\log n)^8\). The age point process on \([0,T]\) is asymptotically at vanishing TV distance from the Poisson point process with deterministic intensity \(\mu_m\mathbb E K_t\,dt\) there. If \(\theta_m\to\theta>0\), let \(Z_m(u)\) count present types of age at most \(n^u\), \(0\le u\le1\), and set
\[
             I_m(u)=\mu_m\int_0^{n^u\wedge T}\mathbb E K_t\,dt .
\]
Then \((Z_m(u)-I_m(u))/\sqrt{a_d\theta\log n}\) converges in \(D[0,1]\) with its \(J_1\) topology to \(W(u^2)\) in \(d=2\) and \(W(u)\) in \(d\ge3\), for standard Brownian motion \(W\). The deterministic centering \(I_m(u)\) is exact as displayed; no estimate at scale \(\sqrt{\log n}\) replacing it by its leading equivalent is needed.

## 1. Unkilled density, negative occupancy correlation and the short horizon

Let \(\ell=\log n\) in \(d=2\), and \(\ell=1\) in \(d\ge3\). With \(b=n\ell\), \(\tau_{0,m}\asymp b\). In fact \(\tau_{0,m}\sim n\log n/\pi\) in \(d=2\) and \(\tau_{0,m}\sim n/\gamma_d\) in \(d\ge3\), where \(\gamma_d\) is the escape probability of ordinary simple random walk from a neighbour of zero. These are the standard centered Green diagonal identities on the transitive torus: \(\tau_{0,m}\) is the sum of \(1/\lambda_z\) over nonzero Fourier eigenvalues of minus the rate-one generator. Near zero in \(d=2\) they are \(\pi^2|z|^2/m^2\) to leading order, giving \(2m^2\log m/\pi\); in \(d\ge3\) the integrable singularity yields the infinite Green value \(1/\gamma_d\) after division by \(n\). The worst expected hitting time is \(O(b)\), by the same centered Green expansion applied to the difference of two entries (or transitivity and the random target identity).

We use [Cox, 1989, §4 Proposition (4.1), printed p.1352](https://www.stat.berkeley.edu/~aldous/260-FMIE/Papers/cox_1989.pdf#page=21), which gives, for even side \(m\), all \(t\ge1\), \(\mathbb E K_t\le C(1+n\log(2+t)/t)\) in \(d=2\), and \(C(1+n/t)\) in \(d\ge3\). For \(t<1\) use \(K_t\le n\). Also the full coalescence time \(\mathcal C\) from any starting subset has \(\mathbb P(\mathcal C>s)\le C e^{-cs/b}\) uniformly: [Oliveira, Theorem 1.1](https://arxiv.org/abs/1009.0664) gives the worst expected coalescence time \(O(b)\), and applying the Markov property to repeated intervals of a fixed multiple of \(b\) gives the tail.

At a fixed time, the distinct-site occupancy probabilities satisfy the product upper bound for any fixed number \(p\) of sites. For clarity, this follows from [Reimer's BKR inequality](https://doi.org/10.1017/S0963548399004113), by a finite-step independent-arrow approximation. For a finite torus and a fixed terminal time, give each site/step one independent arrow, with appropriate small probability of a jump, and otherwise a hold. The target occupancy is certified by an ancestral path from a site occupied at time zero. Paths reaching distinct terminals are vertex-disjoint at every common layer, because each occupied vertex has a unique outgoing arrow in that step. They thus use disjoint arrow variables, giving a disjoint occurrence of all target events. BKR applies to this finite product law (encode the independent finite-valued arrows by bits, first approximating their probabilities by dyadic rationals), and iteration gives the product bound. At each step the chance of multiple simultaneous moves in the fixed finite graph is \(O_m(\Delta^2)\), so the arrow dynamics converge to continuous time when the step \(\Delta\to0\). In particular
\[
       \operatorname{Var}(K_t)\le \mathbb E K_t,\qquad
       \|K_t\|_p\le C_p\mathbb E K_t\quad(p\ge1\text{ fixed}).              \tag{2}
\]
The latter follows by factorial moments, since \(K_t\ge1\). This is the usual negative-occupancy comparison also obtained by Arratia, used in the above 1996 work.

Put \(\lambda_m=\mu_m\int_0^T \mathbb E K_t\,dt\). For fixed \(0<u\le1\),
\[
 \lambda_m\sim a_d\theta_m\log n,\qquad
 I_m(u)/\lambda_m\longrightarrow
           \begin{cases}u^2,&d=2,\\u,&d\ge3.\end{cases}                    \tag{3}
\]
For \(d=2\), the torus one-site occupancy through \(T\) differs from that on \(\mathbb Z^2\) by an error smaller than any inverse power of \(n\), uniformly in \(0\le t\le T\). Couple all arrows from sites in an embedded box of radius \(m/4\) about the observed site. If an ancestral trajectory to the observed site stays inside, its arrows agree. If not, there must be an entrance from outside followed by travel of length at least \(m/4-O(1)\) by time \(t\). Count such entrance arrows in the two systems; at any entrance its future arrow walk is an ordinary walk. Poisson conditioning/strong Markov and the exponential displacement estimate give probability \(O(mT)\exp[-c m^2/(T+m)]\), uniformly in \(t\le T\). The exponential displacement estimate, including the path maximum, follows by exponential martingales of the embedded-coordinate walks with tilt a constant times \(m/(T+m)\). A selected path staying inside need not avoid other coalescences; its trajectory is the same unique arrow path regardless of them. Thus [Bramson–Griffeath, 1980, Theorem 1′](https://doi.org/10.1007/BF01013315), \(\rho(t)\sim(\log t)/(\pi t)\), gives the planar case of (3) by integration. For \(d\ge3\) the torus is uniformly transient (integrate its Fourier heat upper bound \((1+t)^{-d/2}+1/n\) up to its order-\(m^2\) relaxation time). [Hermon–Li–Yao–Zhang, Theorem 1.11](https://arxiv.org/pdf/2105.11585#page=8) gives \(t\,\mathbb E K_t/\tau_{0,m}\to1\) whenever \(t\to\infty\) and \(t=o(n)\): here the mean meeting time of two uniforms is exactly \(\tau_{0,m}/2\) by the rate-two difference walk. The sequential statement implies uniform convergence on \([\log n,T]\) by contradiction via a bad time sequence, while the initial integral is \(O(n\log\log n)\) by the Cox bound. Integrating gives (3). At \(u=0\) the normalized integral tends to zero; monotonicity and continuity of the limiting functions upgrade the normalized time change to uniform convergence on \([0,1]\).

## 2. Raw early mutations and exact depletion bounds

Use the stationary graphical construction, tracing arrows backward from every current site. Mutations are independent rate-\(\mu_m\) Poisson marks at sites. A raw lineage follows arrows and coalesces, but ignores all mutations. An actual lineage stops at its first mutation; a represented type corresponds to one such stopped cluster. This determines all types in finite backward time almost surely, since every one of the \(n\) original paths has a first mark.

Conditional on the entire copy-arrow graph, the point measure \(P\) of raw early mutations on \([0,T]\) is Poisson with intensity \(\mu_m K_t\,dt\). Its count has random parameter \(\Lambda=\mu_m\int_0^T K_tdt\). The deterministic-intensity distance for these point processes, even jointly with the arrow graph and all later mutation marks, is at most
\[
    \mu_m\int_0^T\mathbb E|K_t-\mathbb E K_t|\,dt
       \le C\mu_m\sqrt{nT\ell}=o(1),                                      \tag{4}
\]
by (2) and the density upper bound. This uses the common-part Poisson coupling for two intensity measures, conditionally on the fixed graph/late marks; the deterministic Poisson law is independent of them. Also \(\operatorname{Var}\Lambda\le C\mu_m^2 nT\ell=o(\lambda_m)\), by Minkowski and the same bounds.

If a raw early mutation is not represented, every initial descendant path leading to it has an earlier mutation. Conditional on the copy arrows one can pick a deterministic one of these paths, which has length \(t\) for a raw mark at age \(t\). Campbell's formula for the raw Poisson process bounds the expected number \(D_{\mathrm{bad}}\) of unrepresented early marks by
\[
        \mathbb E D_{\mathrm{bad}}\le
               \mu_m^2\int_0^T t\,\mathbb E K_t\,dt\le\mu_m T\lambda_m.     \tag{5}
\]
The test path is chosen from the arrows, not from earlier mutation marks. Thus with probability \(1-o(1)\) the entire raw early age point process is the actual one, proving the point-process assertion. We also need (5) in quadratic mean for (1). From (2) and Minkowski, \(\|\Lambda\|_p\le C_p\lambda_m\). The fourth Poisson moment gives \(\mathbb E |P([0,T])|^4\le C(\lambda_m+\lambda_m^4)\). With \(D_{\mathrm{bad}}\le P([0,T])\), Cauchy–Schwarz and (5) give
\[
        \mathbb E D_{\mathrm{bad}}^2
             \le C \lambda_m\sqrt{(1+\lambda_m^3)\mu_m T}
             =o(\lambda_m),                                             \tag{6}
\]
uniformly even if \(\lambda_m\to0\), since \(\lambda_m=O(\log n)\) and \(\mu_m T=O((\log n)^{-8})\).

## 3. Late types, and independence at the right level

Start at time \(T\) with the full *raw* ancestor set at that time, and take its first-mutation types from then on. Let \(L\ge1\) be its number of distinct types. This variable depends on the arrows and on the marks after \(T\), not on the early marks. Write \(L_{\rm act}\) for the actual late types, when the ancestor set at \(T\) has already been pruned by early mutations. Then \(L_{\rm act}\le L\), and
\[
                    \mathbb E(L-L_{\rm act})\le\mu_m T\,\mathbb E L.      \tag{7}
\]
Indeed, conditional on **all arrows and late mutation marks**, for each of the \(L\) late types choose one ancestor at age \(T\) whose first subsequent mutation produces this type. Choose one original age-zero vertex whose raw path leads to that ancestor. If the chosen path has no early mutation then that type remains represented. The conditional probability it has an early mark is at most \(\mu_m T\); no joint independence among the chosen paths is needed. This is a deterministic-time decomposition, not an independence assertion at a mutation-selected stopping time.

The excess \(L-1\) is bounded by the number of raw marks between \(T\) and the pure coalescence time \(\mathcal C\) (zero if \(\mathcal C<T\)), because there is at most one lineage remaining after pure coalescence, and each earlier represented late type requires a raw mark. Conditional on all arrows this upper bound is Poisson with parameter \(\mu_m\int_T^\infty K_t\mathbf1_{\{\mathcal C>t\}}dt\). On \([T,b]\) the \(L^p\) norm of \(K_t\), for \(p=1,2\), is at most \(C b/t\) by (2) and Cox. Beyond \(b\), \(K_t\le K_b\) and the conditional tail of \(\mathcal C\) given the arrows through \(b\) is at most \(C e^{-c(t-b)/b}\) by the uniform coalescence bound. Also \(\|K_b\|_2=O(1)\). Minkowski thus bounds the first and second norms of the parameter by \(O(\theta_m\log\log n)\), giving
\[
 \mathbb E(L-1)\le C\theta_m\log\log n,\qquad
 \mathbb E(L-1)^2\le C\{\theta_m\log\log n+(\theta_m\log\log n)^2\}.         \tag{8}
\]
Moreover \(L_{\rm act}=0\) implies a chosen fixed initial vertex's raw path had an early mark, so \(\mathbb P(L_{\rm act}=0)\le \mu_m T\). Thus (8) also bounds \(\mathbb E(L_{\rm act}-1)^2\) with an added \(\mu_m T\). This is \(o(\lambda_m)\), by (3), uniformly over all bounded positive \(\theta_m\).

## 4. Total variation, actual variance, and log-age process

The real count is \(D_m=P([0,T])-D_{\mathrm{bad}}+L_{\rm act}\). Estimates (5), (7) and (8) make its law TV-close to that of \(P([0,T])+L\), and the joint Poisson coupling (4) makes that law TV-close to \(\operatorname{Poi}(\lambda_m)+L\) with the Poisson variable independent of \(L\). For a Poisson variable of parameter \(\lambda\), the TV change under a positive integer shift \(j\) is at most \(Cj/(1+\sqrt{\lambda})\): the unit-shift distance is its maximum point mass, then telescope by \(j\). Using (8), the distance to \(1+\operatorname{Poi}(\lambda_m)\) is at most \(o(1)+C\theta_m\log\log n/(1+\sqrt{\lambda_m})=o(1)\) for every bounded \(\theta_m\). This explicitly covers bounded and vanishing \(\lambda_m\) as well as a large mean. By (5), (7) and (8),
\[
 |\mathbb E D_m-1-\lambda_m|
    \le C\theta_m\log\log n+\mu_m T(\lambda_m+\mathbb E L)=o(\lambda_m).
\]
Replacing the Poisson parameter by \(\mathbb E D_m-1\) is harmless by the same bound on shift distances (couple different means by adding an independent Poisson of the mean difference); the difference divided by \(1+\sqrt{\lambda_m}\) tends to zero, not just relatively. Finally \(\operatorname{Var}(P([0,T]))=\lambda_m+\operatorname{Var}\Lambda\sim\lambda_m\), and (6) and the late quadratic bound show \(\|D_m-1-P([0,T])\|_2=o(\sqrt{\lambda_m})\). This proves the variance assertion in (1), rather than merely the variance of a putative limit.

For the age process, the PPP approximation is on the entire deterministic interval \([0,T]\), with the number of actual types after \(T\) bounded by \(L\). At fixed positive limiting \(\theta\) this is \(O_{\mathbb P}(1+\log\log n)=o_{\mathbb P}(\sqrt{\lambda_m})\). Thus the age-counting path centered by \(I_m\) is, up to \(o_{\mathbb P}(\sqrt{\lambda_m})\) uniformly in \(u\), a unit-rate Poisson process centered at its time argument \(I_m(u)\). The standard Poisson functional CLT and the deterministic uniform time change (3) give the asserted \(J_1\) limit. The limit at \(u=0\) is zero since \(I_m(0)=o(\lambda_m)\).
