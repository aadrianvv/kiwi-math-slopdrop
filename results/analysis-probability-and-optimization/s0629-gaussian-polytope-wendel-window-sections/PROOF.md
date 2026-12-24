# Gaussian polytopes at the Wendel threshold: the shifted window and a random ball in section

Let \(K_{n,d}\) be the convex hull of \(n\) independent standard Gaussian vectors in \(\mathbb R^d\), where \(d=d(n)\to\infty\).

**Shifted critical window.** For \(t\ge0\), let \(B=Z-t\) for independent standard Gaussians \(Z,G\), and let \(\theta_t\) solve
\[
 \mathbb E[B(G-\theta_t B)_+]=0 .
\]
Write \(U_t=G-\theta_t B\), \(p_t=\Pr(U_t>0)\), and
\[
 D_t=\mathbb E[B^2{\bf1}_{\{U_t>0\}}],\qquad
 q_t=\left.\frac{\partial}{\partial\theta}\Pr(G-\theta B>0)\right|_{\theta=\theta_t},
 \qquad
 \sigma_t^2=p_t(1-p_t)+q_t^2\,\frac{\mathbb E[B^2(U_t)_+^2]}{D_t^2}>0 .
 \tag{1}
\]
If deterministic points \(x_n\) have norms \(t_n\to t<\infty\), and
\[
                          \frac{n p_{t_n}-d}{\sqrt n}\longrightarrow u ,
\]
then
\[
                         \Pr(x_n\in K_{n,d})\longrightarrow\Phi(u/\sigma_t).
 \tag{2}
\]
The two diverging-sign versions give probabilities tending to one and zero. In particular at the Wendel scale, if \((n-2d)/\sqrt n\to s\) and \(n^{1/4}|x_n|\to a\ge0\), then
\[
                      \Pr(x_n\in K_{n,d})\longrightarrow \Phi\!\left(s-\frac{2a^2}{\pi}\right).
 \tag{3}
\]

**Central sections.** Under the same Wendel scaling let \(E_n\) be any deterministic subspace of dimension \(1\le k_n=o(\sqrt n)\). Let \(S_n=K_{n,d}\cap E_n\), interpreting an empty section as \(\{0\}\) for Hausdorff comparison only. There are random radii \(M_n\ge0\) such that
\[
 d_H\big(n^{1/4}S_n,\ n^{1/4} M_n B_{E_n}\big)\ \xrightarrow{\mathbb P}\ 0,\qquad
 \left(n^{1/4}M_n,\ {\bf1}_{\{S_n\text{ is nonempty}\}}\right)
 \ \Longrightarrow\
 \left(\sqrt{\tfrac{\pi}{2}(s+N)_+},\,{\bf1}_{\{s+N>0\}}\right),
 \tag{4}
\]
where \(N\) is standard normal and the nonempty indicator refers to the actual section before the convention. The indicator can equivalently be \({\bf1}_{\{0\in K_{n,d}\}}\). In a fixed-dimensional section, (4) is convergence in distribution to a Euclidean ball with that random radius, conditional on nonemptiness a strictly positive radius. This is not a statement about the inradius of the entire high-dimensional hull.

**Scope and priority.** [Wendel (1962)](https://doi.org/10.7146/math.scand.a-10655) computed the exact centered absorption probability. [Kabluchko–Zaporozhets, 2017 preprint / 2020 journal version, Theorem 1.2 and Corollary 1.1](https://doi.org/10.1017/S0001867820000075) give exact finite-\((n,d)\) probabilities for fixed noncentral points, including the task of determining absorption from their norm. In the Gaussian-mixture learning model, [Deng–Kammoun–Thrampoulidis (2022), Proposition 3.1 and (15)–(16)](https://doi.org/10.1093/imaiai/iaab002) already obtain the first-order separating threshold. Upon multiplying their rows by their labels, the fixed-signal homogeneous-separation setting is the nonabsorption problem for shifted Gaussian rows. Their variational threshold agrees with \(p_t=\inf_\theta\mathbb E(G-\theta B)_+^2\), because at the minimizing \(\theta_t\), Gaussian integration by parts gives \(\mathbb E(G-\theta_t B)_+^2=p_t\). Thus the first-order boundary is not the novelty claimed here. The additions are its explicit square-root window and the small-noncentral profile, and the random-radius joint central-section law (4). The conic fluctuation connection itself is classical; see [Goldstein–Nourdin–Peccati (2017)](https://arxiv.org/abs/1411.6265) for intrinsic-volume central limit theorems and phase transitions. A focused search did not locate the shifted window and section results above. No result on high-dimensional algorithms or computational hardness is needed for either assertion.

## 1. Cone and intrinsic-volume index

If \(d\ge n\), deterministic-point absorption is zero almost surely by affine general position, giving the relevant negative-tail case. Otherwise, by rotational invariance take \(x_n=t_n e_1\) and let \(B_i=Z_i-t_n\) be the first coordinate of the shifted rows. Let \(L\) be the kernel in \(\mathbb R^n\) of the other \(d-1\) rows. Independently of \(B=(B_i)_{i=1}^n\), \(L\) is a uniform random subspace of codimension \(d-1\). Nonnegative barycentric weights give
\[
 x_n\in K_{n,d}\quad\Longleftrightarrow\quad
 L\cap C_B\ne\{0\},\qquad C_B=\{w\ge0:B\cdot w=0\}.
\]
Condition on \(B\). For the pointed polyhedral cone \(C_B\), the intrinsic-volume index \(V_B\) can be realized as the dimension of the face containing the projection of an independent standard Gaussian \(g=(G_i)\), in its relative interior. By conic Crofton the conditional intersection probability is twice the parity-restricted tail beginning at index \(d\). It lies between \(\Pr(V_B\ge d\mid B)\) and \(\Pr(V_B\ge d-1\mid B)\): write \(h_j=\sum_{\ell\ge0}\Pr(V_B=j+2\ell\mid B)\), note that \(2h_j\) is nonincreasing in \(j\ge1\) by nesting random subspaces, and use \(\Pr(V_B\ge j\mid B)=h_j+h_{j+1}\). The zero cone gives the same conclusion directly.

To realize the projection, solve \(\sum_i B_i(G_i-\widehat\theta B_i)_+=0\). Then \(w_i=(G_i-\widehat\theta B_i)_+\) is in \(C_B\). For any \(z\in C_B\), \(g-w=\widehat\theta B+\zeta\) where \(\zeta\) vanishes on the active entries and is nonpositive on the others, so \((g-w)\cdot(z-w)\le0\). Thus \(w\) is the Euclidean projection. When nonzero it has active entries of both signs of \(B_i\) almost surely; its face dimension is its number of active entries minus one. The argument below proves existence of a score solution and nonzero projection with probability tending to one in the stated regime.

## 2. A scalar score and the active-count window

The population score \(F_t(\theta)=\mathbb E[B(G-\theta B)_+]\) is strictly decreasing with derivative \(-\mathbb E[B^2{\bf1}_{\{G>\theta B\}}]<0\). It has a unique zero, since \(B\) has both signs and \(F_t(\theta)\to\mp\infty\) as \(\theta\to\pm\infty\). The root, derivative and the quantities in (1) are continuous at every finite \(t\).

Here are the empirical details allowing the triangular sequence \(t_n\to t\). On a fixed small neighborhood of \(\theta_{t_n}\) the empirical slopes converge uniformly to the population slope there, up to an arbitrarily small error as the neighborhood shrinks: their variation from the value at \(\theta_{t_n}\) is bounded by the sample mean of \(B_i^2{\bf1}_{\{|G_i-\theta_{t_n} B_i|\le \delta|B_i|\}}\). This has expectation tending uniformly to zero as \(\delta\downarrow0\) by dominated convergence (or conditioning on \(B_i\)); the value at the center satisfies the usual law of large numbers. The empirical score at the center has mean zero and fluctuation \(O_{\mathbb P}(n^{-1/2})\). Hence the empirical score decreases through zero near \(\theta_{t_n}\) with probability tending to one, and expanding across that root gives
\[
 \sqrt n(\widehat\theta-\theta_{t_n})
  =D_{t_n}^{-1}\frac1{\sqrt n}\sum_{i=1}^n B_i(G_i-\theta_{t_n}B_i)_++o_{\mathbb P}(1).
 \tag{5}
\]
For example, existence and the \(n^{-1/2}\) scale follow by comparing the empirical score at the two endpoints of a small fixed interval where the derivative is bounded away from zero, and then integrating the slopes from the center to the root. Strictly active terms exist there with probability tending to one, because the active probability at the center stays positive and only a vanishing fraction can be lost in a shrinking neighborhood.

Uniformly for \(|\theta-\theta_{t_n}|\le C/\sqrt n\), the difference between the empirical active counts at \(\theta,\theta_{t_n}\), minus its expectation, is \(o_{\mathbb P}(\sqrt n)\). To check this, at each fixed \(\theta\) the summands differ only in a band of probability \(O(n^{-1/2}\mathbb E|B|)\), so Bernstein's bound makes their centered sum \(O_{\mathbb P}(n^{1/4}\log n)\) simultaneously on a mesh of width \(n^{-2}\) with polynomially many points. Between mesh points use the band \(|G_i-\theta_{\rm mesh} B_i|\le n^{-2}|B_i|\), of probability \(O(n^{-2}\mathbb E|B|)\). With probability tending to one, no such band on the mesh has more than \(O(\log n)\) sample points, by the binomial upper tail and union bound; the population interpolation error is smaller still. This proves the claimed uniformity, first at each fixed \(C\), then at the tight random displacement in (5).

The population active probability has derivative \(q_{t_n}=-\mathbb E[B\phi(\theta_{t_n}B)]\) there. Therefore
\[
 \frac{\#\{G_i>\widehat\theta B_i\}-n p_{t_n}}{\sqrt n}
 =
 \frac1{\sqrt n}\sum_{i=1}^n
 \left({\bf1}_{\{G_i>\theta_{t_n}B_i\}}-p_{t_n}
       +q_{t_n}D_{t_n}^{-1}B_i(G_i-\theta_{t_n}B_i)_+\right)+o_{\mathbb P}(1).
 \tag{6}
\]
The two centered terms have zero covariance, since the score term vanishes off the active event and has mean zero. The iid triangular array has uniformly bounded higher moments for bounded \(t_n\), and its variance converges to (1). Thus (6) converges to the centered normal of variance \(\sigma_t^2\). The projection is nonzero with probability tending to one, and the subtraction of one from the count is negligible. The Crofton sandwich proves (2), including the diverging-sign cases by tightness.

For clarity, the centering at finite \(t>0\) also has a scalar Mills representation. Let \(v_t=-\theta_t t/\sqrt{1+\theta_t^2}>0\). Since \(U_t\) is normal of mean \(\theta_t t\) and variance \(1+\theta_t^2\), integration by parts in \(B\) gives \(0=-t\mathbb E(U_t)_+-\theta_t p_t\). Inserting the truncated-normal mean and rearranging gives \(p_t=\bar\Phi(v_t)\) and
\[
               v_t=\frac{t^2}{1+t^2}\frac{\phi(v_t)}{\bar\Phi(v_t)}.
\]
At zero \(F_0(0)=0\), \(\partial_\theta F_0(0)=-1/2\), and \(\partial_t F_t(0)|_{t=0}=-1/\sqrt{2\pi}\). Thus \(\theta_t=-\sqrt{2/\pi}\,t+o(t)\), which yields \(p_t=1/2-t^2/\pi+o(t^2)\), \(q_t\to0\) and \(\sigma_t\to1/2\). These identities substituted in (2) give precisely (3).

## 3. A common random radius in every section direction

Split the Gaussian coordinate rows along \(E_n^\perp\) and \(E_n\). Let \(L_0\subset\mathbb R^n\) be the kernel of the transverse rows, a uniform subspace of codimension \(d-k_n\sim n/2\), and let \(T\) be their independent \(k_n\times n\) matrix of rows along \(E_n\). Define the nonnegative weight set
\[
                     W=\{w\in L_0:w\ge0,\ \sum_i w_i=1\}.
\]
The actual section is \(T W\), by the barycentric description. If \(W=\varnothing\), set \(M_n=0\) and use the stated comparison convention. Otherwise set \(M_n=\mathbb E_g\sup_{w\in W}g\cdot w\), for an independent Gaussian in \(\mathbb R^n\); \(M_n\ge0\) by comparison to any fixed weight. Conditional on \(L_0\), the support \(h_{TW}(u)\) has this same expected value for every unit \(u\in E_n\).

We use an elementary continuous random-subspace estimate: with probability tending to one, every \(w\in L_0\) satisfies \(\|w\|_1\ge c\sqrt n\|w\|_2\). For a fixed unit vector, its squared distance to \(L_0\) is a ratio of independent chi-squares in the two orthogonal dimensions to their sum, so distance below a fixed small constant has probability \(e^{-c' n}\) by chi-square concentration. A fixed sufficiently fine net of unit vectors on each coordinate support of size at most \(\delta n\) has total cardinality at most \(\exp[(H(\delta)+C\delta)n]\) (where \(H\) is binary entropy in natural units). For small fixed \(\delta>0\), the union bound gives a uniformly positive distance of all such sparse unit vectors to \(L_0\), using the net error. For any unit \(w\) with very small \(\|w\|_1/\sqrt n\), its squared tail off the \(\lfloor\delta n\rfloor\) largest coordinates is at most \(\|w\|_1^2/\lfloor\delta n\rfloor\). Normalizing the retained coordinates then gives a sparse unit vector too close to \(w\) for \(w\) to belong to \(L_0\). This proves the estimate. In particular \(\sup_{w\in W}\|w\|_2\le C/\sqrt n\).

On that event, conditional Gaussian concentration gives for each fixed unit \(u\) and \(\varepsilon>0\)
\[
 \Pr\bigl(|h_{TW}(u)-M_n|>\varepsilon n^{-1/4}\mid L_0\bigr)
 \le 2\exp(-c\varepsilon^2\sqrt n);
\]
the support as a function of \(T^\top u\) has Lipschitz constant \(\sup_{w\in W}\|w\|_2\). For a fixed-mesh \(\delta\)-net of \(\mathbb S(E_n)\), cardinality at most \((1+2/\delta)^{k_n}\), the same errors hold simultaneously with probability tending to one since \(k_n=o(\sqrt n)\). If the net errors are at most \(e=\varepsilon n^{-1/4}\), the maximum support of the nonempty section is at most \((M_n+e)/(1-\delta)\), by using a net point within \(\delta\) of its maximizing direction and the Lipschitz bound by the circumradius. Therefore
\[
                   \sup_{|u|=1}|h_{TW}(u)-M_n|
                  \le e+\frac{\delta}{1-\delta}(M_n+e).
 \tag{7}
\]
The argument and bound also hold with the comparison convention for an empty section.

Fix any deterministic unit \(u_0\in E_n\); put \(\mathcal R_n=\sup\{t\ge0:t u_0\in K_{n,d}\}\), with default zero when there is no such ray point. By Wendel, a central line meets the hull with probability \(\Pr(\operatorname{Bin}(n-1,\frac12)\ge d-1)\), whereas \(0\in K_{n,d}\) has probability \(\Pr(\operatorname{Bin}(n-1,\frac12)\ge d)\). The events are nested and their probability difference is \(O(n^{-1/2})\). Thus for \(a>0\),
\[
 \Pr(n^{1/4}\mathcal R_n\ge a)
       =\Pr(a n^{-1/4}u_0\in K_{n,d})+o(1)
       \longrightarrow \Phi(s-2a^2/\pi)
 \tag{8}
\]
by (3). In particular the scaled radial reach is tight. If the bound in (7) is \(E\), the section contains the ball of radius \(M_n-E\) whenever this is positive, and is contained in the ball of radius \(M_n+E\), by support inequalities. Hence \(|\mathcal R_n-M_n|\le E\), including the empty convention. First take fixed small \(\delta\) and \(\varepsilon=1\) in (7); (8) then gives tightness of \(n^{1/4}M_n\). Next send \(\varepsilon,\delta\) to zero to see that the scaled error in (7) tends to zero in probability, proving the Hausdorff comparison and the radial limit law. The survival function in (8) is that of \(\sqrt{(\pi/2)(s+N)_+}\).

Finally the difference in probability between nonempty \(S_n\) and \(0\in K_{n,d}\) is at most \(C k_n/\sqrt n=o(1)\), by Wendel applied to the transverse projection in dimension \(d-k_n\) and the uniform binomial atom bound. The latter origin event has probability tending to \(\Phi(s)\). Outside it the probability of positive radial reach is \(o(1)\) by the line-meeting comparison above. Together with (8), as \(a\downarrow0\) this identifies the joint law of the radius and the indicator: the zero atom comes from empty sections asymptotically, and conditional on a nonempty section the limit radius is strictly positive. This proves (4).
