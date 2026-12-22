# The exact weak-survival threshold on period-two contact-process trees

Let \(T_{n,a}\) be the rooted period-two tree with \(n\) children of every hub and \(a\) children of every intermediate vertex. Use the standard contact process (recovery rate one at each vertex and infection rate \(\lambda\) on each oriented nearest-neighbor edge), and let \(\lambda_1(n,a)\) be the threshold for survival forever from the root with positive probability. Then as \(n\to\infty\), **uniformly over positive integers \(a\)**,
\[
                    \lambda_1(n,a)\sim
                       \sqrt{\frac{\log(1+1/a)}{n}}.                       \tag{1}
\]
Thus \(\sqrt n\,\lambda_1(n,1)\to\sqrt{\log 2}\), and if \(a=a_n\to\infty\) the threshold is asymptotic to \(1/\sqrt{n a_n}\). This answers the entire period-two subcase of [Huang–Durrett (2019), Problem 1](https://arxiv.org/pdf/1909.10441#page=2), which asks for weak-survival asymptotics on \((n,a_1,\ldots,a_k)\) trees. It does not assert the longer-period asymptotics. Their local-survival \(\lambda_2\) results and [corrigendum](https://doi.org/10.1214/23-ECP518) concern a different threshold. [Huang (2020)](https://doi.org/10.1214/20-EJP483) proves the existence of two transitions for periodic trees but does not calculate the weak threshold here. The shifted geometric off-hub loss used below is already Eq. (4.1) of Huang–Durrett. The new ingredients are the weak-infection limiting star's exact occupation integral and the colony comparison that controls feedback rather than discarding it in an upper bound.

## 1. Uniform moments for one star at the weak scale

Partition \(T_{n,a}\) into disjoint stars, each consisting of a hub and its \(n\) outgoing intermediate leaves. The edges between stars join a leaf to each of its \(a\) child hubs, so a hub only has one edge going back to its parent star. Consider the isolated \(n\)-leaf star. Write \(J\) for its infected leaf count, \(I\) its hub indicator, \(\tau\) extinction time, \(B=\int_0^\tau I_t\,dt\) the total on-hub time and \(A=\int_0^\tau J_t\,dt\) the total leaf occupation. Uniformly for \(0<\lambda\sqrt n\le C\) and starting with hub infected and at most one infected leaf, \(B\) has a uniform exponential tail.

Indeed erase the time spent with the hub off. This leaves an on-time Markov chain at leaf count \(j\) with births \(\lambda(n-j)\), deaths \(j\), and at rate one a loss by \(G\), where \(G\) is geometric (failures before first success) with success probability \(\lambda/(1+\lambda)\). Kill the chain if \(G\ge j\), including \(j=0\). To see the rule, when the hub is off and \(j>0\) the two hazards are \(j\lambda\) for reinfection and \(j\) for a leaf recovery, independently of the waiting time, so one can pre-sample the geometric loss at the start of the off episode. The lifetime of this killed chain is precisely \(B\). For \(W(j)=\exp(j/\sqrt n)\), \(W(\dagger)=0\), the birth/death contribution to its generator divided by \(W\) is at most \(C_1-j/(2\sqrt n)\), and a loss cannot increase \(W\). For \(j\le D\sqrt n\) the rate-one loss kills with probability \((1+\lambda)^{-j}\ge e^{-CD}\). First choose \(D\) with \(C_1-D/2<-1\). Then choose \(K\) large so that the test \(K+W(j)\), zero at the cemetery, has generator at most \(-1\) on \(j\le D\sqrt n\) (use the kill contribution \(-K e^{-CD}\)). On \(j>D\sqrt n\) its generator is at most \(-W(j)\). Consequently the generator is at most \(-c(K+W(j))\) everywhere alive, with \(c>0\) depending only on \(C\). The stopped exponential test gives the uniform tail from \(j\le1\).

The number \(N\) of on episodes, including the last, also has a uniform exponential tail: if \(N\ge k\), either \(B>k/2\) or the independent rate-one on-time recovery clock has at least \(k-1\) marks by time \(k/2\). For each on episode length and its subsequent off episode, the conditional \(p\)-th moment of their total, given existence of the on episode and the earlier history, is at most \(C_p(\log(n+1))^p\). The on time is exponential with mean one, while an off episode is dominated by the sum of independent exponentials with rates \(1,\ldots,n\), by the conditional \(j(1+\lambda)\) waiting rates until reinfection or total leaf loss. Thus Minkowski, summing over episode indices with the exponential \(N\) tail, yields \(\|\tau\|_p=O_p(\log(n+1))\).

The integrated leaf count satisfies, with \(j_0=J_0\),
\[
 \mathbb E A=j_0+n\lambda\,\mathbb E B
                       -\lambda\,\mathbb E\int_0^\tau I_tJ_t\,dt,\qquad
 \|A\|_2=O(\sqrt n).
 \tag{2}
\]
For the latter, let \(A_t^-,A_t^+\) be the recovery and infection compensators of leaf-count jumps, stopped at extinction, so \(A_t^-=\int_0^{t\wedge\tau}J_s\,ds\) and \(A_t^+\le n\lambda B\). The signed compensated martingale satisfies \(J_{t\wedge\tau}=j_0+A_t^+-A_t^-+M_t\), with \(\mathbb E M_t^2=\mathbb E(A_t^++A_t^-)\). First taking expectations gives \(\mathbb E A_t^-=O(\sqrt n)\); then \(A_t^-\le j_0+A_t^++M_t\) and the uniform second moment of \(B\) give the bound in (2), uniformly in \(t\). Passage to extinction gives the identity as well. If the star starts from only a single infected leaf, the chance it ever infects the hub is \(\lambda/(1+\lambda)\); on that event its first infected-hub state has one infected leaf. In particular for this start \(\mathbb E B=O(\lambda)\) and \(\mathbb E A=O(1)\), by the first leaf's pre-infection occupation plus (2).

## 2. The exact limiting hub-on occupation

Start the star with its hub alone. Along any sequence with \(\lambda\sqrt n\to c>0\), at the start of an on episode take \(J/\sqrt n\to x\). Its length \(\eta\) is an independent \(\mathrm{Exp}(1)\). At the end of the on episode, the scaled leaf count tends to \(y=c+(x-c)e^{-\eta}\): conditional on that length the leaves evolve independently, with conditional mean divided by \(\sqrt n\) equal to
\[
  (J/\sqrt n)e^{-(1+\lambda)\eta}
       +\frac{\lambda\sqrt n}{1+\lambda}(1-e^{-(1+\lambda)\eta}),
\]
and conditional variance after scaling at most \((J+n\lambda)/n\). The following loss divided by \(\sqrt n\) tends to an independent \(\mathrm{Exp}(c)\) (rate \(c\)); the limiting restart is at \(y-G_{\infty}\) if \(G_{\infty}<y\), otherwise it is killed. Induction at a fixed number of episodes applies since the limiting loss is continuous. When \(c=0\) the first scaled leaf count tends to zero and the loss divided by \(\sqrt n\) escapes to infinity, so with probability tending to one the first recovery is terminal. The uniform exponential tail of \(N\) gives convergence of its mean in both cases. Since \(\{N\ge i\}\) is determined before on episode \(i\), \(\mathbb E B=\mathbb E N\) both in the star and the limiting process.

For \(c>0\), use normalized leaf count \(u=x/c\in[0,1]\) and \(\theta=c^2\). The next pre-loss count in these units is uniform on \([u,1]\); the loss has rate \(\theta\). Let \(F(u)\) be the expected number of on episodes, including the present one. This is bounded since at each recovery the chance to kill is at least \(e^{-\theta}\). With \(H(y)=\theta\int_0^y e^{-\theta(y-z)}F(z)\,dz\), the one-step recursion is
\[
       (1-u)(F(u)-1)=\int_u^1 H(y)\,dy,\qquad H'=\theta(F-H).
\]
The averaged continuity first gives continuity of \(F\), including by the limit at 1, and differentiation in the interval gives
\[
 (1-u)F''+(\theta(1-u)-2)F'=-\theta,\qquad F'(0)=F(0)-1.
\]
Write \(v=1-u\). The derivative of \(F(1-v)\) is
\[
       -\frac{e^{\theta v}-1-\theta v}{\theta v^2};
\]
this follows by the integrating factor \(v^2e^{-\theta v}\), with its integration constant zero forced by boundedness at \(v=0\). The boundary equation at zero therefore gives
\[
              \lim \mathbb E_{\rm hub} B
                      =F(0)=\frac{e^{c^2}-1}{c^2},                       \tag{3}
\]
with value 1 at \(c=0\).

## 3. Lower and upper colony processes for global survival

For the lower comparison forbid all feedback from a child star into its parent. In a star first entered through its hub, run the isolated star, and permit the first transmission along each leaf-to-child-hub edge (suppress subsequent transmissions along that same edge). A child is entered from no other parent, and its stars' internal and outgoing Poisson systems are fresh independent ones at its entry time. Thus the genealogy of visited stars in this subprocess is an ordinary Galton–Watson tree. If \(A_\ell\) is the leaf occupation time of leaf \(\ell\) in the parent star, its mean offspring is
\[
     a\sum_{\ell=1}^n\mathbb E[1-e^{-\lambda A_\ell}]
      =a\lambda\,\mathbb E_{\rm hub} A+O(a\lambda^2\sqrt n\,\log(n+1)).
 \tag{4}
\]
Indeed \(\sum_\ell A_\ell^2\le\tau A\) and (2) and the \(\tau\) moment bound give this estimate by Cauchy–Schwarz. Infinitely many births in that genealogy imply survival in physical time; for fixed \(n,a,\lambda\) potential transmission rates per colony are bounded, so the pure-birth bound prevents finite-time explosion.

For the upper comparison give each individual star colony its own independent internal contact dynamics and create a fresh colony at every allowed external arrow to another star, even if colonies are already present there. There are two types, hub-seeded and leaf-seeded. A downward birth creates a hub-seeded star; an upward birth, from an infected hub through its unique parent edge, creates a leaf-seeded star. Let \(D_H,D_L\) be the two expected numbers of downward births, and \(U_H,U_L\) the two expected numbers of upward births. The mean matrix with parent type indexed by rows is bounded entrywise by
\[
     \begin{pmatrix}
          D_H & \lambda\,\mathbb E_{\rm hub}B\\
          a\lambda\,\mathbb E_{\rm leaf}A & \lambda\,\mathbb E_{\rm leaf}B
      \end{pmatrix},
      \qquad D_H=a\lambda\,\mathbb E_{\rm hub}A .
\]
The root has no parent; for this upper matrix one can give it a dummy parent reproduction of the same type. This process dominates the original contact process in the union of infected vertices. To check the coupling, if an actually infected site has precisely one infected colony copy, use that copy’s rate-one recovery for the actual site; if it has several, let the actual site recover independently at rate one while no single copy recovery can remove it from the union. For a birth from an actually infected neighbor to a site absent from the union, use the rate-\(\lambda\) arrow of one designated infected copy (selected from the current state). It adds the site to the union and to the actual infection; if the target is already in the union its actual birth may be independent. This realizes the correct actual transition rates without changing independent colony generative rates. The upper process dies if the bounding mean matrix has spectral radius less than one, since then the expected total number of colonies is finite.

At the candidate rates \(\lambda=(1\pm\delta)\sqrt{\log(1+1/a)/n}\), \(n\lambda^2=O(1)\) and \(a\lambda^2=O(1/n)\), uniformly in \(a\). The lower mean in (4) differs from \(D_H\) by \(o(1)\). For the upper matrix the off-diagonal product is \(O(a\lambda^2)=o(1)\) by the leaf-seeded estimates, and \(U_L=O(\lambda^2)=o(1)\). Its spectral radius therefore differs from \(D_H\) by \(o(1)\), even if the downward leaf-seeded entry itself grows. From (2), uniformly at these rates,
\[
 D_H=a n\lambda^2\,\mathbb E_{\rm hub}B+o(1).
\]
Along a subsequence with \(a\) fixed, (3) gives its limit \(a[(1+1/a)^{(1\pm\delta)^2}-1]\), strictly below or above one according to the sign. Along \(a\to\infty\), the \(c=0\) case gives the limit \((1\pm\delta)^2\). Any sequence of integer \(a\)'s has a subsequence of one of these two kinds. Thus for every fixed \(0<\delta<1\) the lower candidate rate below the equivalent is in extinction and the upper candidate rate gives survival for all sufficiently large \(n\), uniformly in \(a\). Monotonicity then proves (1).
