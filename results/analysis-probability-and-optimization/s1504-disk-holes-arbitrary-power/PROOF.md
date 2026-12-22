# Escape from a disk with nearly quadratically many small holes

The finite-scale strengthening proved here is escape to the outer circle with any prescribed power of the hole radius, apart from a quantitatively smaller number of holes. The original existential Problem 7.40 already follows from the 1988 theorem of Lewis and Wu; see §5.

## 1. Statement and the source question

Lewis–Wu cite the earlier printing of the question in Brannan and Clunie (eds.), *Aspects of Contemporary Complex Analysis* (1980), p. 564, Problem 7.40. The 2019 source below is the later edition.

Let \(H\) be the union of \(N\) pairwise disjoint closed disks of radius \(r\) contained in \(\{|z|\le 1/2\}\). Write \(h(w)=\mathbb P_w(\tau_{\partial\mathbb D}<\tau_H)\), with value zero on \(H\), so that \(h\) is the harmonic function with the corresponding Dirichlet values on the perforated unit disk. Here Brownian paths are continuous, and the finite collection of circular boundary components are regular for the Dirichlet problem.

**Theorem.** For every \(K>0\) there exists \(0<\delta=\delta(K)<1/4\) such that for every \(0<r\le\delta\) and every such packing,
\[
       \#\{x:\ |w-x|=2r\text{ for some }w\text{ with }h(w)>r^K\}
             < \lfloor 1/r\rfloor^{\,2-\delta},
\tag{1}
\]
where \(x\) ranges over the centers. In particular, if \(N\ge\lfloor 1/r\rfloor^{2-\delta}\), at least one center has \(\sup_{|w-x|=2r}h(w)\le r^K\). Under the same count hypothesis, the proof directly gives at least \(N/19\) such centers.

Hayman–Lingham, *Research Problems in Function Theory* (Springer 2019), [book DOI](https://doi.org/10.1007/978-3-030-25165-9), p. 200, Problem 7.40, attributes to J. L. Lewis the question whether the same \(\delta>0\) in the hypotheses can also ensure for one center \(x\)
\[
            \int_0^{2\pi}h(x+2r e^{i\theta})\,d\theta\le r^{2+\delta}.
\]
This follows from (1) at \(K=4\) after reducing \(\delta\) so \(2\pi r^4\le r^{2+\delta}\). It also follows from J. L. Lewis and J.-M. Wu, *On conjectures of Arakelyan and Littlewood*, J. Anal. Math. **50** (1988), 259–283, Theorem 3 ([DOI](https://doi.org/10.1007/BF02796126), [author's copy](https://www.researchgate.net/profile/Jang-Mei-Wu/publication/225689366_On_conjectures_of_Arakelyan_and_Littlewood/links/65f3588032321b2cff7b2025/On-conjectures-of-Arakelyan-and-Littlewood.pdf)), as shown explicitly in §5. Their paper studies harmonic measure from infinity of individual dyadic squares, with exponent \(2+\epsilon_0\) for a fixed small \(\epsilon_0>0\). The additional claim here is the arbitrary prescribed power \(K\), uniformly at radius \(2r\), together with (1)'s all-configurations count. No assertion about the entire-function conjecture is made.

The proof takes as input a packing satisfying the count hypothesis and produces good centers. This suffices for the stated count in every packing: if the set of bad centers were at least as large as the right side of (1), remove all other holes. Removing holes can only increase \(h\) pointwise, so every retained center remains bad, contradicting the existence conclusion for the retained packing.

## 2. Finding thick parents on many scales

Fix \(M\ge1024\) divisible by \(4\), eventually depending on \(K\). Divide \([-1/2,1/2]^2\) into \(M\times M\) congruent squares and iterate \(L=\lceil \log_M(1/r)\rceil\) levels, with consistent half-open cell assignment. Their side lengths are \(\ell_k=M^{-k}\) and \(r/M<\ell_L\le r\); a level-\(L\) square contains at most one center because its diameter is \(<2r\). Let \(X\) be the uniformly random center and \(Q_k(X)\) its cell at level \(k\). For a nonempty parent \(Q\) let \(p_Q\) be its conditional vector of child masses, \(u=(M^{-2},\ldots,M^{-2})\), and \(d_Q=D(p_Q\Vert u)\) the relative entropy with natural logarithms. The entropy chain rule, \(H(X)=\log N\), and \(\lfloor 1/r\rfloor\ge 1/(2r)\) give
\[
 \mathcal D:=\sum_{k=0}^{L-1}\mathbb E d_{Q_k(X)}
       =2L\log M-\log N\le \delta L\log M+4\log M .
\tag{2}
\]
Use \(D(p\Vert u)\ge 2\|p-u\|_{\mathrm{TV}}^2\), with \(\|p-u\|_{\mathrm{TV}}=\frac12\sum_j|p_j-u_j|\). For completeness, aggregate the coordinates where \(p_j>u_j\) and their complement by the log-sum inequality and use second derivative \(\ge4\) of Bernoulli relative entropy as a function of its first parameter.

Call a chosen edge \(Q_k(X)\to Q_{k+1}(X)\) heavy if its child mass in \(p_{Q_k(X)}\) exceeds \(1/M\). A parent which has any heavy child has total variation distance at least \(1/M-1/M^2\ge1/(2M)\) and discrepancy \(d_Q\ge1/(2M^2)\). Consequently the expected count of heavy edges on a uniform center's path is at most \(2M^2\mathcal D\).

For a center \(x\) and level \(k\), say \(x\) is regular from \(k\) if every initial segment of its remaining edges has at most half its edges heavy. On a single path the number of bad start levels is at most twice the total number of heavy edges: start at the first bad level, choose a witnessing interval of length less than twice its count of heavy edges, and skip all starts inside that interval. Iterate with the first bad level not yet skipped. The chosen intervals are disjoint and jointly cover all bad starts. In particular, writing \(A_k\) for the event that \(X\) is not regular from \(k\),
\[
                   \sum_{k=0}^L \mathbb P(A_k)\le 4M^2\mathcal D .
\tag{3}
\]
A cell \(C\) at level \(k\) is **good** if at least half of its centers are regular from \(k\). For any good \(C\), let \(\nu_C\) be the conditional probability on those regular centers. Every descendant cell \(C'\) of \(C\) at depth \(t\) relative to \(C\) satisfies
\[
                           \nu_C(C')\le 2M^{-t/2}.
\tag{4}
\]
Indeed, if \(C'\) has positive \(\nu_C\)-mass, follow one regular center into it. On that prefix of \(t\) edges at least \(t/2\) child fractions are \(\le1/M\). Their product, with the other fractions bounded by one, is the original conditional mass of \(C'\) within \(C\). Conditioning on a set of mass at least \(1/2\) costs at most a factor two. Thus the pruning proves a simultaneous estimate all the way to the finite terminal level, rather than a dimensional assertion only in a limit.

A parent \(Q\) will be called **thick** if \(\|p_Q-u\|_{\mathrm{TV}}\le1/(4M^2)\) and *every* child is good. The expected number of levels on the path of \(X\) failing the first condition is at most \(8M^4\mathcal D\). If the first condition holds, each child has conditional mass at least \(3/(4M^2)\); any child failing goodness implies \(\mathbb P(A_{k+1}\mid Q_k=Q)>1/(4M^2)\). By (3) the expected count of additional failures is thus \(\le16M^4\mathcal D\). The central subsquare of \(Q\), with the same center and half the side length, is the union (with the cell convention) of \(M^2/4\) children. Conditional on a thick parent the probability for \(X\) to lie there is at least \(1/4-1/(4M^2)>1/5\).

Call \(k\in\{1,\ldots,L-2\}\) favorable for \(X\) when \(Q_k(X)\) is thick and \(X\) belongs to this central half-side square. Choose \(\delta\) small depending on \(M\) so that \(L\ge8\) and \(24M^4\mathcal D\le L/4\) for all \(r\le\delta\) under (2). For example require separately \(24 M^4\delta\log M\le1/8\) and \(\log_M(1/\delta)\ge768 M^4\log M\). Then the number \(S(X)\) of favorable levels has expectation at least
\[
                \mathbb E S(X)\ge (L-2-L/4)/5\ge L/10 .
\tag{5}
\]
Since \(S(X)\le L\), inequality (5) implies \(\mathbb P(S(X)\ge L/20)\ge 1/19\).

## 3. Uniform hitting within one child scale

For a good child \(C\) of a thick parent at one of the indicated levels \(k\), let \(s=\ell_k/M\) be its side. In this range \(s\ge r\) and the final grid side is \(\le r\). Spread the mass of each center of \(\nu_C\) uniformly over its closed radius-\(r\) disk; call the resulting probability \(\mu_C\). For every \(u\in\mathbb C\) and \(0<\rho<r\), its density bound \(1/(\pi r^2)\) gives \(\mu_C(B(u,\rho))\le(\rho/r)^2\). When \(r\le\rho\le s\), choose \(t=\lfloor\log_M(s/\rho)\rfloor\), no larger than the remaining depth of \(C\). Only centers within \(2\rho\) of \(u\) can contribute. Such centers meet at most 36 grid cells of side \(sM^{-t}\ge\rho\), because each coordinate projection of their ball has length at most four grid sides. These cells are descendants of \(C\) insofar as they carry \(\nu_C\)-mass. By (4),
\[
                        \mu_C(B(u,\rho))\le 72 M^{-t/2}.
\tag{6}
\]
The terminal case \(t\) equal to the remaining depth is allowed, since \(sM^{-t}\) can equal \(r\) without violating (4). Integrate \(\mu_C(B(u,\rho))\,d\rho/\rho\) over \(0<\rho<32s\). The pieces below \(r\) and above \(s\) give respectively \(1/2\) and \(\log 32\). Between \(r\) and \(s\) each range \(sM^{-(t+1)}<\rho\le sM^{-t}\) costs \(\le72(\log M)M^{-t/2}\); summing the geometric series gives
\[
               \sup_u\int\log^+\frac{32s}{|u-y|}\,d\mu_C(y)
                    \le 100\log M .
\tag{7}
\]
This is a finite logarithmic-potential bound uniform in the number and depth of levels, including the innermost smoothed scale.

Let \(w\) be any point of the thick parent and choose its child \(C\) (at a bound shared by cells choose either child of the parent). Then \(\mu_C\) is supported on \(H\cap B(w,3s)\) since \(\sqrt2 s+r<3s\). In the disk \(B(w,16s)\) use the planar Green kernel normalized at the center by \(G(w,y)=\log(16s/|w-y|)\). Throughout the disk its formula gives \(0\le G(w',y)\le\log(32s/|w'-y|)\). The potential \(U(w')=\int G(w',y)\,d\mu_C(y)\) is continuous (compact support with bounded density), zero on the outer circle, and harmonic away from \(\operatorname{supp}\mu_C\). Moreover \(U(w)\ge\log(16/3)\), whereas \(\sup U\le100\log M\) by (7). Stopping at this support or the disk boundary, justified by boundedness and the almost surely finite exit time, gives
\[
      \mathbb P_w(\tau_H\le\tau_{\partial B(w,16s)})
                     \ge {c_0\over\log M},
                  \qquad c_0=\log(16/3)/100.
\tag{8}
\]
If \(w\in H\) the bound is automatic. Use of the support in the stopping proof is legitimate since it is a compact subset of \(H\) strictly inside the disk. The ball in (8) need not be contained in the parent for the estimate itself, although its radius is much smaller than the annular thickness below.

## 4. Multiplying costs on disjoint annuli

Fix a center \(x\) with \(S(x)\ge L/20\). At a favorable level with side \(\ell\), \(x\) is at least \(\ell/4\) from the sides of its parent. Consider the hitting times of the centered circles of radii \(\ell/16\) and \(\ell/8\). Starting anywhere on the inner circle, let Brownian motion successively exit balls of radius \(16s=16\ell/M\) centered at its current positions after those exits. For the first \(J=\lfloor M/512\rfloor\) such exits the total possible displacement from the starting point, even during an exit segment, is at most \(16s J\le\ell/32\). Thus the path has not reached the outer circle, and all ball centers lie in the thick parent. Also this initial short path lies inside the unit disk (\(|x|\le 1/2,\ell\le1/M\)). Each ball exit before striking \(H\), conditionally on the previous exits and locations, has probability at most \(1-c_0/\log M\) by (8) and the strong Markov property. The probability to pass from the inner circle to the outer circle alive is therefore at most
\[
 (1-c_0/\log M)^J \le \exp[-c_0 M/(1024\log M)] .
\tag{9}
\]

Annuli from distinct levels are disjoint and radially ordered since \(M>2\). Even the last admissible inner radius is \(M^2\ell_L/16>Mr/16>2r\); the outer circles all lie inside \(\mathbb D\). Thus a continuous path from \(|w-x|=2r\) that reaches the unit circle before \(H\) crosses all favorable annuli in outward order. Apply the strong Markov property at the successive inner and outer hitting times, including the possibility of dying before reaching the next inner circle. Bound (9) is uniform in the inner hitting position, so
\[
 h(w)\le \exp\!\left[-{c_0 ML\over20480\log M}\right]
      \le r^{\,c_0 M/[20480(\log M)^2]} .
\]
The second inequality uses \(L\log M\ge\log(1/r)\). Finally select \(M\) large enough, divisible by four, that \(c_0M/[20480(\log M)^2]\ge K\), then select \(\delta\) as above. As \(r<1\), increasing the decay exponent decreases the survival bound. This proves the required existence conclusion for a packing above the count threshold, uniformly on each stated circle, including points in a hole. The bad-only subpacking argument in §1 then proves (1).

## 5. Exact prior implication and comparison

Lewis–Wu's Theorem 3, pp. 260–261, states that if closed dyadic squares of side \(s\) lie in \([0,1/2]^2\), then for small \(s\) there are at most \(s^{-2+\epsilon_0}\) squares with harmonic measure from infinity greater than \(s^{2+\epsilon_0}\) in the complement of their union. Their parameter \(\epsilon_0>0\) is fixed. Here is why this implies the original radius-\(2r\) circle statement despite the different boundary and pole. 

Greedily retain at least \(N/81\) centers at mutual distance at least \(8r\): any center chosen deletes at most \(81\) original centers at distance \(<8r\) including itself, since their disjoint \(r\)-disks are contained in the concentric disk of radius \(9r\). Apply the similarity \(z\mapsto[z+(1+i)/2]/2\). In the transformed disk at each retained center \(x_i'\), choose a dyadic square of one fixed side \(s\in[r/16,r/8]\) whose closure contains \(x_i'\). The square lies within the transformed disk (its diameter is \(\sqrt2 s<r/2\)) and hence within \([0,1/2]^2\). In original coordinates their union is \(E\subset H\). Let \(G\) be the exterior Green function with logarithmic pole at infinity of \(\mathbb C\setminus E\), continued by zero on \(E\), and let \(\omega\) be its harmonic measure at infinity. We use \(G(z)-\log|z|=O(1)\) and \(\Delta G=2\pi\omega\), the standard Green representation with this normalization. By domain monotonicity, \(G\ge\log2\) on \(|z|=1\) since \(E\subset\overline{B(0,1/2)}\). The maximum principle, first on \(\mathbb D\setminus E\), then monotonicity in the absorbing set, gives \(h_H\le h_E\le G/\log2\) in \(\mathbb D\).

Let \(y_i\) be the original-coordinate center of the chosen square \(E_i\), and \(m_i(\rho)\) the angular mean of \(G\) on the radius-\(\rho\) circle centered there. We have \(G=0\) in \(B(y_i,r/16)\) and \(B(y_i,3r)\) meets no other square by separation and \(|y_i-x_i|\le\sqrt2 r/8\). The circular-mean identity for \(\Delta G=2\pi\omega\) gives
\[
       m_i(3r)
        =\int_{r/16}^{3r}\omega(B(y_i,u))\,\frac{du}{u}
        \le (\log48)\,\omega(E_i).
\]
For every \(|w-x_i|=2r\), the disk \(B(w,r/2)\) lies in \(B(y_i,3r)\). The submean inequality for nonnegative subharmonic \(G\) on the former disk and monotonicity of the radial averages on the latter give \(G(w)\le36m_i(3r)\). Thus there is an absolute constant \(C\) with \(\sup_{|w-x_i|=2r} h_H(w)\le C\,\omega(E_i)\).

The infinity pole and harmonic measure are similarity invariant, so if \(N\ge\lfloor 1/r\rfloor^{2-\delta}\) and \(\delta<\epsilon_0/2\), the retained count exceeds the Lewis–Wu exception count \(s^{-2+\epsilon_0}\) for all sufficiently small \(r\). The good square yields a circle with \(\sup h_H\le C s^{2+\epsilon_0}\); this implies the original integral bound after reducing \(\delta\) further. Accordingly the present note does not claim the first resolution of Problem 7.40.

Lewis–Wu §5 expressly adapts Bourgain's harmonic-measure dimension method. Their Lemma 3 ((5.2)–(5.3)) uses a Frostman measure in a child square to lower-bound local hitting, and their Lemma 4 proof ((5.11)–(5.15)) already multiplies crossing costs across many collars. These are direct antecedents of §§3–4. The new quantitative lever here is counting **along the uniformly sampled center's path**: relative entropy makes every child thick simultaneously along many favorable levels (2)–(5), with a conditional finite-depth Frostman measure (4)–(7). One can therefore spend order \(M/\log M\) attenuation at each of order \(\log(1/r)/\log M\) disjoint scales. The original paper's Theorem 3 and its final count ((5.16)–(5.24)) obtain the fixed small improvement \(2+\epsilon_0\), not arbitrary \(K\). The distinction is in the decay range and the selection mechanism, not the underlying Brownian crossing estimate.

For direct comparison in their infinity-pole orientation, let now \(G_H\) be the exterior Green function for the full disk packing, with harmonic measure \(\omega_H\) at infinity. At \(|z|=1\), \(G_H(z)\le\log(3/(2r))\) by comparison with any one absorbing disk. In the perforated unit disk the maximum principle gives \(G_H(w)\le\log(3/(2r))h_H(w)\). The radial mean of \(G_H\) centered at \(x_i\) starts at zero at radius \(r\), and \(\omega_H(B(x_i,u))\ge\omega_H(D_i)\) for \(r<u<2r\). The same circular-mean identity gives
\[
   (\log2)\,\omega_H(D_i)
       \le \frac1{2\pi}\int_0^{2\pi}G_H(x_i+2r e^{i\theta})\,d\theta
       \le \log\!\frac{3}{2r}\ \sup_{|w-x_i|=2r}h_H(w).
\]
Consequently (1) also bounds the number of disks with \(\omega_H(D_i)>r^K\) by \(\lfloor 1/r\rfloor^{2-\delta}\) for each prescribed \(K\), on applying it with exponent \(K+1\) and reducing \(\delta\). This corollary is stated for the packing of disks, not for arbitrary boundary pieces or poles.
