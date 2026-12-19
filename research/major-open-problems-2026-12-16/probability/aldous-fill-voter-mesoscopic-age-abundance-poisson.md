# Poisson opinion ages and abundances on each mesoscopic scale

This is a local limit companion to [the stationary spatial-torus diversity and functional CLT](aldous-fill-voter-opinion-diversity-functional-central-limit.md). It uses the same rate-one nearest-neighbor tori, fixed \(d\ge2\), \(n=L^d\), mutation rate \(\lambda=\lambda_L\), \(\lambda\tau_L\to\theta\in(0,\infty)\), and \(T=T_L=n/(\log n)^{10}\). Write \(q=n^u\) for any fixed \(0<u<1\), and set
\[
 t_q=\begin{cases}(q/\pi)\log q,&d=2,\\G_d q,&d\ge3,\end{cases}
 \quad
 c_d(u)=\begin{cases}\theta u,&d=2,\\\theta,&d\ge3.\end{cases}
\]
For each present opinion let \(m\) be its size and \(t\) the age of its unique mutation. Then the point process of \((t/t_q,m/q)\) converges vaguely on \((0,\infty)^2\) to a Poisson point process with intensity
\[
 c_d(u)\,s^{-2} e^{-x/s}\,ds\,dx,\qquad(s,x)=(\text{rescaled age},\text{rescaled size}). \tag{1}
\]
The unmarked size projection also converges vaguely on \((0,\infty)\), to intensity \(c_d(u)\,dx/x\). In particular counts in finitely many disjoint fixed-ratio size bands \([a q,b q)\), \(0<a<b<\infty\), are asymptotically independent Poisson of means \(c_d(u)\log(b/a)\). Equivalently, on the logarithmic size scale the rate is constant, and each size \(x\) has an independent mark \(x/s\) of law \(\mathrm{Exp}(1)\). Any finite number of distinct exponents \(u\) give independent such processes, also independent of the limiting ranked \(\mathrm{PD}(\theta)\) and the limiting coarse abundance/age Brownian motion of the companion.

The exact finite-\(\theta\) torus regime is the one considered for macroscopic proportions in [Aldous–Fill §§14.3.4–14.3.6](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch14.S3.html). The directly analogous fixed-ratio bins were studied in [Bramson–Cox–Durrett 1998, Theorem 2](https://sites.math.duke.edu/~rtd/reprints/paper99.pdf#page=6), which gives a first-order deterministic asymptotic in infinite-lattice windows of side \(L\ge\beta\lambda^{-1/2}(\log(1/\lambda))^2\). Their Lemma 2.1 also supplies the underlying Poisson genealogy marking. Here \(\lambda L^2\to0\) instead, the bins have finite stochastic intensities, and we identify the joint Poisson age and size law.

## 1. Single-clone scaling

Write \(M_t^*\) for the size of one unmutated voter clone, from one vertex. Its nonempty probability is \(\rho_L(t)\). For fixed \(s>0\), the companion's density estimates give \(\rho_L(s t_q)\sim 1/(s q)\) in both cases. We use
\[
 \mathcal L\big(\rho_L(t)M_t^*\mid M_t^*>0\big)\Longrightarrow\mathrm{Exp}(1)
 \quad\text{for }t=s t_q. \tag{2}
\]
In \(d=2\), this follows from the original infinite-lattice conditional clone asymptotic quoted in [Bramson–Cox–Durrett (1.11)–(1.12)](https://sites.math.duke.edu/~rtd/reprints/paper99.pdf#page=8) and the companion's super-polynomial coupling error through \(T\). The error is negligible compared with the conditioning probability, asymptotic to \(1/(s q)\).

In \(d\ge3\), let \(N_t^{\rm sb}\) be the size of the clone of a uniformly sampled present site when starting the unmutated voter model with all distinct opinions. The finite size-bias identity is \(\mathbb P(N_t^{\rm sb}=j)=j\,\mathbb P(M_t^*=j)\), \(j\ge1\). [Hermon–Li–Yao–Zhang, Theorem 1.14 in the setting of Theorem 1.11](https://arxiv.org/pdf/2105.11585#page=9) gives \(N_t^{\rm sb}/\mathbb E N_t^{\rm sb}\Rightarrow\mathrm{Gamma}(2,2)\) (shape and rate) for \(1\ll t\ll\tau_L\). Here \(\mathbb E N_t^{\rm sb}\sim 2n t/\tau_L\sim2/\rho_L(t)\), as the following short check shows. The mean is \(\sum_y\mathbb P_{0,y}(M\le t)\), the expected range of the rate-two difference walk through time \(t\). Apply the Poisson formula to jumps of the difference walk. After inserting a terminal jump at age \(v\), the path from its new point back through all earlier positions has the law of a rate-two walk from a uniform neighbor, by reversal of the independent Poisson increments. The new point is outside the earlier range exactly if this reversed walk avoids zero through \(v\). Thus the mean range is \(1+2\int_0^t\alpha_v\,dv\), where \(\alpha_v\) is the escape-through-\(v\) probability in HLYZ Eq. (1.3). The two conclusions of their Theorem 1.11 give \(\alpha_v\sim n/\tau_L\) on any sequence \(v\to\infty,\ v=o(\tau_L)\), hence uniformly on \([\sqrt t,t]\) under the present regime. Now \(W_t=\rho_L(t)N_t^{\rm sb}\Rightarrow\mathrm{Gamma}(2,1)\), and \(\mathbb E[W_t^{-1}]=1\) by exact size bias. Since the limit also has inverse mean 1, the inverses are uniformly integrable along the sequence (truncate at bounded levels in the distributional convergence and use equality of the limiting means). For bounded continuous tests \(g\), the ordinary conditioned clone integral is \(\mathbb E[g(W_t)/W_t]\), whose limit is the exponential integral. This proves (2); no mixed-clone conditional independence is needed.

## 2. Marked Poisson convergence on compact rectangles

Using unmutated backward arrows, for a size interval \(I=[a q,b q)\) let \(V_I(t)\) count its full genealogy lineages at age \(t\) whose number of present descendants is in \(I\). It is the difference of two threshold counts \(V_{\ge a q}(t)-V_{\ge b q}(t)\). The companion's multicolor negative-correlation proof applies to both increasing thresholds, not directly to nonmonotone size intervals. It gives
\[
 \operatorname{Var} V_I(t)\le 4 \mathbb E N_t,\qquad
 \mathbb E V_I(t)=n\,\mathbb P(M_t^*/q\in[a,b)).
 \tag{3}
\]
For a compact age-size rectangle \([s_1,s_2)\times[a,b)\) under the rescaling, marks on these lineages in the corresponding time range have conditional rate \(\lambda V_I(t)\,1_{\{t/t_q\in[s_1,s_2)\}}\). For finitely many disjoint rectangles the corresponding regions of the full genealogy are disjoint, so the marks are conditionally independent Poisson given the complete arrows and mutations older than \(T\). All age windows here eventually lie below \(T\), since \(t_q=o(T)\). As in the companion, thinning and filling each process couples it to an independent deterministic-intensity Poisson process with mismatch probability at most \(2\lambda\int_0^T\sqrt{\mathbb E N_t}\,dt=o(1)\). The \(O((\log n)^{-9})\) bound on the chance of any nested pair of recent marks shows that the original marks are actual distinct present opinions and are correctly size-tagged, with probability tending to one.

By (2), for fixed \(s>0\),
\[
 q\,\mathbb P(M_{s t_q}^*/q\in[a,b))\longrightarrow
 s^{-1}(e^{-a/s}-e^{-b/s}).
\]
On a compact age interval the left side is uniformly bounded by (2.2); also \(\lambda n\, t_q/q\to c_d(u)\). Dominated integration gives the rectangle mean in (1). Disjoint rectangle counts converge to independent Poisson; for finitely many distinct \(u\), the underlying size bands in compact windows are disjoint across the exponents for large \(L\). The usual rectangle-grid approximation of continuous compactly supported tests (first moments on compacts are bounded, and the proposed intensity has no mass at bin boundaries) thus yields joint vague convergence on \((0,\infty)^2\).

## 3. No lost mass in the size projection; independence across scales

We check both age ends when projecting to a fixed compact size band \([a,b]\), since projection is not a proper map on the whole quadrant. For ages \(0\le t<\varepsilon t_q\), the expected count of full-genealogy marks of size at least \(a q\) is at most \(\lambda n\varepsilon t_q/(a q)=O(\varepsilon)\) by the unit mean of the unmutated clone. For actual opinions the same bound follows directly from \(\mathbb E M_t^\lambda\le1\), where \(M_t^\lambda\) is the one-clone process killed at each subsequent mutation (defined below).

For late ages set \(h=A t_q\), with fixed \(A>2b\). Then \(b q\,\rho_L(h)<1/2\) for all large \(L\) by the density estimate at \(A t_q\). For any single marked mutation inserted at age \(t\), its actual current clone is distributed as \(M_t^\lambda\): forward from one individual, follow copying arrows and kill its type at any later mutation on a site currently carrying it. All other types are irrelevant, and a mutation can never recreate the original label. After the inserted mark, the rest of the mutation process still has its ordinary law by the Poisson insertion formula. Write \(v(t)=\mathbb P(M_t^\lambda>0)\), which is at most \(\rho_L(t)\) by domination, with zero absorbing. A configuration of at most \(b q\) individuals at time \(t\) survives duration \(h\) with probability at most \(b q\,\rho_L(h)\), by the common-arrow union bound and ignoring subsequent killing. Consequently
\[
 \mathbb P(0<M_t^\lambda\le b q)\le2[v(t)-v(t+h)].
\]
Integrating from \(R t_q\) to infinity bounds this tail integral by \(2h\,v(R t_q)\le2h\,\rho_L(R t_q)\). By Campbell's formula the limsup of the expected number of actual opinions of age \(>R t_q\) and size \(\le b q\) is at most \(2A c_d(u)/R\). This handles even ages beyond the full genealogy's coalescence time. The two age ends therefore have arbitrarily small probability after sending \(\varepsilon\downarrow0\), \(R\uparrow\infty\), proving projected convergence. Integrating \(s^{-2}e^{-x/s}\,ds\) gives \(1/x\). More precisely the change \(v=x/s\) sends (1) to \(c_d(u)(dx/x)e^{-v}dv\), proving the independent exponential mark formulation.

Finally for any finite disjoint collection of selected rectangles, include their complement among the recent genealogy marks. The complement count at every age is the total minus the selected interval counts at that age. By (3) and the triangle inequality for centered \(L^2\), it too has an \(o(1)\)-probability deterministic Poisson coupling after integration through \(T\). Conditional on the arrows and old mutations, all these coupled processes have mutually independent deterministic Poisson laws. Their sum recovers a deterministic Poisson clock with precisely the intensity used for the coarse functional CLT. The sum of the finitely many selected processes has \(O(1)\) expected count, so deleting them and their deterministic means changes the normalized coarse profiles by \(o_{\mathbb P}(1)\). The complement Poisson process is independent of every selected rectangle process, and all are independent of the ranked masses with recent mutations suppressed. Use the companion's errors (3.3) and negligible mass changes upon suppression, then rectangle approximation and the age-end control just proved. This gives the asserted independence jointly with the full coarse profiles and macroscopic masses.
