# Lee's sharp degree-integral recurrence criterion with only a first moment

Research draft, 19 December 2026. A moment-hypothesis and heat-kernel refinement of [James R. Lee, *Conformal growth rates and spectral geometry on distributional limits of graphs*, Ann. Probab. 49 (2021), 2671–2731](https://arxiv.org/abs/1701.01598), not a new bounded-degree or exponential-tail recurrence theorem.

Let \((G,o)\) be a connected infinite unimodular random locally finite simple graph, with mean root degree \(\mathbb E D<\infty\), \(D=\deg_G(o)\). Assume Lee's other two hypotheses from [Assumption 1.5, Theorem 1.6](https://homes.cs.washington.edu/~jrl/papers/pdf/conformal-growth-rates.pdf#page=7): gauged quadratic conformal growth and uniform decomposability. The first means that for every \(R>1\) there is a unimodular vertex weight with mean square one whose radius-\(R\) conformal balls have at most \(\kappa R^2\) vertices almost surely, for one \(\kappa\); the weight can vary with \(R\). Edge lengths in the conformal metric are the mean of the endpoint weights. The second means that every conformal metric admits padded partitions with a uniform padding constant at every scale, in Lee's §1.6.2 convention. In particular these geometric hypotheses hold for a Benjamini–Schramm limit of finite graphs excluding a fixed minor, by Lee §2.3 and §1.6.2.

For \(0<s\le1\) set
\[
 V(s)=\sup\{\mathbb E(Dz):0\le z\le1,\ \mathbb E z=s\},\qquad
 b(m)=mV(1/m)\quad(m\ge1).
\]
Thus \(b(m)\) is the mean degree in the top \(1/m\) mass fraction, allowing ties to be split. This is the upper-tail mean in Lee's criterion with randomized boundary atoms made explicit. Put \(u(m)=m/b(m)=1/V(1/m)\) and let \(m(v)\) denote its inverse on its unbounded range.

**Theorem.** For every \(\epsilon>0\), there are constants \(c_\epsilon,A_\epsilon>0\) such that at every sufficiently large integer \(T\),
\[
 \Pr\bigl(p^G_{2T}(o,o)<c_\epsilon/m(A_\epsilon T)\bigr)\le\epsilon.            \tag{1}
\]
In particular, if
\[
                             \sum_{j=2}^{\infty}\frac1{j b(j)}=\infty,        \tag{2}
\]
simple random walk on \(G\) is recurrent almost surely. No root-degree second moment is required.

Lee proves (2) under an additional second-moment hypothesis and gives matching transient envelopes when the series converges (§4.3.1), so no improved series threshold under the old moments is claimed. [Benjamini's alternative cutoffs, arXiv:2612.18293, §3](https://arxiv.org/pdf/2612.18293#page=4) recover the exponential-tail planar theorem and do not state (1)–(2) at finite mean. The two changes here are an aggregated fractional degree estimate for the actual finite approximants, and a scale chosen by inversion of tail mass rather than by a moment power bound.

## 1. Finite approximants and aggregate degree bounds

First, the argument of Lee's Lemma 4.3 needs only finite mean; this is important since it is used before applying any finite-graph return estimate. Gauged quadratic growth implies finite conformal growth exponent by Lee's Remark 2.3. In the proof of Lemma 4.3 one takes a single normalized conformal weight \(\omega\) of finite growth exponent, floored at a positive constant without affecting that exponent, and marks \(\xi(x)=\mathbf1_{\{\omega(x)\le L\}}\). Let \(\deg_\xi(o)\) count its retained neighbors. Mass transport is exactly
\[
 \mathbb E[D-\deg_\xi(o)]=\mathbb E[D(1-\xi(o))]=o(1)
\]
as \(L\to\infty\), by finite mean and dominated convergence (equivalently, by uniform integrability at this vanishing-probability event). Also
\(\mathbb E[\deg_\xi(o)\xi(o)]\ge\mathbb E D-2\mathbb E[D(1-\xi(o))]\).
This replaces equation (4.3) in Lee's argument and gives his (4.1): if the original invariant Cheeger constant were positive, the retained subgraph would have a nonamenable component with positive probability by the Aldous–Lyons theorem used there. All its weights are bounded above, contradicting finite growth exponent. Hence \(G\) is invariantly amenable, and it is hyperfinite by [Lee, Theorem 4.1](https://homes.cs.washington.edu/~jrl/papers/pdf/conformal-growth-rates.pdf#page=36), which uses finite mean. These uses of Lee do not require any additional hypothesis after the displayed replacement.

Use the induced graphs \(H=G[K_i(o)]\) of the finite components of the invariant increasing exhaustion. They tend locally to \(G\), the conditional root within an unrooted component with its marks is uniform, and \(D_H(o)\le D_G(o)\) in this coupling. For each fixed \(R\) use the conformal metrics on these graphs supplied by Corollary 4.2(1)–(2) at radius \(\sqrt2 R\). In detail its normalized metric restriction can be taken from \(\sqrt{(1+\omega^2)/2}\) on \(G\): it is at least \(1/\sqrt2\), and distances within an induced component cannot decrease compared to \(G\). Thus the finite metric has \(\max_x|B_{\omega_H}(x,R)|\le K=\kappa_0 R^2\) with an absolute scale-independent \(\kappa_0\ge1\) for the given law and padding constant \(\alpha\). The ball bound, stated for the unimodular root, holds everywhere in each finite component because the root is uniform. All graphs and conformal metrics here can be sampled using the coupling in Corollary 4.2; in particular this is a finite approximation of the *given* law, not an arbitrary sequence with uncontrolled degree moments. If \(N_H=|H|^{-1}\sum_{x\in H}\omega_H(x)^2\) and \(d_H=|H|^{-1}\sum_{x\in H}D_H(x)\), then
\[
             N_H\ge1/2,\qquad \mathbb E N_H=1,\qquad \mathbb E d_H\le\mathbb E D.
\]
We do **not** assert that the conditional component averages are themselves uniformly bounded, or that every individual component has the limiting degree envelope.

For a finite \(H\), define \(V_H(s)\), \(b_H^*(s)=V_H(s)/s\) using only its uniform vertex law and its degrees. On each component choose an optimizing fractional top-\(s\) selection \(z_H(x)\); one can give all tied vertices at the threshold the same fraction. This rule is measurable and does not use a distinguished root. Because the conditional mean of \(z_H(o)\) given the component is \(s\), the unconditional choice is an admissible fractional selection on the coupled space, and \(D_H(o)\le D\). Conditioning the selection on \(D\) if necessary gives
\[
              \mathbb E V_H(s)\le V(s),\qquad
              \mathbb E b_H^*(s)\le V(s)/s.                                 \tag{3}
\]
The bound holds for every \(i\) in the approximation, without taking subsequences for degree tails. For a nontrivial connected component \(d_H\ge1\), hence its stationary measure \(\pi_H(x)=D_H(x)/(|H|d_H)\) satisfies
\[
 \pi_H^*(s):=\max_{|S|\le s|H|}\pi_H(S)\le V_H(s),\qquad
 \Pr(o\in E\mid H,\omega_H)\le d_H\,\pi_H(E).                                  \tag{4}
\]
Fractional top means are upper bounds for the degree envelopes in the finite cutoff estimate, since every selected set of at most the prescribed mass has total degree at most its fractional top-mass value. Isolated finite components need no estimates: their return probability is one.

## 2. Apply the finite return inequality at an inverse-tail scale

For clarity, the input from [Lee's Corollary 3.15, PDF p. 35](https://homes.cs.washington.edu/~jrl/papers/pdf/conformal-growth-rates.pdf#page=35), its simplified line using \(N_H\ge1/2\), is
\[
 \pi_H\!\left(p^H_{2T}(x,x)<\frac{\delta^2}{4K}\right)
 \le 2\delta+3\pi_H^*(\delta)
     +\frac{C_\alpha T}{\delta^2 R^2}\,N_H\,
               b_H^*\!\left(\frac{\delta}{K+R^2}\right).                     \tag{5}
\]
Here its parameter \(\beta\) is set equal to \(\delta\), and its finite degree bound can be replaced by the fractional upper bound just described. This is a deterministic statement for each component. The partition and ball conditions (B1)–(B2) are provided by §1.

Fix \(0<\epsilon<1\). Choose \(M,J\) so large that \(\Pr(d_H>M \text{ or } N_H>J)<\epsilon/4\) by the displayed first-moment bounds, uniformly in the approximation and scale. On the other components convert (5) to uniform-root probability using (4), then average using (3). Since \(D\) is integrable, \(V(\delta)\downarrow0\) as \(\delta\downarrow0\), so fix \(\delta>0\) so small that \(M(2\delta+3V(\delta))<\epsilon/4\). Choose a large constant \(\Gamma\) so \(MC_\alpha J/(\delta^2\Gamma)<\epsilon/4\), and fix \(A_\epsilon\ge(\kappa_0+1)\Gamma/\delta\).

For each large \(T\) put \(m=m(A_\epsilon T)\) and choose \(R^2=\Gamma T b(m)\). This exactly equals \(\Gamma m/A_\epsilon\) and tends to infinity. Therefore \(K=\kappa_0 R^2\) satisfies \(\delta/(K+R^2)\ge1/m\). The top mean is nonincreasing in its fractional parameter \(s\); its expectation at \(s=1/m\) is at most \(b(m)\) by (3). The last term of (5), multiplied by \(d_H\) and averaged on \(d_H\le M, N_H\le J\), is therefore at most \(MC_\alpha J/(\delta^2\Gamma)\). Summing the three bounds proves (1) for the finite approximants, with \(c_\epsilon=\delta^2 A_\epsilon/(4\kappa_0\Gamma)\). For each fixed \(T\) the return probability is determined by a finite rooted graph neighborhood, so the estimate passes to \(G\) by local convergence (or directly by convergence of the increasing exhaustions on each bounded ball). The metric/scale choice is allowed to vary with \(T\). The constants are independent of \(T\) and the component index.

## 3. The inverse-tail scale retains exactly the divergent series

The tail-integral representation is \(V(s)=\int_0^s Q(v)\,dv\), where \(Q\) is the descending degree quantile. Since \(D\ge1\), \(V\) is continuous and strictly increasing, tending to zero at zero by finite mean. Thus \(u(m)=1/V(1/m)\) is locally absolutely continuous and strictly increases to infinity. Also \(b\) is nondecreasing and locally absolutely continuous. Substitution \(A_\epsilon T=u(m)\) gives on every finite interval with corresponding endpoints
\[
 \int \frac{dT}{m(A_\epsilon T)}
   =\frac1{A_\epsilon}\int \frac{u'(m)}m\,dm
   =\frac1{A_\epsilon}\int\left(\frac1{m b(m)}-\frac{b'(m)}{b(m)^2}\right)\,dm.
\]
The second integral over \([m_0,\infty)\) is bounded by \(1/b(m_0)\), while the first diverges exactly under (2) by monotone integral comparison. Thus \(\sum_T m(A_\epsilon T)^{-1}=\infty\) whenever (2) holds.

To deduce almost-sure and not just annealed recurrence, take \(a_T=c_\epsilon/m(A_\epsilon T)\) and sum over sufficiently large \(T\le N\). By (1) the expected total weight of the failing indices is at most \(\epsilon\sum a_T\). Markov's inequality gives probability at least \(1-2\epsilon\) that the total weight of successful indices is at least \(\tfrac12\sum a_T\). On that event \(\sum_{T\le N}p_{2T}^G(o,o)\) is at least the same diverging deterministic half-sum. Thus the probability that the full sum is infinite is at least \(1-2\epsilon\). Let \(\epsilon\downarrow0\). The ordinary diagonal Green recurrence criterion now proves the theorem.

## 4. A genuinely new range of the moment hypothesis

Even among planar limits, the hypothesis (2) does not imply a second moment. Give each vertex of a nearest-neighbor line an independent number \(M\) of pendant leaves. For \(a_1\ge4\), take \(a_{j+1}=\lceil \exp(a_j^2)\rceil\), \(\Pr(M=a_j)=a_j^{-3/2}\), and put the remaining mass at zero. Then \(\mathbb E M<\infty\), \(\mathbb E M^2=\infty\); finite decorated intervals rooted uniformly converge to the usual size-biased-block unimodular law (by the ergodic theorem with integrable block sizes). In that law, a center with \(M=a_j\) has root probability \(a_j^{-3/2}/(1+\mathbb E M)\), and a leaf has degree one. The root second degree moment is infinite. On \(m\in[a_j^2,a_{j+1}^{1/4}]\), split the top selection at degree \(a_j+2\) to obtain
\[
 b(m)\le a_j+2 + m\,\mathbb E[D;\,D>a_j+2]\le a_j+3
\]
for large \(j\), since the degree tail mean is \(O(a_{j+1}^{-1/2})\). These disjoint logarithmic intervals make \(\int dm/[m b(m)]\) diverge. The example illustrates strict scope of the moment change; it is not offered as a new proof of recurrence for a decorated line. The conformal and uniform decomposition assumptions on the general theorem have not been removed.
