# Independent lattice noise preserves infinitely many tandem stability teeth

In the Baccelli–Bonald window-one tandem, all three service times can have fixed mutually independent, nondegenerate **mean-one** laws, and the cross gaps a fixed independent nondegenerate jitter, while the actual stability boundary still has infinitely many oscillations at zero cross intensity. We give its leading periodic deficit, including the exact jump sizes of that limiting profile. This is a companion to the bounded-noise locking and fixed smooth-noise smoothing theorems. In particular the sparse result for a smooth cycle density cannot be replaced by just nondegeneracy and independence of the two controlled services.

Source: [Bramson, *Stability of Queueing Networks* (2008), §3.3 p. 242](https://emis.de/ft/46839#page=74) asks what remains of the nonmonotonicity and self-similarity of [Baccelli–Bonald's deterministic example, §5.1](https://citeseerx.ist.psu.edu/document?doi=bfb5b2ffeea891e406e67b68b6e50e9782b68696&repid=rep1&type=pdf#page=32) when the interarrival and service times are randomized. Their §6, Figure 10, also simulates smoothing under uniform cross-gap jitter with deterministic services. Neither earlier example is the fully independent lattice randomization below. We show infinitely many reversals and a periodic first-order coefficient, not exact self-similarity of the finite-parameter stability curve.

## 1. Model and an arithmetic renewal law

Use the same model as in the smooth-noise companion: two FIFO stations, one controlled job allowed inside at a time, each such job visits both stations, and every cross job visits the first only. Outside controlled arrivals are independent Poisson of rate \(\lambda\). Fix \(h=1/M<1/20\) for an integer \(M\). Let the controlled service times \(U,V\) and the cross service \(H\) be mutually independent, uniform on \(\{1-h,1,1+h\}\), with fresh independent draws for every customer. Use independent cross gaps \(\tau+Z\), with \(Z\) equally likely to be \(-h\) or \(h\), and consider sufficiently large \(\tau\). The controlled cycle duration \(C=U+V\) has mean \(m=2\); the support of \(C/h\) consists of the five consecutive integers \(2M-2,\ldots,2M+2\). In particular its renewal span is exactly \(h\). If a new controlled first service and a cross arrival coincide, give the started controlled service priority. Simultaneous end of a cross service and the controlled second service is counted as a reset when the next first start is at that common time.

Write \(u_j\) for the free renewal mass at \(jh\), including the initial renewal \(u_0=1\). The finite-support integer probability generating polynomial \(P(z)=\mathbb E z^{C/h}\) gives
\[
  \sum_{j\ge0}u_j z^j=\frac{1}{1-P(z)},\qquad
  u_j=h/m+O(e^{-c_0j}).                                               \tag{1}
\]
For \(|z|<1\) there are no zeros of the denominator. On \(|z|=1\), equality in the triangle inequality and \(P(z)=1\) force all support powers of \(z\) to be 1, hence \(z=1\). The pole there is simple with coefficient \(1/P'(1)=h/m\) in front of \(1/(1-z)\). Subtract it and use Cauchy estimates on a slightly larger circle avoiding the remaining finitely many roots. This proves (1).

For an isolated cross at age \(r\) of a saturated controlled job with marks \(U,V\), its delay \(d\) of the next first start is
\[
 d=(H-V)_+\quad(r<U),\qquad d=(H-(C-r))_+\quad(U\le r<C).
\]
The next lag is \(C-r+d\). This is the FIFO computation of the smooth companion; all cross gaps here exceed the maximum controlled-cycle-with-delay length, so earlier cross jobs are gone and at most one cross delays each cycle. Write \(l\) for the lag from a cross to the next (strictly later) controlled first start. At that start the next independent service pair is drawn. The next cross then sees the free renewal process at \(t=\tau+Z-l\); the lag is bounded independently of \(\tau\), so \(t\) is large. Set \(x=t\bmod h=(\tau-l)\bmod h\in[0,h)\). Conditional on the next gap and the initial lag, the age/mark law assigns mass \(u_{(t-r)/h}\mathcal L(U,V)\) at each \(r=x+jh\) with \(0\le r<C\). This sums over the possible nonnegative integer renewal times of the current cycle's start, whose fresh mark is independent of that start time. Formula (1) replaces each mass by \((h/m)\mathcal L(U,V)\) with a uniform exponentially small error in \(\tau\), including exact phase \(x=0\), where a simultaneous new first start is assigned age zero. Only boundedly many ages are used at each fixed \(h\); \(H\) is then independent.

## 2. Lag residues and the exact limiting waveform

Put \(R=\min(H,V)\). For each triple of marks a reset means a second-service age \(r\ge C-R\); then the next first start is at \(T+H\), including the zero-delay equality when it occurs. There are exactly \(R/h\) such age points for every phase \(x\): \(r=C-R+jh+x\), \(0\le j<R/h\). There are similarly exactly \(U/h\) first-service points. Thus under the limiting mass \(h/m\) the reset probability and mean delay are
\[
 p=\frac{\mathbb E R}{m}\in(0,1),\qquad d_0+p x,\qquad
 d_0=\frac{1}{m}\mathbb E\left[U(H-V)_++R(H-R)+\frac{R(R-h)}2\right].     \tag{2}
\]
For the second formula sum the reset delays \(H-R+jh+x\); non-reset second-service delays are zero. In a first-service non-reset the delay is a lattice multiple, and all \(C\) are lattice multiples. Consequently on the lag circle \([0,h)\) the transition is a reset to zero with probability \(p\), and otherwise translation by \(-u\), where \(u=\tau\bmod h\). This limiting transition is uniform over the full initial lag to within \(O(e^{-c\tau})\) in total variation by (1).

The full actual lag chain is uniformly Doeblin: the age interval \([1.3,1.6]\) lies strictly in second service with residual less than \(H\) for every allowed mark, contains uniformly many lattice ages in every phase (at least \(\lfloor0.3/h\rfloor\)), and has observation probability uniformly bounded below by (1). This certificate does not read the new \(H\), and the new lag on it is exactly \(H\). Let \(\pi_\tau\) denote the stationary lag law. The projection of \(\pi_\tau\) modulo \(h\) is \(O(e^{-c\tau})\) in total variation from the unique stationary law of the limiting residue chain: stationarity and the uniform kernel error make it approximately invariant, and the limiting kernel contracts discrepancies by \(1-p\). The limiting stationary residue has the law of \((-Ju)\bmod h\), where \(\mathbb P(J=j)=p(1-p)^j\), \(j\ge0\). Since the next age phase is \(x=(u-l)\bmod h\), equations (1)–(2) give the stationary actual mean delay
\[
 d_\tau=D(u)+O(e^{-c\tau}),\qquad
 D(u)=d_0+p^2\sum_{j\ge1}(1-p)^{j-1}\bigl((ju)\bmod h\bigr).           \tag{3}
\]
The error is uniform in \(u\in[0,h)\), with no uniformity in the fixed span \(h\) asserted.

The series converges uniformly. At an irrational \(u/h\) each summand is continuous, so \(D\) is continuous. At a rational residue \(u/h=A/B\) in lowest terms the summands with index divisible by \(B\) jump down from \(h\) to zero (in the cyclic sense at \(u=0\)); all other summands are continuous there. The exact downward jump of the profile is
\[
 D(u^-)-D(u)=\frac{h p^2(1-p)^{B-1}}{1-(1-p)^B}.                      \tag{4}
\]
In particular \(D(h/2)-D(0)=hp/[2(2-p)]>0\), also obtained by summing the odd terms in (3).

## 3. From the saturated rate to the actual queue

The sparse smooth-noise companion's stability argument uses only the bounded-cycle accounting, a uniform lag reset certificate without reading the new \(H\), and uniform Doeblin convergence, not the existence of a density. All three were verified above in the arithmetic setting. For clarity, here are the corresponding implications. Under saturation, time through \(n\) cross gaps is the sum of unperturbed controlled cycle durations of the counted first starts plus cross delays, up to a bounded endpoint error. First starts are predictable before drawing their own service pair; their count through \(n\) gaps is deterministically \(O(n)\) for each fixed \(\tau\). The iid service law and the Doeblin ergodic theorem (or the bounded Poisson corrector for the lag chain plus bounded martingale differences) give expected first-start count \((\tau-d_\tau)n/m+O(1)\) uniformly in the initial phase, and almost-sure convergence to \((\tau-d_\tau)/m\) after division by \(n\). First starts and completions differ by at most one.

At a sufficiently high outside backlog, any prescribed fixed number of subsequent gaps is saturated. Thus below \((\tau-d_\tau)/(m\tau)\) a long enough fixed-step cross-epoch skeleton has strictly negative drift outside a bounded population set. A no-arrival finite clearing event has uniform positive probability on that set, yielding finite mean return to the empty pre-cross state. Above it, the saturated net arrival-minus-start walk has positive limiting rate, hence from a lag regeneration cut its running infimum is finite almost surely. A fixed-size Poisson burst followed by a certified lag reset gives high backlog and a fresh saturated path. The event of a bounded downward excursion has uniform positive probability and guarantees saturation forever by the within-gap count bound, hence divergence almost surely by the conditional-probability martingale limit.

At equality the first-start rewards between certificate cuts are iid from a cut before the new \(H\) is read: after the cut the next controlled start is at \(T+H\) independently of the old residual, and the counts up to the cut do not read its \(H\). The cuts have a geometric gap count bound, and the Poisson arrivals are independent of this saturated skeleton, so the net block increments have finite positive variance and zero mean (from the saturated rate). Their oscillation forces emptiness on the actual path; combining repeated empty times with the no-arrival event until the next cross gives recurrence of the empty atom. To check infinite mean return, let \(S_n\) be the saturated net count through \(n\) gaps and \(b(l)\) its conditional one-step mean at lag \(l\). At criticality \(\pi_\tau b=0\), and the bounded sum \(f=\sum_{j\ge0}P_\tau^j b\) makes \(S_n+f(L_n)-f(L_0)\) a martingale. Its first \(S_n<-A\) time, \(A>2\|f\|_\infty\), has infinite mean by optional stopping under the contrary finite-mean hypothesis (one-step conditional absolute moments are uniformly bounded). A burst preceding this excursion ensures the actual queue cannot empty until that time, using the bounded possible completions within a gap. Therefore the atom has infinite mean return. These are the same exact stable, critical and unstable classifications as in the sparse smooth case.

Consequently the actual threshold is
\[
 \lambda_c(\tau)=\frac1m-\frac{D(\tau\bmod h)}{m\tau}
                      +O(\tau^{-1}e^{-c\tau}).                        \tag{5}
\]
Comparing \(Nh,Nh+h/2,(N+1)h\) for large \(N\) gives a strict decrease and then a strict increase in capacity as the mean gap increases, by the positive profile gap at \(h/2\) (the change of denominator contributes only \(O(\tau^{-2})\)). Equivalently there are infinitely many reversals at cross intensity \(1/\tau\downarrow0\). The limiting jumps also imply actual discontinuity at each *fixed* rational residue in all sufficiently late cells: along approach from the left the profile differs from its value by the strictly positive (4), overwhelming the uniform exponential error in (5). This does not assert the exact finite-\(\tau\) jump size, a one-sided limit of the actual curve, or a uniform-in-denominator statement.
