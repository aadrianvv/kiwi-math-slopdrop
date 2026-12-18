# Uniform tails and moments for the first large density fluctuation

December 18, 2026. This companion settles [Asselah–Dai Pra 2000, §8 questions (2) and (3), p. 390](https://www.numdam.org/item/AIHPB_2000__36_3_367_0.pdf#page=25). It uses their original model, exponential approximation and constant-factor time scale, and gives a separate input-free tail mechanism except for their Proposition 3 in a moderate one-dimensional range. See also [the exact time-scale calculation](asselah-dai-pra-exact-density-hit-scale.md) for §8(1). No sharper uniform one-dimensional exponent is claimed.

As in the exact-time-scale note, the initial independent rate-one simple random walks on \(\mathbb Z^d\) have product Poisson density \(\rho\). Put \(\Lambda_n=\{1,\dots,n\}^d\), \(m=n^d\), \(K_t=\eta_t(\Lambda_n)\), \(\ell=\lfloor\rho' m\rfloor+1\) with \(\rho'>\rho\), and \(T_n=\inf\{t>0:K_t\ge\ell\}\). Let \(\beta_n\) be the original Theorem 1 normalization, under which \(T_n/\beta_n\) tends in law to the unit exponential.

**Theorem.** Uniformly in \(n\) and \(t\ge1\),
\[
 P(T_n\ge \beta_n t)\le
 \begin{cases}
 C e^{-c t^{1/4}},& d=1,\\
 C e^{-c\, t/\log(e+t)},&d=2,\\
 e^{-ct},&d\ge3.
 \end{cases}\tag{1}
\]
For \(d\ge3\) the same bound without a prefactor holds for all \(t\ge0\), as in the exact question. In every dimension and for every real \(s>0\), the moments of order \(s\) of \(T_n/\beta_n\) converge to \(\Gamma(1+s)\). For each **fixed \(n\)**, the order of \(-\log P(T_n\ge\beta_n t)\) at large \(t\) is \(\sqrt t\) for \(d=1\) and \(t/\log t\) for \(d=2\), with constants allowed to depend on \(n\). This fixed-\(n\) statement does not upgrade the dimension-one uniform exponent in (1).

## 1. Independent exclusive-visitor windows

View the stationary system as a Poisson point process of trajectories on two-sided time. Its intensity is \(\rho\) times the measure obtained by summing over the position at time zero, with independent rate-one walks forward and backward from that position. Translation invariance and reversibility show that the same disintegration holds at every anchor time. A finite space-time window attracts a finite-intensity set of paths, as also follows from the bounds below.

Write \(b=\beta_n\) and choose \(k\) windows of length \(b\) in \([0,tb]\), with gap \(g=tb/(2k)\) between successive windows, where \(1\le k\le t/2\) (so they fit). For each window retain only the paths that visit \(\Lambda_n\) at any time in that closed window (including at its start) and in no other selected window. These are disjoint deterministic subsets of trajectory space, so the \(k\) retained Poisson processes are independent. A hit using only retained trajectories implies a hit by the full population in that window.

Define the hitting mass of a single walk over length \(b\) as
\[
 H_b=\sum_{z\in\mathbb Z^d}P_z(\tau_{\Lambda_n}\le b).
\]
Given a particle at a specified space-time point of a window, the conditional probability it visits the box in another window \(j\) slots away is at most \(C_d H_b (j g)^{-d/2}\), provided \(g\ge1\). For the later window this follows by applying the free heat kernel bound after the time gap, then summing over the walk's position at its start. The earlier window uses the reversed walk. The bound is uniform in the specified position and in the point of the window. It therefore also applies to the entrant in a Palm jump: its past starts at the departure site and its future at the arrival site, which may differ by one step. The relevant union bound on removal from a window is
\[
 \delta\le C H_b g^{-d/2}\sum_{j=1}^k j^{-d/2}
 \tag{2}
\]
(the constant absorbs the two directions).

Here is the comparison making (2) useful despite the rare hit. The stationary raw upcrossing intensity is \(\gamma_n=(\ell/m)n^{d-1}\nu_\rho(K=\ell)\), and \(b\gamma_n\) is bounded above by a constant independent of \(n\). At an upcrossing, immediately after the jump, there are exactly \(\ell\) particles in the box, including the new entrant. Under the upcrossing Palm law the trajectories of the others, conditional on their current positions, have the ordinary forward and reversed walk laws; the selected entrant is treated as above. The count conditioning involves only the positions at that time and does not condition the other trajectories. Thus the conditional chance that at least one relevant path is removed is at most \(\ell\delta\). If none is removed, the retained population already exceeds the threshold at that time. By the Palm formula, the expected number of spoiled full upcrossings in a window is at most \(b\gamma_n\ell\delta\le C m\delta\).

For all large \(n\), the chance of a full upcrossing in any length-\(b\) window is at least a fixed \(c_0>0\), by the original exponential approximation and the exponentially small probability of starting in the target. When \(m\delta\) is below a fixed small constant, the retained population thus has a hit chance at least \(c_0/2\) in each window: in the event of a full upcrossing with no retained hit, at least one full upcrossing was spoiled. Independence gives
\[
 P(T_n\ge tb)\le(1-c_0/2)^k \le e^{-c k}.
 \tag{3}
\]
Fixed deterministic window endpoints have zero probability of being jump times, so strict versus weak inequalities there do not matter.

## 2. Hitting mass estimates and the dimension choices

The Poisson mass formula and the constant-factor scale bound give \(\log b\sim I m\), where \(I=\rho'\log(\rho'/\rho)-\rho'+\rho>0\). In \(d=1\),
\[
 H_b\le n+2 E\sup_{s\le b}|S_s^{(1)}| \le n+C\sqrt b\le C\sqrt b
\]
for large \(n\): by translation invariance sum the hitting probabilities by taking the cardinality of the union of the sets \(\Lambda_n-S_s\), and then use Doob's \(L^2\) maximal inequality for the walk. In \(d\ge3\) the crude bound \(H_b\le m(1+b)\) suffices: count the initial sites in the box and all jumps into it by time \(b\), and sum expectations over uniform counting intensity.

For \(d=2\), put \(V_b(z)=E_z\int_0^b{\bf1}_{\Lambda_n}(S_s)\,ds\). For \(s\ge C n^2\), the continuous-time lattice local central limit theorem bounds \(p_s(z,w)\) below by \(c/s\) uniformly in \(z,w\in\Lambda_n\); the scaled coordinate differences remain in a fixed compact interval. Hence \(\inf_{z\in\Lambda_n}V_b(z)\ge c m\log(b/(C n^2))\), for \(b\) sufficiently large. The strong Markov property at the first visit by time \(b\) gives
\[
 H_b \inf_{z\in\Lambda_n}V_b(z)\le
 \sum_x E_x\int_0^{2b}{\bf1}_{\Lambda_n}(S_s)\,ds=2bm.
\]
Thus \(H_b\le C b/m\) for the chosen \(b=\beta_n\). These same inequalities will later apply with \(b\) replaced by a large variable duration and \(n\) held fixed.

Apply (2)–(3) as follows, for large enough \(t\) and \(n\).
* In \(d\ge3\) take \(k=\lfloor t/4\rfloor\). Then \(g\asymp b\), the sum in (2) is bounded, and \(m\delta\le C m^2 b^{1-d/2}=o(1)\). This gives the exponential tail.
* In \(d=2\) take \(k=\lfloor a\,t/\log(e+t)\rfloor\) with a fixed small \(a>0\). Then \(m\delta\le C(k/t)\log(e k)\le Ca\). This gives the stated \(t/\log(e+t)\) bound.
* In \(d=1\), when \(t\ge n^4\), take \(k=\lfloor a\sqrt t/n\rfloor\). Then \(m\delta\le C n k/\sqrt t\le Ca\), since the sum in (2) is \(O(\sqrt k)\). In this range \(k\ge c_a t^{1/4}\) for large \(n\). In particular the stronger \(e^{-c\sqrt t/n}\) bound holds in this large-\(t\) range.

For each of the finitely many smaller \(n\) the same argument works with constants depending on \(n\), and those constants can then be made uniform over that finite set. In fact the unthinned chance of an upcrossing in a fixed positive-length window is strictly positive (\(E N(0,b)=b\gamma_n>0\)). Its spoiled fraction is made sufficiently small by increasing the gap through the constant in the choice of \(k\); in \(d\ge3\) this means a sufficiently small positive constant times \(t\), and in \(d=2,1\) a sufficiently small constant times \(t/\log(e+t)\) and \(\sqrt t\), respectively. Wherever this bound or the large-\(t\) choices leave \(t\) in a bounded interval, [the original Proposition 2, p. 372](https://www.numdam.org/item/AIHPB_2000__36_3_367_0.pdf#page=7) gives \(P(T_n<\Gamma_n u)\ge u/(B u+D)\), where \(\Gamma_n=[2d n^{d-1}\nu_\rho(K=\ell)]^{-1}\) and \(B,D>0\) are constants. Since \(\beta_n/\Gamma_n\) is bounded above and below, on bounded \(t\)-intervals this gives \(P(T_n\ge tb)\le1-c t\le e^{-ct}\) with an interval-dependent constant. In particular in \(d\ge3\) we get exactly the all-\(t\) exponential inequality without a prefactor.

## 3. The one-dimensional moderate range and moments

For the remaining range \(1\le t\le n^4\) in \(d=1\), use [Asselah–Dai Pra Proposition 3, p. 376](https://www.numdam.org/item/AIHPB_2000__36_3_367_0.pdf#page=11). In its notation \(\Gamma_n\) above is their \(\gamma_n\), not our upcrossing intensity. The proposition says that for sufficiently small fixed \(\alpha>0\), if \(s>e^{\alpha n^d}/\Gamma_n\), the difference between the survival at \(\Gamma_n(u+s)\) and the product of survivals at \(\Gamma_n u,\Gamma_n s\), uniformly over \(u>0\), is bounded by \((1+s)C e^{-c n^d}\). Take \(s=\beta_n/\Gamma_n\), bounded above and below; the condition holds for large \(n\) by the positive exponential rate of \(\beta_n\). With \(G_n(t)=P(T_n\ge t\beta_n)\), we get
\[
 G_n(t+1)\le G_n(t)G_n(1)+C e^{-c n}.
\]
Here \(G_n(1)\le q<1\) for large \(n\) by the original limit theorem. Iteration and monotonicity give \(G_n(t)\le q^{\lfloor t\rfloor}+C' e^{-c n}\) (use \(G_n(0)=1\) or start with the known \(G_n(1)\)). On \(1\le t\le n^4\), \(t^{1/4}\le n\), so this is \(O(e^{-c' t^{1/4}})\), completing (1).

The three uniform upper tails are integrable against \(t^{s-1}\) for every finite \(s>0\). The original distributional limit and the tail integral identity with dominated convergence prove convergence of all normalized moments.

Finally if \(n\) is held fixed, the probability that no trajectory ever visits \(\Lambda_n\) by time \(L\) is exactly \(\exp(-\rho H_L)\), by the Poisson trajectory representation. This event implies \(T_n>L\). The bounds \(H_L=O_n(\sqrt L)\) in dimension one and \(H_L=O_n(L/\log L)\) in dimension two give the matching fixed-\(n\) lower probability bounds. Their upper probability bounds are (3) with the respective \(k\) choices, keeping \(n\) fixed; this proves the claimed large-\(t\) orders and also shows why a uniform exponential inequality in recurrent dimensions would be impossible.