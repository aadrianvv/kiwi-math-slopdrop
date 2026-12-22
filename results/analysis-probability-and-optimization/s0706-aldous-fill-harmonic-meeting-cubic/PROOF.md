# The Aldous–Fill harmonic meeting bound is not sharp even on cubic graphs

For a finite connected graph \(G\), use rate-one continuous-time simple random walk, \(\pi\) its invariant law, \(T_v\) the hitting time of \(v\), and \(M\) the first meeting time of two independent copies. Put
\[
 t_{\rm meet}=\max_{x,y}\mathbb E_{x,y}M,\qquad
 \mathcal H_\tau=\left(\sum_{v\in V(G)}
    \frac{\pi(v)}{\max\{\mathbb E_\pi T_v,\tau\}}\right)^{-1}
 \quad(\tau\ge0).
\]
**Theorem.** There is a sequence of finite connected simple \(3\)-regular graphs, and hence with uniform invariant laws, for which \(\mathcal H_0/t_{\rm meet}\to\infty\). The same holds for any choice of nonnegative cutoffs \(\tau\) along the sequence.

This strengthens the negative answer to [Aldous–Fill, *Reversible Markov Chains and Random Walks on Graphs*, Ch. 14 (1994), Open Problem 14.8, p. 463](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=463). The problem asks whether \(\mathcal H_{\tau_1}\le Kt_{\rm meet}\) for the stated variation-mixing cutoff \(\tau_1\) and a universal \(K\). The original unrestricted inequality was already refuted on unweighted spider trees by [Sen Cao, Zenodo 24821986](https://doi.org/10.5281/zenodo.24821986) ([claim and scope record](https://isitsolved.com/claims/3585)); their growing-degree hub is not regular. The new assertion here is the fixed cubic, uniform-stationary restriction. No claim is made to the original unrestricted disproof. The proof uses a reflected-line projection and a degree-preserving slow transfer through ladders. It does not concern the separate nonreversible maximum-hitting upper conjecture.

## 1. The finite macrograph

Let \(P\) be a spider with hub \(o\) and \(m\ge2\) disjoint arms of length \(L\ge2\). Use the continuous-time macro chain with rate \(1/m\) from \(o\) to each neighboring arm vertex and rate \(1\) along every directed edge out of a nonhub vertex. Its invariant law is
\[
 \mu(o)=\frac{1}{L+1},\qquad \mu(j,k)=\frac{1}{m(L+1)}\quad
 (1\le j\le m,\ 1\le k\le L).
 \tag{1}
\]
Every edge has stationary conductance \(1/[m(L+1)]\). The depth chain on \([0,L]\cap\mathbb Z\) has rate \(1\) along each incident edge. In particular its stationary-start mean hitting time of \(0\) is \(L(2L+1)/6\), by solving the one-dimensional equations with successive differences \(L,L-1,\ldots,1\). Also
\[
 \mathbb E_\mu T_{(j,k)}\ge c m L k
 \tag{2}
\]
for an absolute \(c>0\). To see this, for an edge from parent \(a\) to child \(b\), the mean time from \(a\) to \(b\) is the invariant mass on the \(a\)-side divided by the conductance of the edge: sum the hitting-time equation over that component. Every parent-side mass along the path from \(o\) to \((j,k)\) is bounded below absolutely, since it includes all other arms and the hub. Sum over the \(k\) edges and use that a \(\mu\)-start outside arm \(j\) must first reach \(o\), or is already there.

For two independent macro chains, the worst expected time of their first **simultaneous** visit to \(o\) is at most \(C L^2\log(L+2)\). Indeed the depth chain is the image of the walk with edge rate \(1\) on the cycle of length \(B=2L+2\), under \(i\mapsto\min(i,2L+1-i)\) for \(0\le i\le2L+1\). Endpoint steps that leave the image unchanged cause no difficulty. The two depth chains thus reach joint depth zero no later than their lifts hit \((0,0)\) on the two-dimensional \(B\)-torus. Its Fourier eigenvalues are \(4-2\cos(2\pi p/B)-2\cos(2\pi q/B)\). The point-hitting formula from the centered Green kernel gives a worst mean at most twice the sum of their nonzero reciprocals, which is \(O(B^2\log B)\) by summing \(CB^2/(p^2+q^2)\) over centered residues. Consequently with probability bounded below by an absolute positive constant, from any macro start the two chains are simultaneously at \(o\) **throughout an interval of length \(2\)** completed by
\[
 T_L=C_0 L^2\log(L+2).
 \tag{3}
\]
For example, use Markov's inequality at four times the worst mean and then the independent rate-one hub holding times for length \(2\), taking \(C_0\) large enough.

## 2. Cubic realization and its trace

Fix \(L,m\) throughout the \(W\)-limit below. Write \(C_{L,m}\) for constants allowed to depend on these fixed parameters. Let \(W\) run over sufficiently large even integers, \(r=\lfloor W^{1/4}\rfloor\), and
\[
 a=a_W=\frac32(r+1)W .
\]
For each macro vertex \(i\) choose a simple cubic expander block \(B_i\) of size \(N_i\), with \(N_o=mW\) and \(N_i=W\) otherwise. Uniformly positive edge expansion at all sufficiently large even orders follows for example from [Friedman's theorem as formulated in Bordenave, Theorem 1 and the definition of the simple graph model, PDF p. 2](https://arxiv.org/pdf/1502.04482#page=2).

Choose a spanning tree in each block. For every incident macro edge delete a distinct internal edge not in the spanning tree, with all selected edges in this block vertex-disjoint. There are \(N_i/2+1\) nontree edges and the degree is bounded, so a fixed number of disjoint choices is possible by greedy selection. The resulting block stays connected and keeps a spectral gap bounded below in \(W\) when giving each retained edge rate \(1/3\). In fact a set of size at least \(2m/h\), where \(h\) is the original edge-expansion lower bound, loses at most \(m\) boundary edges and retains expansion at least \(h/2\); a smaller proper set has a boundary edge by the retained spanning tree. The usual finite reversible Cheeger inequality, with rates bounded and uniform measure, gives the gap.

For every macro edge attach a private ladder with \(r\) rungs: there are two rails with sites at levels \(1,\ldots,r\), neighboring sites along each rail are joined, and a rung joins the two sites at each level. The two endpoints of the deleted edge of the first block attach to the two near rail ends, and the two endpoints of the deleted edge of the second block to the far ends. These added port edges fill the missing degrees. Each ladder vertex has degree three, so the resulting graph \(G_{L,m,W}\) is simple, connected and cubic. Its random walk uses rate \(1/3\) per edge and has uniform stationary measure. Write \(\mathcal B=\bigcup_i B_i\) for the retained set of vertices, omitting all ladder vertices.

Erase the time spent outside \(\mathcal B\), calling the resulting trace walk \(Y\). Each ladder excursion starts at level \(1\) relative to the entered end. The longitudinal walk before it returns to a block has left/right rates \(1/3\) on \([0,r+1]\), ignoring rungs. It hits the opposite block with probability \(1/(r+1)\) by linear harmonicity, and its mean duration from level \(1\) is \(3r/2\). From an arbitrary ladder site, mean duration to some block is \(O(r^2)\). Thus from each of the two ports for the edge to a neighboring block the trace leaves for that block at rate \(1/[3(r+1)]\). Excursions returning to the same block can add an internal transition (or be invisible). The trace has symmetric rates: reverse each ladder path between its two block endpoints, or use the symmetric Schur complement of the full generator. Deleting all cross-block transitions gives a reflected trace chain on each \(B_i\), with uniform stationary measure and a spectral gap bounded below in \(W\), since its internal rates include the retained expander. Its kernel \(P^i_s\) therefore obeys
\[
 \int_0^t P^i_s(x,z)\,ds=\frac{t}{N_i}+O_{L,m}(1)
 \quad\text{for all }x,z\in B_i,\ t\ge0.
 \tag{4}
\]
Here the entrywise difference of \(P^i_s\) from the constant projection is bounded by the exponential of minus the gap times \(s\), using symmetry on the counting-measure space.

Let \(w=W\sqrt r\) and \(\delta=w/a\asymp r^{-1/2}\). In a trace-time window of length \(w\), uniformly over every microscopic starting point in a given block and over every length at most \(w\), the probability of some block crossing is \(O_{L,m}(\delta)\). Indeed, couple to the reflected trace on that block until a crossing clock rings, and use (4) integrated against the finitely many port rates \(1/[3(r+1)]\). After a first crossing, the same bound applies at its stopping time to the remaining window. Hence two or more crossings have probability \(O_{L,m}(\delta^2)\). More precisely, for a given neighbor block \(j\) of \(i\), the expected number of proposed \(i\)-to-\(j\) crossings in a full reflected window is
\[
 \frac{2w}{3(r+1)N_i}+O_{L,m}(r^{-1}).
\]
The two proposals are rates at the two ports of the corresponding edge. To see the error in using the expected number rather than the probability of a first crossing, generate proposed cross-block jumps as extra independent marks conditional on the reflected trajectory. Total proposed counts in any remaining window have uniformly bounded expectation \(C_{L,m}\delta\) from every start, by (4). Conditioning at any proposal bounds the expected number of ordered pairs of proposals by \(C_{L,m}\delta^2\). The same bound on two actual crossings then gives
\[
 \mathbb P_x(Y_w\in B_j)=\delta\,q_{ij}+O_{L,m}(\delta^2),\qquad
 q_{ij}=W/N_i \text{ on neighboring pairs}.
 \tag{5}
\]
Nonneighbors have probability \(O_{L,m}(\delta^2)\); the diagonal follows by summation. The \(q_{ij}\) are exactly the macro rates in §1.

For every fixed scaled horizon \(U\), the trace block labels at times \(k w\), \(k\delta\le U\), can now be coupled to the continuous-time macro chain sampled at times \(k\delta\), with mismatch probability \(O_{L,m,U}(\delta)\). Indeed, its transition matrix \(e^{\delta q}\) and (5) differ by \(O_{L,m}(\delta^2)\) uniformly over microscopic histories conditional on the current block. Couple the rows successively and sum the errors over \(O_U(\delta^{-1})\) windows. The probability of a window containing at least two block switches, in either process, is also \(O_{L,m,U}(\delta)\) in total. Thus (a) first visits to a given block or union converge in distribution on the \(a\) scale, using continuity of the finite-chain hitting-time law at positive times, and (b) if the macro labels stay in a certain block throughout a fixed interval, then the trace stays in it throughout all whole windows lying inside that interval, outside the stated error. Both conclusions are uniform over initial points in a fixed block. The couplings can be used independently for two walks.

The physical clock differs negligibly from trace time on this scale. Given a retained start, denote the inverse occupation clock by \(b(s)\), so \(b(s)-s\) is elapsed ladder time through trace time \(s\). In each trace window, the expected number of crossings is \(O_{L,m}(\delta)\) by the geometric iteration of the uniform remaining-window bound. Decompose at these crossings. Up to the next crossing a block segment is dominated for nonnegative occupation integrals by its reflected trace run for the whole window, since they agree before the crossing. Formula (4) and the bounded number of ports give a total expected port-occupation time \(O_{L,m}(w/W+1)\) per window, using the strong Markov property for each segment start. Summing \(O_U(\delta^{-1}+1)\) windows gives \(O_{L,m,U}(r)\) expected port time. In the trace clock every port attempts its original ladder departure at rate \(1/3\), including those attempts that return to the same port. At the start of each attempt its future duration has conditional mean \(3r/2\); its trace time of initiation is known before this duration is drawn. Therefore
\[
 \mathbb E\sup_{s\le aU}(b(s)-s)=O_{L,m,U}(r^2)=o(a)
 \tag{6}
\]
uniformly over retained starts, by integrating the attempted-departure intensity and using monotonicity of the delay. A starting ladder incurs an additional first-entrance delay of mean \(O(r^2)=o(a)\), and subsequently the same bounds, by the strong Markov property at first entrance in \(\mathcal B\).

## 3. Actual simultaneous co-location in the hub block

First, (3), the independent trace couplings, and (6) imply that, uniformly over all initial points of the two actual walks, there is probability at least an absolute \(c_0>0\) of reaching \(B_o\times B_o\) by time \((T_L+2)a\), for all sufficiently large \(W\) depending on \(L,m\). For clarity about the two separate clocks, condition on the respective first block entrance times and endpoints if needed; the future two paths are independent given them. On the macro joint hub interval of length \(2\), the two trace paths are in the hub in every interior grid window. On the event that the total physical clock discrepancy for each up to the needed horizon is less than \(a/8\), a central common real-time interval of length at least \(a\) has both trace-clock labels at the hub whenever the corresponding walk is retained. The total possibly omitted real-time measure for the two walks together is less than \(a/4\). Thus there is an actual time with both in \(B_o\). Endpoint misses and the initial first-entrance delays tend uniformly to zero in probability by (6); choose one joint event rather than conditioning on a future avoidance.

Next we prove that, from **any two actual points in \(B_o\)**, the walks meet with probability \(1-o_{L,m}(1)\) before an additional deterministic time \(o(a)\). Consider the tethered hub graph consisting of \(B_o\) and its \(m\) incident ladders, with the far exits to the arms removed, and use rate \(1/3\) per retained edge. Its invariant law is uniform on \(N=mW+2mr\) vertices. The same edge clocks couple this chain to the original walk until the first entrance to a neighboring block, by rejecting those far-exit transitions in the tethered chain. For \(t_* = O_{L,m}(W\sqrt r+r^2\log W)=o(a)\), the probability of that first entrance by time \(t_*\), from anywhere in \(B_o\), is \(o_{L,m}(1)\). Physical time spent in the trace by then is at most \(t_*\); integrating the successful trace crossing rates on the reflected hub chain as in (4) gives the upper bound
\[
 C_{L,m} r^{-1}(t_*/W+1)=o(1).
 \tag{7}
\]

The tethered graph has gap \(\gtrsim_{L,m} r^{-2}\). To verify this, use the mean of a function on \(B_o\) as comparison constant in the variance on the full tethered graph. The core sum of squared deviations is controlled by its uniform spectral gap. For a ladder vertex, subtract the value at a core port along a rail of length at most \(r\), and use Cauchy–Schwarz. Summing the resulting squared differences over the \(2r\) sites of a ladder costs at most \(C r^2\) times the ladder-edge energy. The remaining terms are bounded by \(O_{L,m}(r)\) times the core sum of squared deviations. Dividing by \(N\) proves the stated Poincaré bound. Thus two tethered walks can be brought within \(o(1)\) in total variation of independent uniform starts by a burn-in \(C_{L,m}r^2\log W\), by the symmetric \(L^2\) spectral contraction.

For a core vertex \(x\), the tethered centered Green diagonal satisfies
\[
 Z(x,x)=\int_0^\infty \left(P_s(x,x)-\frac1N\right)ds
   \ \le C_{L,m}(1+r^2/W)=O_{L,m}(1).
 \tag{8}
\]
Indeed \(Z=3\mathcal L^\dagger\) for the unweighted graph Laplacian \(\mathcal L\). Its diagonal is at most three times the average raw electrical resistance from \(x\), since \(\mathcal L^\dagger\) has row sums zero and nonnegative trace. The resistance to another core point is \(O_{L,m}(1)\) using the core spectral gap. To a ladder point it is \(O_{L,m}(r+1)\), by appending a path to a core-port unit flow. There are only \(2mr\) ladder vertices, giving (8).

Under independent stationary tethered starts, let \(I_s=\mathbf 1_{\{X_s=Y_s\in B_o\}}\), and \(J_t=\int_0^t I_s\,ds\). Put \(p=|B_o|/N^2\). Then \(\mathbb E J_t=pt\), and by symmetry of \(P_s\),
\[
 \mathbb E[I_0 I_s]
 =\frac{1}{N^2}\sum_{x\in B_o}\sum_{z\in B_o}P_s(x,z)^2
 \le \frac{1}{N^2}\sum_{x\in B_o}P_{2s}(x,x).
\]
Using (8) in the stationary covariance integral gives
\[
 \frac{\operatorname{Var}J_t}{(\mathbb E J_t)^2}
 \le \frac{C_{L,m}}{pt}+\frac{1}{Np}-1
 = O_{L,m}(W/t+r/W).
\]
With \(t=W\sqrt r\) this tends to zero, so a tethered meeting in the core happens with probability \(1-o(1)\) after the burn-in and within this additional time. By (7) the tethered behavior up to then transfers to the two original walks with probability \(1-o(1)\). This proves the claimed actual meeting bound from a joint hub start.

Use the strong Markov property at the first simultaneous entry in the hub block, followed by the preceding conclusion. The probability of a meeting by a deterministic time at most \((T_L+3)a\) is bounded below by an absolute constant from **every** initial pair, once \(W\) is sufficiently large for the fixed \(L,m\). Iterating deterministic intervals gives
\[
 t_{\rm meet}(G_{L,m,W})\le C a L^2\log(L+2)
 \tag{9}
\]
with absolute \(C\).

## 4. All target categories in the harmonic mean

For \(v\in B_i\) the mean stationary hitting time is at least the mean entrance time of \(B_i\). From a stationary start conditional on \(\mathcal B\), the initial block law is exactly (1); the omitted stationary mass is \(o(1)\) as \(W\to\infty\). Physical entrance time dominates the corresponding trace entrance time from a retained start. The limit in §2, integrated over a large fixed scaled horizon, therefore gives
\[
 \liminf_{W\to\infty}\ \inf_{v\in B_i}\frac{\mathbb E_\pi T_v}{a}
 \ \ge \mathbb E_\mu T_i .
 \tag{10}
\]
This inference needs only convergence of truncated means, then monotone convergence in the finite macro chain; no uniform integrability of the full microscopic hitting times is needed.

For a target vertex anywhere in a ladder, choose any third macro vertex distinct from its two endpoint blocks. A stationary start in that third block has probability bounded below in \(W\) for fixed \(L,m\), and must enter the union of the two endpoint blocks before reaching the target. Its mean time to enter that union, divided by \(a\), has a strictly positive lower limit by the same trace comparison. There are finitely many ladders for fixed \(L,m\). Thus \(\mathbb E_\pi T_v\ge c_{L,m}a\) uniformly over all ladder targets for sufficiently large \(W\), while their total stationary mass tends to zero. This also handles the zero-cutoff assertion.

Combining (1), (2), and (10) with the hub hitting value gives
\[
 \limsup_{W\to\infty}
   a\sum_{v\in V(G_{L,m,W})}\frac{\pi(v)}{\mathbb E_\pi T_v}
 \le \frac{C}{L^3}+\frac{C\log(L+2)}{mL^2}
 \tag{11}
\]
with an absolute constant, since the total limiting arm mass at each depth is \(1/(L+1)\). Now choose \(m=L^2\). For each \(L\), take a sufficiently large even \(W(L)\) so that (9) holds and the left side in (11) before taking the limit is at most \(C'/L^3\). This order of limits does not require the microscopic error bounds to be uniform in \(L,m\). Hence \(\mathcal H_0\ge c\,aL^3\), whereas \(t_{\rm meet}\le C\,aL^2\log(L+2)\), proving the divergent ratio. Since \(\mathcal H_\tau\ge\mathcal H_0\) for every nonnegative cutoff, the result applies in particular to the literal \(\tau_1\) formulation.