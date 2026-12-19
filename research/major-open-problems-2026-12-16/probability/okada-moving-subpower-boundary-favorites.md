# Favorite sites with a moving subpower obstacle

Let \(S\) be planar simple symmetric nearest-neighbor walk, with range \(R_N\) through step \(N\) and local times \(L_N\). For nonempty finite \(H\subset\mathbb Z^2\setminus\{0\}\) put
\[
  M_H(N)=\max\{L_N(x):x\in R_N,\ (x+H)\cap R_N=\varnothing\},
 \qquad G_H=\mathbb E_0\sum_{j<T_H}\mathbf1_{\{S_j=0\}},
\]
with maximum zero for an empty boundary. Let \(H_N\) be a deterministic moving obstacle, with uniformly bounded cardinality \(1\le |H_N|\le q\), all of whose sites tend away from the origin, and with subpower extent:
\[
      \min_{h\in H_N}|h|\longrightarrow\infty,\qquad
      \log\bigl(2+\max_{h\in H_N}|h|\bigr)=o(\log N).
\tag{1}
\]
Then
\[
                  \frac{M_{H_N}(N)}{G_{H_N}\log N}
                   \longrightarrow 1\quad\text{in probability}.
\tag{2}
\]
The almost-sure limsup equals 1, with almost-sure convergence along \(N=\lceil e^{n^2}\rceil\). Full almost-sure convergence holds if, for some \(\eta<1/(4q)\), the extent is at most \((\log N)^\eta\) for all sufficiently large \(N\); in that range the bounds apply simultaneously to all deterministic obstacle sequences satisfying (1). For a singleton \(H_N=\{z_N\}\) the equivalent normalization is \((4/\pi)\log|z_N|\log N\).

This is a subpower-distance result for [Okada, *Topics and problems on favorite sites of random walks* (2016), §2, Open problem 2, PDF p. 6](https://arxiv.org/pdf/1606.03787#page=6). Here \(N\) is the original number of discrete-time steps, exactly the convention of \(M_{\widetilde D_N}(N)\) there. The paper particularly asks about almost-sure asymptotics at distances \(N^\beta\), \(0<\beta<1/2\); that regime, and the arbitrary-sequence almost-sure lower bound throughout the subpower regime, are not asserted. The [fixed-obstacle manuscript](okada-planar-translated-boundary-favorite-sites.md) gives the elementary potential normalization and the two-window scheme used below. The moving cardinality-uniform input we use is [Calvert–Ganguly–Hammond, *Collapse and diffusion in harmonic activation and transport*, Theorem 4](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/collapse-and-diffusion-in-harmonic-activation-and-transport/F236C7550C6E9B48D80B24DD4896518A): every positive harmonic measure from infinity of a set of bounded cardinality is bounded away from zero.

## 1. Uniform finite-obstacle formulas

Let \(a\) be the simple-walk potential kernel, \(a(x)=b\log|x|+\kappa+O(|x|^{-2})\) at infinity, with \(b=2/\pi\). For a finite nonempty set \(F\), let \(u_F\) be its nonnegative harmonic escape function, zero on \(F\) and normalized to have logarithmic coefficient \(b\). As in §2 of the fixed-obstacle companion,
\[
 u_F(x)=\sum_{y\in F} e_F(y)a(x-y)+c_F-\kappa,\qquad
 e_F(y)=(P-I)u_F(y)\ge0,\quad\sum_{y\in F}e_F(y)=1.
\tag{3}
\]
The additive constant \(c_F-\kappa\) is minus the potential sum evaluated at any point of \(F\). If \(F\subset B(0,R_0)\), (3) implies \(|c_F|\le C(1+\log(2+R_0))\) and
\[
              u_F(x)=b\log|x|+c_F+O(R_0/|x|)
                       \qquad(|x|\ge2R_0,\ R_0\ge2).
\tag{4}
\]
The implied constants are absolute since the \(e_F\)'s are nonnegative and sum to one.

For clarity, \(e_F\) is precisely harmonic measure from infinity. The killed Green function \(G_{F^c}(v,x)\), with \(v,x\notin F\), is
\[
 u_F(v)-a(v-x)+\mathbb E_v a(S_{T_F}-x).
\tag{5}
\]
Indeed the displayed function of \(v\) is bounded at infinity, zero on \(F\), and its drift off \(F\) is \(-\delta_x\); bounded stopping then gives (5) by recurrence and monotone convergence of the stopped occupation. As \(|x|\) tends to infinity at fixed \(F,v\), the last two terms cancel to \(o(1)\). Symmetry of killed Green functions and summation over the final step into \(y\in F\) show that the limiting hitting mass at \(y\) is \(Pu_F(y)=e_F(y)\).

Write \(d=\min_{h\in H}|h|\), \(R_0=2+\max_{h\in H}|h|\), and \(F=H\cup\{0\}\). For \(d\) large in terms of \(q\), a neighbor of \(0\) can reach infinity outside \(F\): connect it inside the empty ball to one of \(q+1\) parallel disjoint outward rays starting near \(0\) that avoid \(0\); at least one such ray avoids the \(q\) points of \(H\). Thus \(e_F(0)>0\), and the cited theorem gives \(e_F(0)\ge c_q>0\). The difference \(u_H-u_F\) is bounded harmonic off \(F\), with boundary values \(u_H(0)\) at \(0\) and zero on \(H\). Conditioning on its hitting location and applying \(P-I\) at \(0\) gives
\[
 u_H(0)=e_F(0)G_H,\qquad
 p_H:=\mathbb P_0(T_0^+<T_H)=1-G_H^{-1}.
\tag{6}
\]
The second equality also follows by geometric renewals. From (5) at \(v=x=0\) for the obstacle \(H\),
\[
 G_H=u_H(0)+\mathbb E_0 a(S_{T_H}).
\tag{7}
\]
The ball-exit Green function gives \(G_H\ge b\log d-O(1)\), and comparison with killing at the nearest singleton gives \(G_H\le2b\log d+O(1)\), since (7) for a singleton \(\{z\}\) is \(G_{\{z\}}=2a(z)\). In particular all these \(G_H\)'s diverge as \(d\to\infty\).

We will use two one-hole time estimates, uniform whenever \(\log R_0=o(\log t)\) and \(d\) is sufficiently large:
\[
\begin{split}
 \mathbb P_0(T_H>t)&=\frac{\pi u_H(0)}{\log t+\pi c_H}
                          \left(1+O_q\left(\frac{\log\log t}{\log t}\right)\right),\\
 \mathbb P_0(T_F^+>t)&=\frac{\pi e_F(0)}{\log t+\pi c_F}
                          \left(1+O_q\left(\frac{\log\log t}{\log t}\right)\right).
\end{split}
\tag{8}
\]
To see this, stop \(u_H\) or \(u_F\) at the obstacle or the rims of radii \(\sqrt t/\log t\) and \(\sqrt t\log t\). On their rims (4) gives the denominator up to \(O(\log\log t)\) in logarithmic units. In the strict first-step case use the expected value \(Pu_F(0)\) after the first step. The probabilities an exit from the smaller ball takes more than \(t\), or an exit from the larger ball takes at most \(t\), are \(O(e^{-c(\log t)^2})\) by the mean-exit-time iteration and exponential maximal bound from the fixed-obstacle proof. These errors are negligible relative to the main terms, using (6) and \(e_F(0)\ge c_q\). The statement is uniform, for example once \(\log R_0/\log t\) is smaller than a fixed sufficiently small constant.

## 2. A two-copy estimate with the additive constant retained

Write \(U_n=\lceil e^{n^2}\rceil\), \(M=U_{n-1}\), \(t_n=\lfloor U_n/2\rfloor\), and \(w=\lfloor M/n^{14}\rfloor\). For each \(n\), fix the obstacle under consideration throughout the entire argument, including in the future through time \(U_n\). It may vary with \(n\). Assume \(d\to\infty\) and \(\log R_0=o(n^2)\). Put
\[
 L=n^2+\pi c_H,\qquad \Delta=n^2-(n-1)^2,\qquad A=(n-1)^2+\pi c_F,\quad
 a_*=\pi u_H(0),\quad b_*=\pi e_F(0).
\]
For \(e^{n^2/4}\le |z|\le n\sqrt M\), uniformly,
\[
 \mathbb P_0(T_{H\cup(H+z)}>t_n)
             \le\frac{a_*}{L+\Delta}\left(1+O_q(\log n/n^2)\right).
\tag{9}
\]
In fact let \(V_z(x)=u_H(x)+u_H(x-z)\) and \(m_z=\min_{H\cup(H+z)}V_z\). Since \(|z|\gg R_0\), (4) gives \(m_z=b\log|z|+c_H+O(R_0/|z|)\) and \(V_z(0)-m_z=u_H(0)+O(R_0/|z|)\). On the exit rim of \(R=\sqrt{t_n}/\log t_n\), \(V_z-m_z\ge b(2\log R-\log|z|)+c_H-O(1)\); the shift \(z\) and both obstacles are uniformly \(o(R)\). This is at least \(\pi^{-1}(L+\Delta-O(\log n))\). Stopping at the obstacle union or exit, use nonnegativity on the former and the rim lower bound on the latter. The smaller-radius exit tail is exponentially small, and \(R_0/|z|\) is exponentially small. This proves (9). The term \(c_H\) is not discarded, since it can be much larger than \(\log n\).

## 3. Second moment and time interpolation

Fix \(0<\varepsilon<1\). Seek \(k=\lceil(1-\varepsilon)G_H n^2\rceil\) admissible returns per discovered site, each completed within
\[
                  D=\left\lceil\exp\sqrt{n^2\log R_0}\right\rceil
\]
steps and before hitting its translate of \(H\). Write \(p\) for this truncated return probability. By (6), and the strict single-point survival bound \(O(1/\log D)\), the truncation loss \(0\le p_H-p\le \mathbb P_0(T_0^+>D)\) is \(o(G_H^{-1})\). Thus \(\log p=-(1+o(1))/G_H\), and \(p^k=\exp(-(1-\varepsilon+o(1))n^2)\). Also \(Dk=o(w)\).

For \(\ell\in I=[\lceil M/2\rceil,M-Dk]\cap\mathbb Z\), let \(E_\ell\) be the event of those good returns to \(S_\ell\), and \(\tau_\ell\) the last of them. Let \(A_\ell\) mean first discovery at \(\ell\), no previous visit to \(S_\ell+H\), the event \(E_\ell\), and avoidance of \(S_\ell+H\) through \(U_n\) after \(\tau_\ell\). By reversal at \(\ell\), (8), and the strong Markov property at the good return stop,
\[
 \mathbb P(A_\ell)=d_n(1+O_q(\log n/n^2)),\qquad
 d_n=\frac{p^k a_*b_*}{L A}.
\tag{10}
\]
As in the fixed-obstacle proof, \(Q_n=\sum_{\ell\in I}\mathbf1_{A_\ell}\) has exponentially growing mean.

For \(\ell'-\ell>2w\), truncate \(A_\ell\)'s future avoidance at \(\ell+w\), giving \(B_\ell\). Let \(C_{\ell'}\) ask for \(E_{\ell'}\) and avoidance of \(S_{\ell'}+F\) in the preceding \(w\) steps. These events depend on disjoint increment intervals. By (8) their probabilities are at most
\[
       \frac{p^k a_*b_*}{(L-\Delta)A}
             (1+O_q(\log n/n^2)),\qquad
       \frac{p^k b_*}{A}(1+O_q(\log n/n^2)),
\tag{11}
\]
respectively. At the capped good stop \(\tau_{\ell'}\), both events and \(z=S_\ell-S_{\ell'}\) are known. If both original events occur, there are at least \(t_n\) further steps avoiding both holes. In the range of (9), combine (9) and the independent window probabilities (11). The resulting bound relative to \(d_n^2\) is
\[
 \frac{L^2}{(L-\Delta)(L+\Delta)}
                    (1+O_q(\log n/n^2))=1+O_q(\log n/n^2).
\tag{12}
\]
Notice that the moving first-discovery denominator \(A\) cancels, and the moving one-hole constant is retained through the symmetric \(L\pm\Delta\).

Outside the range of (9), drop everything except the two good return events. First condition on the past at \(\ell'\), charging \(p^k\) for the later good event. At the earlier good stop the position is again \(S_\ell\); the remaining displacement up to \(\ell'\) is a fresh walk of at least \(w\) and at most \(M\) steps. The probability it exceeds \(n\sqrt M\) is \(O(e^{-c n^2})\), and its probability of lying in the disk of radius \(e^{n^2/4}\) is \(O(e^{n^2/2}/w)=O(e^{-c'n^2})\) by the uniform \(O(1/j)\) planar walk heat-kernel bound (including its usual even/odd factor). The earlier good event costs another \(p^k\). Both errors are negligible relative to \(d_n^2\). Gaps at most \(Dk\), and the diagonal, contribute relatively \(O(Dk/\mathbb E Q_n)\) by a single-event bound, which is exponentially small since \(\log D=o(n^2)\) and \(\log \mathbb E Q_n=(\varepsilon+o(1))n^2\). Gaps between \(Dk\) and \(2w\) contribute relatively \(O(n^8w/M)=O(n^{-6})\) by independence of the good-return windows and \(a_*,b_*\ge c_q\). Consequently
\[
             \frac{\operatorname{Var}Q_n}{(\mathbb E Q_n)^2}
                         = O_{q,\varepsilon}(\log n/n^2).
\tag{13}
\]
Every counted site is already at local time at least \(k+1\) by \(M\), and avoids its translated obstacle through \(U_n\). Thus a success guarantees the lower bound for **every** \(M\le N\le U_n\) for that fixed obstacle, with \(\log N/n^2\to1\).

For (2), given the desired \(N\), use this argument on the enclosing interval with the single fixed obstacle \(H_N\). The failure bound tends to zero uniformly under (1), so no simultaneous union over all possible \(N\) or all subpower obstacles is required. Along \(U_n\) these probabilities are summable. In the logarithmic extent regime, there are \(O_q(n^{4q\eta})\) possible obstacle sets inside the extent bound for the whole interval \([U_{n-1},U_n]\). Their failure probabilities are summable by (13) and \(4q\eta<1\). For this uniform statement, at any fixed \(\varepsilon\) both the mean lower bound and (13) are uniform once \(d\) exceeds a sufficiently large fixed \(d_0(q,\varepsilon)\): then \(-G_H\log p_H\) is uniformly close to 1, and the cutoff error tends uniformly to zero in the logarithmic extent range. Countably many \(\varepsilon\)'s give the asserted almost-sure lower conclusions.

For the upper bound, on \(N\in[2^j,2^{j+1}]\) count all candidate sites discovered by \(2^{j+1}\) and making \(\lceil(1+\varepsilon)G_H j\log2\rceil-1\) returns before hitting their translated hole. For each fixed \(H\), conditional at the discovery time and ignoring the past, a given candidate has probability at most \(p_H^{\lceil(1+\varepsilon)G_H j\log2\rceil-1}\le e\,2^{-(1+\varepsilon)j}\) by (6). The probability of any candidate is \(O(2^{-\varepsilon j})\). In the interval there are \(2^{o(j)}\) possible sets of cardinality at most \(q\) within the maximum extent of the deterministic sequence, by (1). Union and Borel–Cantelli give the claimed upper bound simultaneously in time. Together with the lower bound along \(U_n\), this proves the almost-sure limsup equality.

## 4. Example coefficients

For a fixed finite cluster translated to distance \(r\to\infty\), \(c_H=O(1)\), \(u_H(0)=b\log r+O(1)\), and (7) gives \(G_H=2b\log r+O(1)\). This includes a singleton. In contrast, if there are \(m\) moving sites, all at distances comparable to \(r\) from \(0\) and from each other, evaluating (3) at each site gives \(e_H(y)=1/m+O(1/\log r)\) and \(c_H=-b(1-1/m)\log r+O(1)\). Then (7) gives
\[
                     G_H=b(1+1/m)\log r+O(1).
\]
Thus even within the subpower regime the leading normalization can depend on the separation of the obstacle sites, not just their distance from zero.