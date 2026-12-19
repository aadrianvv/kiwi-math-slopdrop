# An elementary mean-hitting upper bound for reversible cover times

Let \(X\) be any finite irreducible reversible chain with stationary law \(\pi\), in discrete or continuous time. For a target set \(S\) of size \(m\ge2\), let \(C_S\) be its cover time, \(T_y=\inf\{t\ge0:X_t=y\}\), \(h(x,y)=\mathbb E_xT_y\), and \(a=\max_{y\in S}\mathbb E_\pi T_y\). Write \(H_\ell=\sum_{j=1}^{\ell}1/j\). Then for any starting law \(\lambda\),
\[
 \boxed{\quad \mathbb E_\lambda C_S\le
 \frac1m\sum_{y\in S}\mathbb E_\lambda T_y+
 \left(H_{m-1}-\frac14+\frac{1}{2m}\right)a . \quad}                  \tag{1}
\]
In particular \(\mathbb E_\pi C_S\le (H_{m-1}+3/4+1/(2m))a\). This estimate uses no mixing assumptions or degree, conductance, or stationary-mass comparability. With \(S\) the whole \(n\)-state space of a transitive reversible chain, \(a=\tau_0=\mathbb E_\pi T_y\) and the first term in (1) is exactly \(\tau_0\) from every start. The resulting \((1+o(1))\tau_0\log n\) upper bound is the one asked for in [Aldous–Fill, Chapter 7 (dated January 1994), Open Problem 7.6, printed p.243](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=243). Its first-order constant is sharp already on the complete graph.

**Priority scope.** The leading asymptotic for simple transitive graphs already follows from [Ding–Lee–Peres, Annals 2012, Theorems 1.4 and 2.8](https://annals.math.princeton.edu/wp-content/uploads/annals-v175-n3-p08-p.pdf): represent the GFF by centering its constant mode, so its vertex variance is \(\tau_0/(2|E|)\), and \(|E|(\mathbb E\max\eta)^2\le\tau_0\log n\) by the Gaussian exponential bound. The maximal hitting time is at most \(2\tau_0\); along sequences of cover time comparable to \(\tau_0\log n\), the DLP error factor tends to one (smaller cover times satisfy the desired bound anyway). Their network proof uses symmetric conductances and yields the same weighted asymptotic with the corresponding total conductance in place of \(2|E|\); we do not claim first proof of the old asymptotic. The point here is an elementary, finite additive \(O(a)\) error and arbitrary reversible target-subset scope, using the classical [Matthews permutation method](https://doi.org/10.1214/aop/1176991682). Targeted searches did not locate (1) or the argument below.

## 1. An exact identity for the discovery order

Sample an independent uniform permutation of \(S\). Let \(\sigma_\ell\) be the time all the first \(\ell\) tested targets in the permutation have been visited (so \(\sigma_0=0\)); these are stopping times when the full test permutation is revealed at time zero. If the next tested target \(y\) has already been seen at \(\sigma_{\ell-1}\), the increment is zero, otherwise its conditional mean at that stopping time is \(h(X_{\sigma_{\ell-1}},y)\) by the strong Markov property. The event that \(y\) is as yet unseen is measurable there. The first increment has mean \(m^{-1}\sum_{y\in S}\mathbb E_\lambda T_y\), including the possible zero time for a target equal to the initial state.

Only after applying this stopping-time calculation, average over the permutation conditional on the path’s eventual discovery order \(v_1,\dots,v_m\) of the targets (which has no tied first visits to distinct sites). The successive maxima of revealed discovery ranks form a record chain. A pair of ranks \(i<j\) occurs as successive records exactly when rank \(i\) is first in the test permutation among the ranks \(i,i+1,\dots,m\), and rank \(j\) is first among \(i+1,\dots,m\). The conditional probability is \(1/[(m-i)(m-i+1)]\). The current state at the earlier record time is \(v_i\). Consequently if \(A_k=\sum_{m-k<i<j\le m}h(v_i,v_j)\) for the ordered last \(k\) targets, \(A_1=0\), we have the exact expectation identity
\[
 \mathbb E_\lambda C_S=
 \frac1m\sum_{y\in S}\mathbb E_\lambda T_y+
 \mathbb E_\lambda\sum_{k=2}^m\frac{A_k-A_{k-1}}{k(k-1)} .
                                                                    \tag{2}
\]
No strong Markov step conditions on the full discovery order. Formula (2) also holds before assuming reversibility.

## 2. Reversibility bounds every ordered suffix

In continuous time let \(p_t\) be the transition kernel and
\[
 G(x,y)=\int_0^\infty (p_t(x,y)/\pi(y)-1)\,dt .
\]
This is a symmetric positive semidefinite matrix: in any orthonormal eigenbasis in \(L^2(\pi)\), sum \(\lambda_j^{-1}\psi_j(x)\psi_j(y)\) over the positive eigenvalues \(\lambda_j\) of the negative generator. Its columns have \(\pi\)-mean zero. Solving the hitting-time Poisson equation gives \(h(x,y)=G(y,y)-G(x,y)\): this right side vanishes at \(x=y\) and its negative generator is 1 off \(y\). Thus \(G(y,y)=\mathbb E_\pi T_y\). For any ordered \(k\) distinct targets \(w_1,\dots,w_k\),
\[
 \sum_{i<j} h(w_i,w_j)
 =\sum_{j=1}^k (j-1)G(w_j,w_j)-\sum_{i<j}G(w_i,w_j)
 \le \frac{k(k-1)}2a+\frac{k}2a=\frac{k^2}2a ,
\]
where the off-diagonal bound is the nonnegativity of the quadratic form on the indicator of the subset. No typicality of the discovered or undiscovered set is needed.

Now sum by parts in (2). The bound on the ordered suffixes gives
\[
 \frac{A_m}{m(m-1)}+\sum_{k=2}^{m-1}\frac{2A_k}{k(k^2-1)}
 \le a\left(\frac{m}{2(m-1)}+\sum_{k=2}^{m-1}\frac{k}{k^2-1}\right)
 =a\left(H_{m-1}-\frac14+\frac1{2m}\right).
\]
The computation includes \(m=2\) by an empty sum. In discrete time use the rate-one Poissonized chain; first-hitting and cover expectations are unchanged, since the independent exponential holding times between original steps have mean one. The complete graph with no self loops has \(h(x,y)=n-1\) for distinct states and \(\mathbb E C=(n-1)H_{n-1}\), \(\tau_0=(n-1)^2/n\), verifying sharpness of the leading constant. No optimal finite additive constant is asserted.
