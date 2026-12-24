# Excursions on graphs without radial dead ends: a sharp geometric maximum-visit bound

**Theorem.** Let \(G\) be an infinite connected locally finite conductance network, with root \(o\), total conductance \(c(v)=\sum_{y\sim v}c_{vy}\), and its discrete-time reversible walk. Write \(S_r=\{v:d(o,v)=r\}\) for the graph-distance sphere and \(c_{\rm out}(v)=\sum_{y\in S_{r+1}}c_{vy}\) for \(v\in S_r\). In an excursion from \(o\) until its first positive return, let \(M\) be the maximal distance and \(N\) the number of times at that maximal distance. For every \(r\ge1\) such that
\[
\eta_r:=\min_{v\in S_r}\frac{c_{\rm out}(v)}{c(v)}>0,
\]
one has the exact stochastic domination
\[
\Pr_o(N\ge k\mid M=r)\le(1-\eta_r)^{k-1},\qquad k\ge1.                  \tag{1}
\]
The condition \(M=r\) entails a finite return; a nonreturning path has unbounded maximum almost surely since finite balls are exited almost surely. On an unweighted bounded-degree graph of maximum degree \(D\) with an outward neighbor at every sphere vertex, (1) holds uniformly with \(\eta_r\ge1/D\); this constant is optimal. In the recurrent case the same uniform tail holds conditional on \(M\ge r\), under the same hypothesis on each sphere from \(r\) on.

This answers the suggestion in [Benjamini, *Random Planar Metrics*, ICM 2010 §3.3, printed p. 2183](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2010.4/ICM2010.4.pdf#page=19) ([author manuscript p. 7](https://www.stat.berkeley.edu/~aldous/206-SNET/Papers/benjamini_rpm.pdf#page=7)), that the number of attainments of the excursion maximum is tight if every sphere vertex has an outward neighbor. The bounded-degree/recurrent/SRW hypotheses occur immediately before that suggestion; it also appears in [Benjamini's Diablerets 2009 problem note, p. 1](https://www.unige.ch/~smirnov/conferences/rpg09/Diablerets_Benjamini.pdf#page=1). The separate question on near-linear **high-mass** harmonic-measure support for recurrent planar triangulations, asked on the next ICM page, is not answered here.

## 1. Killed sphere trace, and why conditioning on the maximum is harmless

Write \(\tau_A\) for the first hit of a set and \(\tau_A^+\) for its first strictly positive hit. Set
\[
\begin{split}
a(v)&=\Pr_o(\tau_{S_r}<\tau_o^+,\ X_{\tau_{S_r}}=v),\\
b(v)&=\Pr_v(\tau_o<\tau_{S_r}^+\wedge\tau_{S_{r+1}}),\\
K(v,w)&=\Pr_v(\tau_{S_r}^+<\tau_o\wedge\tau_{S_{r+1}},\ X_{\tau_{S_r}^+}=w).
\end{split}
\]
Count every visit time to the sphere, including two consecutive times at distinct same-layer vertices. The pre-first-hit entrance path runs entirely below the sphere; reversing it gives exactly a path counted by \(b\). Reversibility path by path gives \(c(o)a(v)=c(v)b(v)\). Reversing the paths from one sphere visit to the next before killing gives \(c(v)K(v,w)=c(w)K(w,v)\). Thus \(K\) is self-adjoint on \(\ell^2(S_r,c)\). An immediate move outward kills, so \(K\mathbf1\le q\mathbf1\), where \(q=1-\eta_r<1\). The nonnegative matrix \(K\) has every eigenvalue in \([-q,q]\) (its \(\ell^\infty\) operator norm is at most \(q\)).

For \(k\ge1\), first get to \(S_r\), take \(k-1\) successful trace transitions, then go back to \(o\) before another sphere visit or an outward hit. Since distance changes by at most one, this is precisely
\[
\Pr_o(M=r,N=k)
   =\sum_v a(v)(K^{k-1}b)(v)
   =c(o)^{-1}\langle b,K^{k-1}b\rangle_c.                            \tag{2}
\]
A geodesic outward and its reverse have positive probability, so \(\Pr_o(M=r)>0\). Sum (2) to get the conditional tail
\[
\frac{\langle b,K^{k-1}(I-K)^{-1}b\rangle_c}
     {\langle b,(I-K)^{-1}b\rangle_c}.
\]
This is an average of \(\lambda^{k-1}\) over the positive spectral measure of \(b\), reweighted by \((1-\lambda)^{-1}\) and normalized. It is at most \(q^{k-1}\), including negative eigenvalues. In particular no positive-association assumption on successive visits, and no division by a possibly small level probability in a rough escape bound, is needed. The assertion conditional on \(M\ge r\) follows by mixing the exact-level estimates.

**Sharpness.** For any integer \(D\ge2\), take levels \(1,2,\ldots\), each a clique on \(D-1\) labels, and join matching labels in successive levels. A single root joins all vertices of level 1. This is recurrent (the interlevel cuts have \(D-1\) edges), has maximum degree \(D\), and every sphere beyond the root has outward transition \(1/D\). Starting in \(S_r\), a first inward step has probability \(1/D\); after it, gambler's ruin on the symmetric lazy level coordinate gives chance \(1/r\) of reaching 0 before returning to \(r\), including \(r=1\). Hence \(b\equiv1/(Dr)\), and \(K\) has constant row sum \(1-1/D-1/(Dr)\). Formula (2) says \(N\mid M=r\) is geometric with that continuation parameter. Let \(r\to\infty\) for equality in the limiting bound. The uniformity assumption cannot simply be dropped: chain finite beads consisting of a large clique between two singleton vertices adjacent to every vertex of the clique, using a single bridge from one bead's right singleton to the next bead's left singleton. This is recurrent by the separating bridges and every vertex has an outward neighbor, but at the layer of a clique of size \(m\), \(b\) and the row sum of \(K\) are constant by symmetry, and the latter is at least \((m-1)/(m+1)\). Taking \(m\to\infty\) makes the conditional numbers non-tight.

## 2. Two-sided resistance increments and the harmonic-measure consequence

Let \(\mu_r\) be the (unconditioned) first-hit distribution on \(S_r\) from \(o\), and \(R_r=R_{\rm eff}(o,S_r)\), with \(S_r\) wired. Write \(p_r=\Pr_o(\tau_{S_r}<\tau_o^+)=1/(c(o)R_r)\), the standard escape-conductance identity. Repeated attempts from \(o\) give \(a=p_r\mu_r\), since a finite ball is exited almost surely; this remains true on transient networks. Also \(p_r-p_{r+1}=\Pr_o(M=r)\), since a path never returning to \(o\) cannot be confined to that finite ball. From (2) at \(k=1\), without an outward assumption,
\[
\Pr_o(M=r,N=1)=c(o)p_r^2\sum_{v\in S_r}\frac{\mu_r(v)^2}{c(v)}.
\]
Thus
\[
R_{r+1}-R_r=\frac{p_r-p_{r+1}}{c(o)p_rp_{r+1}}
       \ \ge\ \sum_{v\in S_r}\frac{\mu_r(v)^2}{c(v)}.                 \tag{3}
\]
The factor \(p_r^2\) above is essential when \(\mu_r\) denotes the unconditioned exit law. This proof does not sum probabilities of disjoint exact heights as though their sum could diverge.

For the converse at a sphere with every \(c_{\rm out}(v)>0\), restrict to the finite network up to \(S_r\), take the Thomson minimizing unit current from \(o\) to \(S_r\), and append it to the next sphere. Its terminal load at \(v\) is \(\mu_r(v)\) (the electric-current/first-hit law). Split this load over the outgoing edges in proportion to their conductances. The old and appended edges are disjoint, and the appended energy is exactly \(\sum_v\mu_r(v)^2/c_{\rm out}(v)\); common endpoints on \(S_{r+1}\) only add their sink loads. Thomson's principle now yields
\[
R_{r+1}-R_r\ \le\ \sum_{v\in S_r}\frac{\mu_r(v)^2}{c_{\rm out}(v)}.    \tag{4}
\]
The electrical background is [Lyons–Peres, *Probability on Trees and Networks*, Ch. 2](https://rdlyons.pages.iu.edu/prbtree/book_online.pdf#page=41). In particular, when every sphere vertex has an outward neighbor in simple unweighted maximum degree \(D\),
\[
\frac{1}{D}\sum_v\mu_r(v)^2\ \le\ R_{r+1}-R_r\ \le\ \sum_v\mu_r(v)^2.
\]
Consequently recurrence is **equivalent** to \(\sum_r\sum_{v\in S_r}\mu_r(v)^2=\infty\) in this class. In the recurrent case this implies the infinitely-many-radii conclusion of Benjamini's Proposition 3.4, and in fact exceeds any prescribed positive summable comparison sequence infinitely often. This is a collision-probability conclusion, not an upper bound on the number of vertices carrying \(1-o(1)\) of the measure. A targeted search for the specific outward-neighbor conjecture, the exact limiting-sphere geometric bound, and the two-sided exit-law resistance increment did not locate an earlier statement in this generality; the one-dimensional gambler's ruin and the electrical identities are standard.
