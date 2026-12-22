# Recurrent planar triangulations can have exponentially spread sphere harmonic measure

**Theorem.** There is a deterministic one-ended triangulation of the plane of maximum vertex degree eight, recurrent for simple random walk and with an outward neighbor at every distance-sphere vertex, such that for some \(c,C>0\) and a sequence \(r_j\to\infty\), its harmonic measure from the root satisfies
\[
  \max_{v\in S_{r_j}}\Pr_o(X_{\tau_{S_{r_j}}}=v)\le C e^{-c r_j}.       \tag{1}
\]
Every vertex of \(S_{r_j}\) lies on the outer boundary component. In particular any set carrying even half the harmonic measure on those metric spheres needs exponentially many vertices.

This gives a negative answer to the **first, all-spheres** question in [Benjamini's Diablerets 2009 problem note, p. 2](https://www.unige.ch/~smirnov/conferences/rpg09/Diablerets_Benjamini.pdf#page=2), asking for \(o(r\log^2r)\)-size high-mass support on the exterior boundary of balls of every bounded-degree recurrent planar triangulation. The same note gives a different alternative with freely chosen minimal cutsets, and [Benjamini's ICM 2010 §3.3, p. 2184](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2010.4/ICM2010.4.pdf#page=20) asks about freely chosen domains containing graph balls for arbitrarily large radii. **Neither flexible-cutset question is refuted.** In fact the example below has arbitrarily distant cutsets of size three. Benjamini credits Kozma with a nontriangulation counterexample to small support on arbitrary minimal cutsets; that is a different scope in both directions. No UIPT or unimodular counterexample is claimed. A targeted search for the specific planar-triangulation, metric-sphere conclusion found no exact prior.

## 1. The triangulation

Start with a root joined to the three vertices of a first circular level, triangulating the interior. Place the subsequent levels on concentric circles in a topological planar embedding, at integer radii, with edges drawn as arcs only within or between consecutive levels. The elementary expanding annulus with \(m\) inner vertices \(a_i\) and \(2m\) outer vertices \(b_k\) has all circular edges and interlevel edges
\[
      a_i b_{2i-1},\quad a_i b_{2i},\quad a_i b_{2i+1}
\]
(indices cyclic). Its three triangles per inner index have corners
\((a_i,b_{2i-1},b_{2i})\), \((a_i,b_{2i},b_{2i+1})\), and \((a_i,a_{i+1},b_{2i+1})\). The contracting annulus is its radial reverse. Thus the inner vertices have three outward edges and the outer vertices have one or two inward edges in an expanding annulus; the reverse counts hold in a contracting annulus.

In block \(j\ge1\) concatenate \(L_j=4^j\) expanding annuli starting at width three, then \(L_j\) contracting ones down to width three. Those width-three cuffs are identified between blocks. As every nonroot vertex has an inward neighbor, the displayed level is its graph distance from the root. Every level vertex also has an outward neighbor; successive outward steps go to infinity, so each entire sphere is on the outer boundary. The outer tail after any given level is connected, proving one-endedness. The maximum degree is at most \(2+3+3=8\), and the infinitely many distinct width-three-to-six cuts have nine edges each, so recurrence follows from Nash–Williams (or by the sum of their energy costs for any unit flow). Write \(b_j=1+2\sum_{i<j}L_i\) for the base level of block \(j\), and \(r_j=b_j+L_j\) for its peak; \(r_j\le 2 L_j\).

## 2. A uniformly nonamenable expanding comparison

Let \(H\) be the triangulation with exactly the same three-vertex first circle and root cap but with doubling continued forever. This graph has degree at most seven. Orient just the interlevel edges outward. The number of outward minus inward such edges is at least one at every vertex, including the root and the first sphere. For every finitely supported real \(f\), summation by parts and Cauchy–Schwarz give, with \(D=7\),
\[
 \sum_v f(v)^2
 \le \sum_{u\to v}(f(u)^2-f(v)^2)
 \le \Big(\sum_{\{u,v\}}(f(u)-f(v))^2\Big)^{1/2}
      \Big(2D\sum_v f(v)^2\Big)^{1/2}.
\]
Thus the energy on the first right-hand factor squared is at least
\((2D^2)^{-1}\sum_v d(v) f(v)^2\). The lazy transition operator on \(\ell^2(d)\) has nonnegative spectrum and the form of its complement is one half this energy; hence its norm is at most \(\rho=1-(4D^2)^{-1}<1\). By Cauchy–Schwarz on the two coordinate vectors, \(p_n^H(u,v)\le \sqrt{d(v)/d(u)}\rho^n\) for the lazy chain. No visit can occur before graph distance many steps. Summing this bound in \(n\), and recalling that holding does not affect hitting probabilities, gives
\[
   \Pr_u^H(\tau_v<\infty)\le C\rho^{d_H(u,v)}                          \tag{2}
\]
for the simple walk as well.

## 3. Conditioning on the winning attempt out of the thin cuff

Consider block \(j\) in the recurrent triangulation and call the spheres of levels \(b_j,r_j\) respectively \(B,T\). An attempt starts at a visit to \(B\) and stops at the next visit to \(B\) or the first hit of \(T\), whichever comes first. If it starts inward or stays on \(B\), it cannot win. For any start \(u\in B\) and any \(v\in T\), a winning attempt at \(v\) uses only the expanding part of the block. Identify it with the first \(L_j\) annuli of \(H\), including the starting cuff and stopping at its return or the outer target. The path probabilities agree after the first step, since all intermediate vertices have exactly the same neighbors and degrees. The first step outward has probabilities differing by at most a fixed degree ratio, and the graph distance from the starting level to the target is \(L_j\). Therefore (2) bounds the probability of such an attempt by \(C\rho^{L_j}\), uniformly in \(u,v,j\).

The probability that an attempt wins at some point of \(T\) is at least a constant \(p_*>0\) uniformly in \(j,u\): the first move is outward with probability at least \(3/8\); until hitting \(B\) or \(T\), the current expanding level \(h\) has three outward and at most two inward neighbors. The function \((2/3)^h\), numbering \(B\) by \(h=0\), is a supermartingale because \(3[(2/3)-1]+2[(3/2)-1]=0\); horizontal steps do not change it. From level 1, bounded optional stopping on this finite annulus gives probability at most \(2/3\) of returning to \(B\) before \(T\). The case \(L_j=1\) would win at the first outward step. Hence \(p_*\) may be taken to be \(1/8\).

The walk from the root eventually hits \(T\), as the interior is finite. At the start of each attempt, condition on the past, including previous failed attempts and its current \(B\)-vertex. The probability of winning **at \(v\)** is bounded by \(C p_*^{-1}\rho^{L_j}\) times the probability of winning at all. Sum over the disjoint winning attempts to obtain \(\mu_{r_j}(v)\le C p_*^{-1}\rho^{L_j}\). Since \(L_j\ge r_j/2\), this proves (1).

The [sharp conditional maximum-visit theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/benjamini-excursion-maximum-sphere-visits-sharp-law.md) still applies: its collision-probability conclusion along *some* infinitely many radii holds at the thin cuffs. It does not impose high-mass concentration on all intervening spheres.
