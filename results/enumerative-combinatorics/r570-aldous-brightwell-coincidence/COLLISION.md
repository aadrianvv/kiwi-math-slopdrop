# Collision probabilities for random two-dimensional orders

Research manuscript. This answers **Subproblem 4**, not the maximum-size limit conjecture, in [Aldous–Brightwell's May 2001 notes, §0.5](https://www.stat.berkeley.edu/~aldous/Research/OP/substructures_posets.pdf#page=5). Two independent labelled two-dimensional orders on \([m]\) are each formed by intersecting two independent uniform total orders. Their exact collision probability \(p_m\) satisfies
\[
 p_m=\frac{3e}{(m!)^2}\left(1+\frac5m+\frac{47}{m(m-1)}
                         +O(m^{-3})\right).
 \tag{1}
\]
In particular their proposed exponential factor is \(\beta=1\). The proof supplies all factorial orders and evaluates fixed-palette transitive colorings more generally.

**Prior scope.** [Dewji–Dimitrov–McCabe–Roth–Wehlau–Wilson, arXiv:1110.5880 v2, Theorem 1.10 and §6](https://arxiv.org/pdf/1110.5880#page=5), published in 2017, give the recursive classification of decompositions of type-A positive roots into inversion sets, and enumerate related finite cases, especially triples (see [printed p.28](https://arxiv.org/pdf/1110.5880#page=28)). [Dimitrov–Gigliotti–Ossip–Paquette–Wehlau, Theorem 9.1](https://arxiv.org/pdf/2310.16767#page=37) generalize that classification to quotient root systems. [Berenstein–Greenstein–Li, arXiv:2602.02342 v2, §3.3 and Table 1](https://arxiv.org/pdf/2602.02342#page=38) give the equivalent exact finite sequence \(3,15,99,771,6693,\ldots\) for three colors and analogous finite values for four, in the transitive-coloring language. [Adin et al. 2025](https://pages.uoregon.edu/arkadiy/transitive.gallai.complete.graphs.pdf) study the same coloring notion and principally different enumerative regimes, including maximal palettes. We do not claim that the underlying combinatorial objects, structural classification or finite coefficients are new. The claims are their fixed-palette factorial asymptotics, the collision application, and the consequent rigorous upper bound independently proposed in the 2001 notes conditional on \(\beta=1\). The exact maximal-coincidence limit remains open in this draft.

## 1. Color the balanced quadruples

Reversing the two orders in the second realization transforms equality of the two intersections into the condition that each pair is oriented each way in exactly two of the four total orders. By relabeling, the first order may be fixed as the natural order. For \(i<j\), color \(ij\) by the unique one of the remaining three orders which agrees with the first at this pair. The three remaining orders are uniquely determined by these colors.

More generally use \(q\) named colors available, not necessarily all used. A coloring \(c\) of pairs \(ij,\ i<j\), is called transitive if
\[
                   c(i,k)\in\{c(i,j),c(j,k)\}\qquad(i<j<k).
 \tag{2}
\]
Indeed for the order corresponding to any color \(a\), positive comparisons relative to the natural order occur exactly at the \(a\)-edges, and the rest are negative. For a triple \(i<j<k\), its two possible directed cycles amount to either two short edges of color \(a\) but long color not \(a\), or two short edges not of color \(a\) but long color \(a\). Prohibiting all of these is exactly (2). Equivalently the color classes partition all pairs into permutation inversion sets (reverse the respective total orders if using the above agreeing comparisons). Let \(a_m(q)\) count these colorings. Then
\[
                      p_m=\frac{a_m(3)}{(m!)^3}.
 \tag{3}
\]
This includes the antichain case and the empty color classes, which cannot be dropped at factorial scale.

## 2. Exact generating series

Let \(F(x)=\sum_{m\ge1}m!x^m\), \(B=F^{\langle-1\rangle}\) its *compositional* inverse, and \(S(x)=\sum_{m\ge4}s_m x^m\) the series of simple permutations (no proper common interval of size at least two). The standard [Albert–Atkinson–Klazar substitution identity](https://arxiv.org/pdf/math/0304213) is
\[
                       B(x)=x-\frac{2x^2}{1+x}-S(x).
 \tag{4}
\]
Write \(A_q(x)=\sum_{m\ge1}a_m(q)x^m\) and \(C_q=\binom q2\). Then
\[
 \begin{split}
 A_q(x)&=x+q\,\frac{A_q(x)^2}{1+A_q(x)}+C_q S(A_q(x)),\\
 A_q&=J_q^{\langle-1\rangle},\qquad
 J_q(x)=C_q B(x)+(1-C_q)x+(2C_q-q)\frac{x^2}{1+x}.
 \end{split}
 \tag{5}
\]
Here the first formula can be read off from the known canonical classification in [Dewji et al., Theorem 1.10](https://arxiv.org/pdf/1110.5880#page=5) specialized to labelled color classes. We give a direct derivation to explain why the children are not restricted to the two colors at their parent and why the multiplicative factor is \(C_q\), not \(2C_q\).

Call a set of vertices a module if every outside vertex sees one color on the whole set (this color may depend on the outside vertex). If deleting every edge of one color \(a\) disconnects the graph, its connected components are intervals of the natural order: any non-\(a\) edge crossing \(j\) puts \(j\) in the same component as one endpoint, by (2). For vertices between the extremities of a component, a path from one extremity to the other contains such a crossing edge, unless the vertex is already on the path. Outside the components all edges are \(a\), and no other color has this disconnecting property since its deletion leaves all cross-component edges. In particular the components are ordered interval modules, each with no decomposition of the same top color. Conversely a sequence of at least two such components with all cross edges of color \(a\) has that canonical top decomposition.

Otherwise take the maximal proper interval modules. The union of two intersecting modules is a module, because any vertex outside both sees the same color to both via their intersection. If two maximal proper interval modules intersect, their union is therefore the whole set. Their intersection and their two set differences are nonempty, and all edges between any distinct of these three parts necessarily share one color: in each triple with one vertex per part the two module constraints identify all three edge colors, and the triple can vary one coordinate at a time. This would disconnect the graph after deleting that color, contrary to the case assumption. Hence maximal intervals partition the vertices. Their quotient has no nontrivial proper interval module (lift it to a union of consecutive blocks), and is not monochromatic.

In fact such a quotient has no nontrivial module at all. The interval hull of any module \(M\) is again a module. To see this for an external vertex \(w<\min M\) and an interior gap vertex \(\min M<y<\max M\), put \(d=c(y,\min M)=c(y,\max M)\), using unordered pairs for the color notation, and \(b=c(w,\min M)=c(w,\max M)\). The two triples with \(w,y\) and either extremity force \(c(w,y)=b\): it is either \(b\) or \(d\), and if \(d\ne b\) the triple with the right extremity eliminates \(d\). The right-external case is the order reversal. Thus if a proper nontrivial module has hull strictly smaller than the whole quotient, its hull would be a nontrivial proper interval module. If its hull is the whole quotient, it contains both endpoints. For any gap vertex \(y\notin M\), transitivity forces its common color to \(M\) to be the color of the full outer edge. Then deleting that color disconnects \(M\) from its nonempty complement; a nontrivial component would be a forbidden interval module, and if all components are singletons the quotient is monochromatic. This proves the claim.

The quotient has no rainbow triangle by (2), so [Gallai's partition theorem](https://pages.uoregon.edu/arkadiy/transitive.gallai.complete.graphs.pdf#page=5) gives at most two colors on its edges: a two-color quotient partition of an edge-colored complete graph with no rainbow triangle has module blocks, and here all must be singletons. As it is not monochromatic it uses exactly two. Fix their unordered color pair and name one color as the inversion color. Condition (2) is equivalent to the inversion set of a unique permutation on the quotient, and its proper interval modules are exactly the common intervals of that permutation. Thus it is simple, and has size at least four. The count is \(s_m\) for this fixed color pair, including both choices of inversion sets automatically. Conversely, inflation of such a simple quotient by arbitrary transitive blocks preserves (2). Deleting any one color leaves a connected graph on the quotient (a component would be a module, and singletons only would force a monochromatic quotient); this lifts to connectedness of the inflated graph. Each inflation block is a proper interval module. If any maximal proper interval module joins more than one whole inflation block, it projects to a proper interval module of the simple quotient. Since the maximal modules partition and each inflation block lies in one of them, this is impossible. Hence the decomposition is canonical.

If \(D\) is the generating series for any specified monochromatic top color, the first case above says \(D=(A_q-D)^2/(1-(A_q-D))\). Thus \(D=A_q^2/(1+A_q)\). The second case contributes \(C_q S(A_q)\), with no restrictions on internal palettes in its children. This proves (5) using (4). All computations are formal series, not convergence assertions.

## 3. Factorial asymptotics, including all corrections

Use [Borinsky, Theorem 35, equations (25)–(26)](https://arxiv.org/pdf/1603.01236#page=13) for the ring of series whose coefficients have full descending-factorial expansions in \((m-j)!\). Write \(\mathscr D\) for \(\mathcal A^1_1\) in his notation. This maps such a series to the formal series of its factorial expansion coefficients. It kills convergent series, \(\mathscr D F=1\), and for any \(g(0)=0,\ g'(0)=1\) in the ring the inverse rule is
\[
 \mathscr D(g^{\langle-1\rangle})(x)=
 -(g^{\langle-1\rangle})'(x)\,\frac{x}{g^{\langle-1\rangle}(x)}
       \exp\left(\frac1x-\frac1{g^{\langle-1\rangle}(x)}\right)
       (\mathscr Dg)(g^{\langle-1\rangle}(x)).
 \tag{6}
\]
Closure under composition and inversion justifies all uses on \(B,J_q,A_q\). Apply (6) first to \(F\) and then to \(J_q\). The only term of \(J_q\) with nonzero asymptotic derivative is \(C_q B\). Set \(U_q=B\circ A_q\). Formula (6) twice telescopes, giving the explicit full expansion generator
\[
    \mathscr D A_q(x)=
     C_q U_q'(x)\frac{x}{U_q(x)}
          \exp\left(\frac1x-\frac1{U_q(x)}\right).
 \tag{7}
\]
For each fixed \(q\ge2\), \(A_q=x+qx^2+O(x^3)\) and \(B=x-2x^2+O(x^3)\), so \(U_q=x+(q-2)x^2+O(x^3)\). Hence
\[
                    a_m(q)\sim \binom q2 e^{q-2}\,m!.
 \tag{8}
\]
In fact \([x^j]\mathscr D A_q\) is the coefficient of \((m-j)!\) in the full expansion with the error bounds of Borinsky's definition. No uniformity in a growing \(q\) is asserted. At \(q=1\) trivially \(a_m(1)=1\).

At \(q=3\), \(J_3=x-3x^2+3x^3-9x^4+O(x^5)\), so \(A_3=x+3x^2+15x^3+99x^4+O(x^5)\) and \(U_3=x+x^2+5x^3+35x^4+O(x^5)\). Formula (7) becomes \(3e(1+5x+47x^2+O(x^3))\) since \(U_3'x/U_3=1+x+9x^2+O(x^3)\) and \(x^{-1}-U_3^{-1}\) (here ordinary reciprocal) is \(1+4x+26x^2+O(x^3)\). Equations (3) and (7) now give (1) and all further orders.

Independent finite sanity check of the normalization: at \(m=1,2,3,4,5,6\), enumeration of all pairs of rank orders by their labelled intersection and summing the squared bin cardinalities gives respectively \(1,6,90,2376,92520,4818960\) balanced quadruples. Dividing by \(m!\) gives \(1,3,15,99,771,6693\), also the first coefficients of (5) at \(q=3\) and matching the earlier three-color table.

## 4. Consequence for maximum coincidence, not an exact limit

Write \(X_n\) for maximum coincidence on \(n\) labels. For integers \(m\le k\le n\), counting all \(m\)-subsets of any witnessing \(k\)-subset gives
\[
       \Pr(X_n\ge k)\le \frac{\binom nm\,p_m}{\binom km}.
 \tag{9}
\]
This is the moment comparison proposed in the 2001 notes. Set \(k\sim c n^{1/3}\) and \(m\sim r k\) with \(0<r<1\). Stirling and (1) give the logarithmic upper bound, divided by \(k\),
\[
        -3r\log c-2r\log r+(1-r)\log(1-r)+3r+o(1).
\]
It is negative for a choice of \(r\) if
\[
 c>c_*=\min_{0<r\le1}\exp\left(1-\frac23\log r+
                            \frac{1-r}{3r}\log(1-r)\right).
\]
The unique minimizer \(r_*\in(0,1)\) is the positive solution of \(-\log(1-r_*)=3r_*\). Thus \(c_*=\exp(r_*)r_*^{-2/3}=2.668162\ldots\). For each fixed \(c>c_*\), (9) yields \(\Pr(X_n\ge c n^{1/3})\le e^{-\Omega_c(n^{1/3})}\), and \(X_n\le n\) gives \(\limsup_n n^{-1/3}\mathbb EX_n\le c_*\). Aldous–Brightwell gave the value approximately \(2.67\) conditionally on \(\beta=1\); the upper bound is now unconditional. It does not settle the limiting constant in Conjecture 1.

## Reviewed companion from the December campaign

Cold proof PASS: bounded priority predecessor path factorial tail, fresh line-tree limit including two typical roots by adaptive strip exploration, self-consistent one-dimensional RSA empty-interval equation with linear and nonlinear Gronwall uniqueness, deterministic length budget controls entire time tail. Exact L² limiting greedy count and explicit lower bound 0.809113, distinct from optimum. Aldous–Brightwell 2001 §0.3 used union-bound ODE; modern generic greedy MIS/local-limit results and classical variable-length RSA are related, not same process. No exact earlier kinetic law located. See [aldous-brightwell-greedy-coincidence-exact-rsa](supporting/aldous-brightwell-greedy-coincidence-exact-rsa.md).

## Reviewed companion from the December campaign

Cold proof PASS: descending adjacency factorial moments and inclusion-exclusion yield O(1/n) total variation for unconditioned R, exact Gallai root orientation weights yield prime/skew mixture 2/3:1/3 conditional collision with Poisson inflation counts and uniform realization kernels. R570 DOUBLETONS already gives asymptotic colored q-palettes but this refines to explicit four-order sampler and O(1/n), with distinct unconditioned law and skew-root phenomenon in inversion-graph normalization. No exact earlier law located. See [aldous-brightwell-collision-conditioned-realizer-law](supporting/aldous-brightwell-collision-conditioned-realizer-law.md); [aldous-brightwell-exact-poset-coincidence-probability](supporting/aldous-brightwell-exact-poset-coincidence-probability.md).
