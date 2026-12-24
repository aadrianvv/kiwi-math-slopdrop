# The largest zero square of a two-parameter random walk eventually stops growing

**Research draft, 19 December 2026.** [Khoshnevisan–Révész, *Zeros of a two-parameter random walk*, 2010, in *Dependence in Probability, Analysis, and Number Theory*, pp. 265–278](https://www.math.utah.edu/~davar/publications.html), ask in [§4, Question 1, final author PDF p. 16](https://www.math.utah.edu/~davar/PPT/ZERO2PARWALK/Version8.pdf#page=16) for the asymptotic size of the largest square in \([0,N]^2\) on which all the even lattice sites are zeros. Here “even” means that the **product** of the two coordinates is even. The largest cardinality almost surely eventually equals a finite nonconstant random variable. Its exponential tail has an exact rate. The conclusion holds for either axis-parallel lattice squares or arbitrary Euclidean square positions and orientations; the limiting random variables need not agree under different conventions.

## 1. Statement

Let \((X_{i,j})_{i,j\ge1}\) be independent symmetric signs, let \(S(i,j)=\sum_{u=1}^{i}\sum_{v=1}^{j}X_{u,v}\) for nonnegative integers \(i,j\) (in particular \(S=0\) on the axes), and call a square \(Q\subset[0,\infty)^2\) good if \(S(i,j)=0\) for every \((i,j)\in Q\cap\mathbb Z^2\) with \(ij\) even. Let \(K_N\) be the largest \(\#(Q\cap\mathbb Z^2)\) over the good squares contained in \([0,N]^2\). For any of the stated conventions, as \(N\to\infty\) through even integers,
\[
  K_N=K_\infty\quad\text{for all sufficiently large \(N\) a.s.},
  \qquad
  \log\Pr(K_\infty\ge t)
      =-\frac{\log 8}{4}\,t+O(\sqrt t)\qquad(t\to\infty).
 \tag{1}
\]
In particular the limit is unbounded in distribution but finite almost surely. This concerns squares filled with even-site zeros, not the original paper's separate asymptotics for the total or diagonal numbers of zeros.

## 2. Interior checkerboards

Consider any tile \([2r,2r+2]\times[2s,2s+2]\) of the standard even-corner square tiling in the quadrant. If it is entirely inside a good square, all its nine lattice sites except the center have zero partial sum. The double finite difference \(X_{i,j}=S(i,j)-S(i-1,j)-S(i,j-1)+S(i-1,j-1)\) then forces its four increments to be
\[
                       \begin{pmatrix}q&-q\\-q&q\end{pmatrix},
                  \qquad q=S(2r+1,2s+1)\in\{-1,+1\}.
 \tag{2}
\]
The two possible increment configurations have total probability \(1/8\). The increment sets of distinct tiles are disjoint (each tile uses the two **upper** indices in each coordinate), even for tiles sharing a geometric boundary. Only fully contained tiles are used in this argument.

For the origin square \([0,2m]^2\), the converse holds: if every one of its \(m^2\) tiles is a checkerboard, any partial-sum rectangle for which an endpoint coordinate is even has sum zero by grouping increments in consecutive pairs in that coordinate. Thus the origin square is good with probability \(8^{-m^2}\), and contains \((2m+1)^2\) lattice points. This proves an exponential lower tail in (1), with the asserted \(O(\sqrt t)\) slack, by taking the smallest integer \(m\) such that \((2m+1)^2\ge t\).

## 3. A summable bound over all translations and orientations

For a fixed large real \(L\), the existence of a good square of side at least \(L\) in the quadrant implies the existence of a good square of side \(L\) there (take the concentric smaller square). Round its center to the nearest even lattice point \((a,b)\), changing the center by at most \(\sqrt2\); the rounded point is nonnegative. Round its angle (modulo \(\pi/2\)) to a deterministic mesh of spacing at most \(1/L\) and cardinality \(O(L)\). The resulting candidate square, with this rounded center and angle and side \(L-10\), is contained in the original square: in the original coordinate axes the change from rotation is at most \((L/\sqrt2)/L\), the center displacement at most \(\sqrt2\), and the half-side shrink is five. It is consequently good and in the quadrant. We can union over all even lattice centers \((a,b)\in[0,\infty)^2\) and the finite angle mesh, discarding candidate squares not in the quadrant.

For each such candidate, the fixed axis-parallel patch \([a,a+4]\times[b,b+4]\) lies entirely in it for large \(L\), since the candidate contains the disk of radius \((L-10)/2\) centered at \((a,b)\). Along the patch edges with first coordinate \(a\) or second coordinate \(b\), every lattice site is even. Taking the consecutive partial-sum differences on these two edges forces the eight equations
\[
   \sum_{i=1}^{a} X_{i,b+v}=0\quad(1\le v\le4),\qquad
   \sum_{j=1}^{b} X_{a+u,j}=0\quad(1\le u\le4).
 \tag{3}
\]
The underlying eight sums are independent, since within a family they use distinct rows or columns and the two families use disjoint strips. No condition on the common partial sum \(S(a,b)\) is used. If \(p_m\) is the probability that a sum of \(m\) signs is zero, with \(p_0=1\), this patch-difference event has probability \(p_a^4p_b^4\le C(1+a)^{-2}(1+b)^{-2}\), by the binomial bound. This is summable in both coordinates, including when a coordinate is zero.

There are at least \((L-10)^2/4-C L\) fully contained even-corner tiles in the candidate. For instance, the union of such tiles covers the square except for its inward boundary band of thickness \(2\sqrt2\), since this is the diameter of a tile. Omit from the checkerboard test every tile whose increment set meets one of the strips in (3). There are \(O(L)\) such tiles: the relevant fixed four columns and four rows meet only \(O(L)\) tiles in a square of side \(L-10\), independently of the orientation. Hence at least \(L^2/4-C'L\) checkerboards remain, independent of (3) and of each other. For each candidate,
\[
  \Pr(Q\text{ good})\ \le\
      C(1+a)^{-2}(1+b)^{-2}\,8^{-L^2/4+C'L}.
\]
Summing over the infinite even-center lattice and the \(O(L)\) choices of angle proves
\[
 \Pr(\text{a good quadrant square has side at least \(L\)})
       \le C L\,8^{-L^2/4+C'L}.                       \tag{4}
\]
The same bound for axis-parallel lattice squares follows by inclusion. In particular there is almost surely a finite supremum of good side lengths over the entire quadrant.

Uniformly in orientation and placement, a Euclidean square of side \(s\) has at most \(s^2+C_2(s+1)\) lattice points: tile by translated unit squares centered at the lattice sites and compare their union with the original square plus a fixed-width exterior boundary strip. Thus a square with at least \(t\) lattice points must have side at least \(\sqrt t-C_3\) for large \(t\). Apply (4) at that side length for the upper tail in (1). Finally \(K_N\) is a nondecreasing integer sequence in the even \(N\) with almost surely finite supremum; it must eventually equal that supremum. Every finite quadrant square lies in some such box. The maximizing counts are measurable even for real geometric positions, since the finite lattice subsets that can occur as square intersections form a countable deterministic family. This completes the answer.
