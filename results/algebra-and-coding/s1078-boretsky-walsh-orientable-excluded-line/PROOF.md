# The excluded-line transition for orientable matroids

Proof draft, 18 December 2026. Let \(h_\ell(r)\) be the maximum size of a simple rank-\(r\) orientable matroid with no \(U_{2,\ell+2}\)-minor. The \(\ell=4\) case also strengthens [Walsh’s 2020 thesis, Conjecture 8.1.1, p. 113](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/505c0aec-e1a8-447b-9f2e-51a6e2f8cd14/content#page=120) on extremal real \(U_{2,6}\)-free matroids: the unique eventual maximizer is the unprojected order-two Dowling geometry, even in the orientable class. The exact function is the subject of [Boretsky–Walsh Problem 7.4](https://arxiv.org/html/2512.14939v2#S7.SS3).

**Theorem.** For \(\ell=3,4\) and all sufficiently large \(r\), \(h_\ell(r)=r^2\), with unique maximizer the rank-\(r\) order-two Dowling geometry. For each fixed \(\ell\ge5\), the excess \(h_\ell(r)-r^2\) has order \(r\). More explicitly, for \(r\ge2\),
\[
 h_\ell(r)\ge r^2+2\bigl(\lfloor(\ell-1)/2\rfloor-1\bigr)(r-1),
 \qquad h_\ell(r)\le r^2+O_\ell(r).
\]
Thus this gives the exact transition in the eventual optimality of the order-two Dowling geometry, not the optimal linear coefficient when \(\ell\ge5\) or all small ranks. For context the classical cases are \(h_1(r)=r\) and \(h_2(r)=\binom{r+1}{2}\): no triangle minor implies a simple free matroid; no four-point line minor implies binary, and an orientable binary matroid is regular by the nonorientability of \(F_7,F_7^*\) and Tutte's criterion, so the [Heller–Murty bound](https://www.math.ens.psl.eu/~benoist/refs/Oxley.pdf#page=585) applies.

## 1. The rank-three extension obstruction

Write \(B_s=DG(s,C_2)\) for the simple real matroid of the vectors \(e_i\) and \(e_i\pm e_j\) (one orientation of each pair of indices). We first show that **every simple same-rank one-point extension of \(B_3\) either has a \(U_{2,6}\)-minor or is nonorientable**.

Name the three axes \(A,B,C\) and the other six points
\[
 D=A+B,\quad E=A-B,\quad F=A+C,\quad G=A-C,\quad H=B+C,\quad I=B-C.
\]
The lines are the three coordinate four-point lines \(ABDE,ACFG,BCHI\), the four three-point lines \(DFI,DGH,EFH,EGI\), and the six two-point lines \(AH,AI,BF,BG,CD,CE\). This lists every pair once. If a new point \(P\) is on several old lines, those old lines must be pairwise disjoint in the old ground set: any common old point and \(P\) would otherwise force the two lines to coincide in the extension. Each old line of size \(s\) selected to contain \(P\) saves \(s-1\) lines through \(P\) relative to the all-two-point baseline of nine. If there is no \(U_{2,6}\)-minor, the contraction of \(P\) has at most five nonloop parallel classes, so the total savings is at least four.

A coordinate four-point line meets every other old line, so it cannot be selected (alone it saves three). Any two of the old three-point lines meet, and at most three of the two-point lines can be disjoint, because each contains one axis. It follows that at least one three-point and two two-point lines are selected. A signed permutation of the axes can take the selected triple to \(DFI\) and the axes of two selected two-point lines to \(A,B\): signed permutations act transitively on the plane equations with normal \((\pm1,\pm1,\pm1)\), and the stabilizer of each such plane permutes the coordinate axes arbitrarily after sign corrections. The selected two-point lines through \(A,B\) must then be \(AH,BG\), the only ones disjoint from \(DFI\). There may or may not also be \(CE\).

Delete \(C,D\). The eight points left have precisely the following three-point lines, grouped in two pencils and two cross matchings:
\[
 \{B,G,P\},\ \{E,F,H\},\qquad
 \{A,B,E\},\ \{A,G,F\},\ \{A,P,H\},\qquad
 \{I,B,H\},\ \{I,G,E\},\ \{I,P,F\}.
\]
There are no four-point lines on these eight points, and selecting \(CE\) does not affect this list because \(C\) is deleted. The list is the Mac Lane matroid: with \(c_0=A,c_1=I\), and ordered pencils \((a_1,a_2,a_3)=(B,G,P)\), \((b_1,b_2,b_3)=(E,F,H)\), the triples through \(c_0\) match directly, and those through \(c_1\) match by the cycle \((1\ 3\ 2)\). This is \(M(3,(1\ 3\ 2))\) in [Flórez–Forge, Theorem 5 and the following discussion](https://arxiv.org/pdf/2202.09621#page=5), which is nonorientable. Thus the extension is nonorientable as well.

The same obstruction holds for a nontrivial simple extension of \(B_s\) for any \(s\ge3\). Let \(J\) be the support of the fundamental circuit of \(P\) relative to the coordinate basis, with \(P\) itself omitted. Because the extension is simple and \(P\) is not a coloop, \(|J|\ge2\). If \(|J|\ge3\), choose three of its coordinates and contract the other basis elements. The standard \(B_3\) on those coordinates survives, and \(P\) still has the full three-element fundamental support on that basis, so is neither a loop nor parallel to an old point supported on at most two coordinates. If \(|J|=2\), choose those two coordinates and a third. Contracting the other basis elements preserves the ranks on the original two-coordinate flat containing \(P\), because the contracted set is independent over that flat. Thus \(P\) still is not parallel to a point on that coordinate line, and its two-element fundamental support rules out parallelism anywhere else in the retained \(B_3\). In either case restrict to \(B_3\) and \(P\) and apply the rank-three result.

## 2. Deducing the upper and unique extremizer

Use two established ingredients for orientability. [Bonin (2006), Theorem 4.8](https://cpb-us-e1.wpmucdn.com/blogs.gwu.edu/dist/3/152/files/2016/04/ExtendByCocircuitWeb-1jrgztv.pdf#page=7) proves that a rank-at-least-three Dowling geometry is orientable exactly for groups of size at most two (he applies the oriented Sylvester–Gallai theorem after removing the three joint points). This already answers the cyclic-Dowling orientability question asked in the paragraph following Boretsky–Walsh Problem 7.4. And [Geelen–Nelson–Walsh, Proposition 10.0.3](https://arxiv.org/pdf/2101.12000v2#page=98) finds a cyclic Reid restriction \(R(m)\), \(m\ge2\), in every \(LG^+(3,\Gamma)\) for \(\Gamma\ne1\). The case \(m=2\) is the Fano matroid; for \(m\ge3\) the nonorientability of the Reid cycles is due to McNulty, as credited and reproved via a nonorientable restriction in [Flórez–Forge (2007), Introduction and Theorem 5](https://arxiv.org/pdf/2202.09621#page=2).

For the minor-closed class of orientable matroids excluding \(U_{2,\ell+2}\), the two excluded structural alternatives in [Geelen–Nelson–Walsh, Theorem 8.5.1 in arXiv v2](https://arxiv.org/pdf/2101.12000v2#page=82) with \(n=k=t=3\) are all such nontrivial group lift geometries and Dowling geometries over groups of order at least three. Therefore the theorem gives \(h_\ell(r)\le2\binom r2+O_\ell(r)=r^2+O_\ell(r)\). The matching quadratic lower bound is \(B_r\), with no \(U_{2,5}\)-minor, also verified directly in §3. This leading coefficient is a consequence of the cited results, not the new extension obstruction.

For \(\ell=3,4\), the class also excludes \(U_{2,6}\), so §1 forbids all nontrivial extensions of \(B_3\). Extensions of \(DG(3,\Gamma)\) with \(|\Gamma|\ge3\) were already excluded by Bonin. Hence [Geelen–Nelson–Walsh, Theorem 9.3.1 in arXiv v2](https://arxiv.org/pdf/2101.12000v2#page=95), now with \(n=k=3,t=2\), gives the exact upper bound \(2\binom r2+r=r^2\) at sufficiently high rank, with equality only for a Dowling geometry. Its group has order two by the point count. At \(\ell=3\) the needed extension exclusion alternatively follows from their Proposition 10.0.2 at \(|\Gamma|=\ell-1=2\) and cyclic Reid nonorientability. At \(\ell=4\) the new rank-three extension obstruction is needed: the coordinate lines of \(B_3\) are not of the largest size allowed by the excluded line, so that proposition does not directly apply.

## 3. Explicit real witnesses above the transition

Put \(h=\lfloor(\ell-1)/2\rfloor\) and choose any \(h\) distinct positive real numbers \(J\) containing 1. On \(r\) coordinates indexed by \(0,1,\ldots,r-1\), add to \(B_r\) the columns
\[
 e_0\pm c e_i \qquad (i\ne0,\ c\in J\setminus\{1\}).
\]
All are projectively distinct, so the simple real matroid has rank \(r\) and \(r^2+2(h-1)(r-1)\) points.

To bound its rank-two minors it suffices to bound the number of nonloop parallel classes in every full rank-two quotient by contraction: if a rank-two restriction of a higher-rank quotient is under consideration, complete one of its bases to a basis of that quotient and contract the added elements, which are independent over the restriction and hence preserve its ranks. In such a full quotient write \(X_i\) for the image of \(e_i\). Contracting an axis imposes \(X_i=0\), contracting a standard pair column imposes \(X_i=\pm X_j\), and a contracted extra column imposes \(X_0=\pm cX_i\). In the graph of these pair constraints, the coordinate images in each connected component are multiples of one vector. A component is killed if an axis there is contracted or if a multiplicative cycle is inconsistent; otherwise it contributes one independent coordinate direction. This follows by solving each component along a spanning tree and then checking the remaining within-component constraints, with no relations between different components.

There are exactly two surviving components in a rank-two quotient. Each component not containing 0 has coordinate magnitudes 1 relative to a chosen component vector. In a surviving component containing 0, normalize by \(X_0\). Any simple constraint path from 0 uses at most one extra edge, as all extra edges are incident at 0. Hence each coordinate magnitude in that component is \(1/c\) for some \(c\in J\). If 0's component is killed, the quotient columns have only the axes and slopes \(\pm1\). If it survives, a standard column joining the two live components has a slope with absolute value in \(J\) relative to the ordered component axes with the 0-direction first; an extra column joining them has slope \(\pm c\) with \(c\in J\). Other columns give just an axis or zero. The rank-two quotient consequently has at most \(2+2h\le\ell+1\) nonzero projective directions. Taking \(h=1\) in the same argument proves the claimed line exclusion for the unextended \(B_r\). When \(\ell\ge5\), \(h\ge2\), so the added columns supply the positive linear excess in the theorem.
