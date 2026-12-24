# Domain expansion can increase the polarization and circular-symmetrization gaps for harmonic measure

**Answer to Betsakos's Conjecture 3 (2001).** Both (4.10) for polarization and (4.11) for circular symmetrization are false. In fact, for every fixed $R>1$ there are two disjoint compact circular arcs $K\subset\{z:|z|<1\}$ such that
\[
 \omega(0,K,\mathbb D)-\omega(0,PK,\mathbb D)
 <
 \omega(0,K,\mathbb D_R)-\omega(0,PK,\mathbb D_R),
\]
and the same strict inequality holds with circular $S$ in place of $P$ for the very same $K$. The construction has $0\notin K\cup PK\cup SK$. The optional final paragraph addresses Steiner $S$ separately.

The primary source is D. Betsakos, [*Geometric theorems and problems for harmonic measure*](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-31/issue-3/Geometric-Theorems-and-Problems-for-Harmonic-Measure/10.1216/rmjm/1020171668.pdf#page=13), Rocky Mountain J. Math. 31 (2001), 773–790, printed p. 785. Its Conjecture 3 states the opposite inequality for compact $K\subset\mathbb D$, open $\mathbb D_R=\{|z|<R\}$ and $R>1$. The hitting convention is on [printed p. 774](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-31/issue-3/Geometric-Theorems-and-Problems-for-Harmonic-Measure/10.1216/rmjm/1020171668.pdf#page=2). Angular symmetrization of compact sets is (3.3) on [printed p. 779](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-31/issue-3/Geometric-Theorems-and-Problems-for-Harmonic-Measure/10.1216/rmjm/1020171668.pdf#page=7). Polarization about the real axis moves any unmatched member of a conjugate pair into the upper half-plane, preserving pairs with both members present; see also [Betsakos 1998, Definition 1.1](https://www.acadsci.fi/mathematica/Vol23/betsakos.pdf#page=1). The individual polarization/symmetrization inequalities and reflection method are classical; it is their proposed gap monotonicity across domain radii that fails here. Searches by the exact formulation and equation numbers found no earlier account of this counterexample.

## 1. Two arcs, one for each sign

For an angle interval or union $E$ write $[a,E]=\{ae^{i\theta}:\theta\in E\}$. Set $I=[\pi/6,\pi/3]$, $J=[\pi/3,\pi/2]$, and, for $3/4<a<1$,
\[
 K_a=[a,I]\cup[a,-J],\qquad L_a=[a,I\cup J].
\]
All these sets are compact. The two original arcs are disjoint. Their upper reflected images meet only at the common endpoint angle $\pi/3$. Thus $PK_a=L_a\cup\{ae^{-i\pi/3}\}$. A point is polar for planar Brownian motion, so that extra point has zero effect in any disk here. By (3.3), $SK_a$ is a rotated copy of $L_a$: the angular length of the only nonempty circular section is $|I|+|J|$. In particular both desired gaps are the same quantity
\[
 D_r(a)=\mathbb P_0(T_{K_a}<\tau_r)-\mathbb P_0(T_{L_a}<\tau_r)
\]
for $r\ge1$, with $\tau_r$ the first exit from the open radius-$r$ disk and $T_F$ the first hit of $F$.

## 2. The unit-disk gap tends to zero

For any of the closed angular sets $E=I\cup(-J)$ or $I\cup J$, Brownian paths almost surely furnish
\[
 {\bf1}_{\{T_{[a,E]}<\tau_1\}}\longrightarrow
 {\bf1}_{\{\arg B_{\tau_1}\in E\}}\quad (a\uparrow1).
\]
For the upper implication, along any sequence of hits with $a\to1$, compactness of the time interval $[0,\tau_1]$ supplies a limit time at distance one. This can only be $\tau_1$, and closedness gives the stated exit angle. For the lower implication, if the exit angle belongs to the interior of $E$, continuity keeps the path in that angular interior over some final time interval, and every sufficiently large radius $a<1$ is crossed during it. The finite set of angular endpoints has zero exit probability, since the exit angle from the disk at 0 is uniform. Thus both probabilities tend to $(|I|+|J|)/(2\pi)$, giving $D_1(a)\to0$.

## 3. The gap in any fixed larger disk stays positive

Write Brownian motion as $(X,Y)$, and condition on the entire folded path $(X,|Y|)$. Here is a direct justification that all signs needed below are fair independent coins under this conditioning. Put $s_0=0$, and recursively let $t_k$ be the first time after $s_{k-1}$ with $|Y|=1/8$, and $s_k$ the first zero after $t_k$. The times are finite stopping times. The sign of $Y$ is constant on $[t_k,s_k)$, and reflecting the whole stopped block $[s_{k-1},s_k]$ preserves Brownian law and the folded path, by the strong Markov property at both endpoint zeros and symmetry of the stopped process from the first endpoint. The independent $X$ is unchanged. Flipping any finite set of these blocks therefore proves the claimed conditional fair independence. All target arcs are at vertical distance greater than $1/8$ from the real axis; thus all folded visits fall in such blocks. Only finitely many blocks can reach $1/8$ before the a.s. finite $\tau_R$: otherwise path uniform continuity on $[0,\tau_R]$ would fail.

The common endpoint angle $\pi/3$ may be ignored in the folded path: hitting it there would require hitting one of two fixed planar points. Let $N$ count blocks in which the folded path visits at least one of the two upper arcs before $\tau_R$. If no block visits both, each visited block requires one prescribed sign for avoiding $K_a$ and one for avoiding $L_a$; both survival probabilities are $2^{-N}$. If some block visits both, avoiding $K_a$ is impossible, whereas the conditional survival for $L_a$ is still $2^{-N}$. The exit clock is folded-path measurable. In particular
\[
 D_R(a)=\mathbb E\!\left[2^{-N}\,
    {\bf1}_{\{\text{one marked block visits both upper arcs before }\tau_R\}}\right].
\tag{*}
\]

Fix $R>1$. Use a deterministic continuous piecewise smooth path from 0 that first goes radially to radius $1/2$ at the midpoint angle of $I$, then sweeps radially out to $(1+R)/2$, turns there to the midpoint angle of $J$, sweeps back to $1/2$ in that direction, and finally goes radially beyond $R$. Parameterize these pieces in finite positive times. For a sufficiently small fixed uniform tube about this path, every continuous path in the tube starts its visits only after the first segment, stays in the upper half-plane after that segment, crosses each of the radii $a\in(3/4,1)$ at an interior angle of each designated arc during the corresponding sweep, and does so before exiting $R$. The margins are positive: before the outward and return sweeps have ended the radius is at most $(1+R)/2<R$, after the first segment the vertical height is at least a strictly positive constant, and both crossing directions are in the interiors of $I,J$. For the first segment the radius remains below $3/4$. In particular all visits before $\tau_R$ belong to a single marked block. This tube has positive Brownian probability $p_R$ (by the uniform support of Brownian paths, or the Cameron–Martin formula for this piecewise smooth path and the positive probability of a small uniform ball). Its paths also satisfy the corresponding folded-path event. Formula (*) now gives $D_R(a)\ge p_R/2$ for every $a\in(3/4,1)$. Choosing $a<1$ sufficiently close to 1 completes both counterexamples.

**Neither direction of monotonicity holds.** For the fixed $K_a$ chosen above, both gaps vanish as $r\to\infty$: each of the nondegenerate arcs is eventually hit almost surely, by the recurrence argument in the final paragraph. Thus the same example has an increase from radius $1$ to $R$ and a decrease farther out.

**If $S$ is instead read as Steiner symmetrization.** The same inequality is false even with a single arc and $0\notin SK$. Fix $a=1/2$ and let $K_\delta$ be the portion of the upper radius-$a$ semicircle with real part in $[\delta,2\delta]$, where $0<\delta<a/2$. Each nonempty vertical slice consists of one point, so the compact Steiner convention (3.2) gives $SK_\delta=[\delta,2\delta]$. In $\mathbb D$ the first hit probability of $K_\delta$ tends to zero (the arcs contract to the polar point $ia$), whereas the probability of hitting $[\delta,2\delta]$ tends to one (scale by $\delta$ and use almost sure eventual hitting of $[1,2]$ by planar Brownian motion). Hence the unit-disk gap is negative for some fixed $\delta>0$. For this $\delta$, both nondegenerate arcs/segments are hit eventually almost surely by planar Brownian motion, so the larger-disk gap tends to zero as $R\to\infty$, violating (4.11). The usual eventual-hitting fact here only needs recurrence and a positive one-trial hitting chance in a bounded enclosing disk, uniform from a small starting disk by Harnack; the positive chance follows from a transverse tube as above. Repeated returns to the small disk and the strong Markov property finish the proof.
