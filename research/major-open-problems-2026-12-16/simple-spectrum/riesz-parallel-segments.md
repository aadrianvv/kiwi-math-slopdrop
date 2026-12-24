# Arbitrarily many parallel lines with one interval per supporting line

This addendum removes the bound of two lines per direction from [the convex-boundary proof](riesz-convex-polygon-boundary.md). It uses the same coefficient construction, including its ordering of the infinite choices. No new case of the collinear-fragment problem is implicit.

**Theorem.** Let $S$ be a finite union of segments in the plane such that on each supporting line the union of the segments carried by that line is an interval, modulo null endpoints. Then $L^2(S,ds)$ has an exponential Riesz basis. This covers polygons, including nonconvex ones, with no two separated edges on the same line. It does not require restrictions on the number of distinct parallel lines.

## 1. A nested reference system

Use §1 of the convex-boundary proof with the $r=r_D$ lines of each class ordered by nonincreasing lengths and the first $h=h_D$ intervals of length one in the chosen parameter. Use the same integer $N$ chosen large enough for every shorter interval, and set $S_{D,j}=\mathbb Z$ on all full intervals. We may arrange
\[
 S_{D,1}\supseteq\cdots\supseteq S_{D,r},\qquad
                   S_{D,j}\cap N\mathbb Z=\varnothing\quad(j>h).
\]
Indeed translate the shorter intervals to common left endpoint zero **for the choice of spectra only**; the spectra are unchanged upon translating back. For each folding layer $k=1,\dots,N-1$ the sets of multiplicity at least $k$ on $[0,1/N)$ are nested by interval length. After scaling, apply [Kozma–Nitzan, Corollary 2](https://arxiv.org/pdf/1210.6383#page=12) to choose nested integer spectra for these nested sets, repeating choices for equal sets and using the empty set at null layers. Scale frequencies back to $N\mathbb Z$ and add $k$. The folded Vandermonde inversion from the convex proof gives the desired scalar bases, and nesting is preserved on taking unions over $k$.

Take $\tau_{D,k}=(k-1)\epsilon$ with $\epsilon>0$ sufficiently small. All leading principal minors of $V_D=(e(\tau_{D,k}\alpha_j))_{j,k}$ are nonzero by the Vandermonde formula. Slope perturbations $\theta_{D,n}$ are common to all lines carrying that slope. For the unprotected reference system, a coefficient series $f_k$ uses the scalar frequencies of $S_{D,k}$ after the perturbation. Thus the first linear combination $\sum_k V_{1k}f_k$ uses only the first spectrum, so the first line output determines it as a scalar coefficient sequence with bounded extension to all intervals. Eliminate it from all later rows by subtracting $V_{j1}/V_{11}$ times its extension. Apply the same argument successively to the Schur complements, whose pivots are nonzero. This gives uniform bounded inversion on all actual intervals, with no nesting of their positions necessary.

Replace all $h$ columns at a protected $n\in N\mathbb Z$ by the $h$ full-interval unit-vector columns at that scalar frequency, zero on all other intervals. The full-interval scalar inverses extract the exact protected coordinates, since no other mode has that slope there. For a rigorous inverse, read those coordinates $w_n$ from the first $h$ lines, and put $z_n=V_{[1,h],[1,h]}^{-1}w_n$. Add to the shorter-line outputs the missing contributions of the original columns at the protected slopes with coefficients $z_n$. This is bounded by scalar Bessel. Now invert the unprotected reference system. At the protected indices, no column $k>h$ occurs, so the first $h$ line coefficients force exactly $z_n$ there. Replace those entries by $w_n$ in the final coefficient list. This proves bijectivity and uniform bounds, independent of the chosen protected set. It also proves the claimed scalar-coordinate extraction.

When all lines are parallel, introduce a dummy transverse line meeting them, and use the unperturbed reference system with no protected indices. Each reference mode then comes from an actual plane exponential: prescribe its scalar slopes \(n\) along the segment direction and \(\tau_{D,k}\) along the dummy line, then remove the common origin phase. The inversion above directly gives the theorem in this case.

## 2. An arbitrary number of full anchor lines

Use the windows, notation and principal columns of §2 of the convex proof. In this section $h=h_A$ refers to the **anchor** class, with full-interval origins $o_{A,j}$ and parameters $[b_j,b_j+1]$. Write $w_j=o_{A,j}-o_{A,1}$ for displacements; the first is zero. Choose a nonzero vector $v^\perp$ orthogonal to $v_A$, put $\nu_j=v^\perp\cdot w_j$, and set
\[
             g(t)=(e(t\nu_j))_{j=1}^h .
\]
The $\nu_j$ are distinct, since these are distinct parallel lines. For the vector $u_0$ with $u_0\cdot v_A=1$ and $u_0\cdot v_D=0$, set
\[
           \gamma_j=u_0\cdot w_j+b_j,
             \qquad b_*=(e(q\gamma_j))_{j=1}^h,\qquad q=1/2.
\]

Choose $h-1$ real parameters $t_1,\ldots,t_{h-1}$ such that their vectors $g(t_s)$ span a hyperplane containing neither $g(0)$ nor $b_*$. Starting from zero span, at each step avoid the two proper subspaces obtained by adjoining either of these vectors to the current span. This is possible since $t\mapsto g(t)$ is analytic and spans $\mathbb C^h$ by independence of distinct characters: a nonzero linear functional vanishing on a given proper subspace cannot annihilate the curve identically, and its zeros are isolated. For $h=1$ the empty span already works. Thus
\[
          J=(g(0),g(t_1),\ldots,g(t_{h-1}))
\]
is invertible and the first entry of $J^{-1}b_*$ is nonzero.

For each principal frequency $\xi_n$ of (2) with $n\in F$, include $h-1$ helpers $\xi_n+t'_{n,s}v^\perp$ with $g(t'_{n,s})$ arbitrarily close to $g(t_s)$. This is possible with the $t'_{n,s}$ arbitrarily large, using simultaneous integer returns for the phases $\nu_j$, so the separation and weak-decay conditions on all non-$A$ lines can still be imposed individually. With $J_n$ the corresponding perturbed matrix, enforce uniformly bounded inverses and as close an approximation to $J$ as needed.

Write $\sigma_{j,n}=e(\xi_n\cdot w_j)$, including $n=q$. Divide the local protected output at index $M+n$ on line $j$ by $\sigma_{j,n}$. The principal coefficient $z_n$ and its $h-1$ helper coefficients now have matrix $J_n$. The $q$ column with coefficient $y$ adds the vector
\[
 C_n(M)y,\qquad
     C_n(M)_j=e((q-n)u_0\cdot w_j)c_{j,n}(M)
\]
in the notation of (3) of the convex proof. Consequently $z_n=(Rw)_n-B_n(M)y$ where $w$ denotes prescribed protected data after restoring the phases, and
\[
                 B_n(M)=(J_n^{-1}C_n(M))_1 .
\]
The sum over $n\in F$ of $\|C_n(M)\|^2$ is bounded independently of $F$ by the finitely many uniform scalar inverses. Therefore the entire data-to-columns map has the same bounds as in §2, including the small $u$-only norm once $y=u/G$.

For the gain argument first use the ideal matrices $J$ and let $M$ go to infinity for fixed $F$. The limiting vectors have entries
\[
         C_{n,j}=\frac{e(q)-1}{2\pi i(q-n)}e((q-n)\gamma_j).
\]
On relatively dense positive multiples of $N$ with all $e(n\gamma_j)$ and all target phases $e(n\alpha_i)$ near one, $n(J^{-1}C_n)_1e(n\alpha_i)$ is arbitrarily close for large $n$ to the common nonzero number
\[
        -\frac{e(q)-1}{2\pi i}\,(J^{-1}b_*)_1 .
\]
Choose these returns, the finite $F$ and the gain $G$ exactly as for (5), leaving a strict tolerance margin. Then demand sufficiently late windows and sufficiently close $J_n$ to preserve (5), possible by finite-dimensional continuity with $F$ fixed. This step replaces the two-line choice of $\zeta$.

## 3. Assembly

For each ordinary index the group now has $1+|F|+(h_A-1)|F|=1+h_A|F|$ columns and exactly one ordinary and $h_A|F|$ protected data. All helper outputs on their own class's **full** intervals lie in protected scalar slopes. On shorter lines of that class they need not vanish, but those lines have no protected coordinates. Their combined contribution there has bounded synthesis: their scalar slopes are $M+\tau+n$ with multiplicity at most $h_A-1$ and are separated across the distinct protected indices by the fixed small perturbation bound. Hence the ordinary-output estimate there is $O(1/L)$ for $u$-only input and bounded for $w$ input. The same observation applies to the original principal columns evaluated on the shorter anchor lines, already included in the nonprincipal estimate.

Run §4 of the convex proof with multiplicity bounds $r_D$ instead of two. Lines in a principal class with scalar protected indices other than the current group give exactly zero protected interactions, and all other such interactions are made small in Hilbert–Schmidt norm by the two-direction weak-decay choice. For the ordinary target contribution in (6) the componentwise errors cost at most $C\eta$ by the scalar Bessel bound with finite multiplicity. The ordinary operator for $u$ has error $\le C(\eta+1/L)$, the cross-map from $w$ to ordinary has a finite bound after $F$ is fixed, and the remaining error into protected coordinates can be forced arbitrarily small afterwards. Neither the number of lines nor their separations change during this procedure. The same block perturbation proves bounded invertibility and the theorem.

## 4. Higher ambient dimensions

The theorem also holds for finite unions of segments in \(\mathbb R^d\), \(d\ge 2\), under the same one-interval-per-supporting-line hypothesis. Choose a generic linear map to the plane that does not collapse any segment, keeps initially nonparallel directions nonparallel, and keeps distinct parallel supporting lines distinct. These exclude finitely many proper algebraic conditions. On the union it is injective outside finitely many intersection points, and arclength on each segment changes by a positive constant. Pull back the planar exponential frequencies by the transpose of this map. The finitely many positive arclength factors give an equivalent norm, which preserves the Riesz basis property.
