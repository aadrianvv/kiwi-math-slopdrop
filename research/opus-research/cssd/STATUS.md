# Conjecture D of Codenotti–Santos–Schymura: status

*AI-generated research draft. It has not been peer reviewed. Computer-assisted steps are listed
with the scripts that reproduce them.*

## Source question

G. Codenotti, F. Santos, M. Schymura, *The covering radius and a discrete surface area for
non-hollow simplices*, [arXiv:1903.02866](https://arxiv.org/abs/1903.02866),
Discrete Comput. Geom. 67 (2022) 65–111. **Conjecture D** (introduction):

> Let $k,d\in\mathbb N$. For every lattice $d$-polytope $P$ with $k$ interior lattice points,
> $\mu(P)\le \frac{d-1}{2}+\frac1{k+1}$. Equality holds for $k=1$ iff $P$ is obtained by direct
> sums and/or translations of simplices $S(\mathbf 1_l)$, and for $k\ge2$ iff $P$ is obtained by direct
> sums and/or translations of the segment $[0,k+1]$ and simplices $S(\mathbf 1_l)$.

Here $\mu(P)=\min\{t\ge0: tP+\mathbb Z^d=\mathbb R^d\}$. The paper proves the conjecture for $d=2$
(its Theorem 6.3 together with Conjecture A in the plane).

## Verdict: PARTIAL (not solved)

**Proved here (computer-assisted):**

* **Theorem A.** Every lattice 3-polytope with **at least two** interior lattice points has
  $\mu(P)\le 4/3$. In particular the numerical inequality of Conjecture D holds for $d=3$, $k=2$.
  This covers all lattice 3-polytopes with two interior points, not only simplices.

**Proved here (by hand, every dimension):**

* **Theorem B (reduction).** Suppose Conjecture D holds in dimension $d-1$ for all numbers of
  interior points $\ge k$. Let $P$ be a lattice $d$-polytope with $k$ interior lattice points.
  If some primitive $u$ has chord length $w_u(P)\ge2$ and the projection along $u$ has at least
  $k$ interior lattice points, then $\mu(P)\le\frac{d-1}2+\frac1{k+1}$.
  All the conjectured equality cases satisfy this hypothesis.
* **Corollary C.** For $k=2$, given the bound in dimension $d-1$, the bound in dimension $d$ reduces to
  two explicit families (described in §5). Both are finite up to unimodular equivalence.

**Not claimed:** the inequality for $d\ge4$ (any $k\ge2$), or for $d=3$ with $k\ge3$; any part of the
equality characterisation. (The earlier repo drafts already refute the proposed equality
characterisation for every $k$ in dimension $\ge5$.) Remark: the statement says
"$k\in\mathbb N$ nonnegative", but $k=0$ is false as written: the unimodular $d$-simplex has
$\mu=d>\frac{d+1}2$ for $d\ge2$. So the conjecture must be read with $k\ge1$. The case $k=1$ is
Conjecture A, whose inequality was proved earlier (see the references in the earlier repo drafts).

**Literature check (Dec 2026):** web searches found no proof or disproof of Conjecture D beyond the
plane. Later papers on covering minima (arXiv:2601.15173, arXiv:2606.14442) do not settle it.

(Sections follow; see below.)

## 1. Notation and two basic tools

Lattice $\mathbb Z^d$; a lattice polytope has vertices in $\mathbb Z^d$. For a primitive
$u\in\mathbb Z^d$ let $\pi_u:\mathbb R^d\to\mathbb R^d/\mathbb Ru$ be the quotient map. Its image lattice
$\pi_u\mathbb Z^d$ is a lattice of rank $d-1$, and $\pi_uP$ is a lattice polytope for it.
The **chord length** of $P$ in direction $u$ is
$$w_u(P)=\max\{t\ge0:\ tu\in P-P\},$$
the length of the longest segment in $P$ parallel to $u$, measured in units of $u$.
$k(P)$ denotes the number of interior lattice points.

**Lemma 1 (projection).** For every convex body $P$ and primitive $u$,
$\mu(P)\le\mu(\pi_uP)+1/w_u(P)$, where $\mu(\pi_uP)$ is taken with respect to $\pi_u\mathbb Z^d$.

*Proof.* Translate $P$ so that it contains $K=[0,w]u$ with $w=w_u(P)$. Let $s>\mu(\pi_uP)$ and
$s'>1/w$. Given $x\in\mathbb R^d$ there are $z\in\mathbb Z^d$ and $y\in sP$ with
$\pi_u(x-z-y)=0$, i.e. $x-z-y=ru$ for some real $r$. Choose $m\in\mathbb Z$ with
$r-m\in[0,1)\subseteq[0,s'w]$. Then $x-z-mu=y+(r-m)u\in sP+s'K\subseteq(s+s')P$. Hence
$\mu(P)\le s+s'$. $\square$

(This is the standard projection inequality; cf. CSS Lemma "projection", and §1 of the earlier draft
`research/css-weighted-simplex-covering/COLLINEAR.md`.)

**Lemma 2.** $\pi_u$ maps interior lattice points of $P$ to interior lattice points of $\pi_uP$.
Two interior lattice points have the same image iff their difference is parallel to $u$.
*Proof.* $\pi_u$ is open and maps $\mathbb Z^d$ into $\pi_u\mathbb Z^d$; its kernel is $\mathbb Ru$. $\square$

**Known inputs.**
(K1) Conjecture A in the plane (CSS): every lattice polygon with an interior lattice point has
$\mu\le1$.
(K2) CSS Theorem 6.3: a lattice polygon with $k'\ge2$ interior lattice points has
$\mu\le\frac12+\frac1{k'+1}$.
(K3) Classical: up to unimodular equivalence there are exactly 16 lattice polygons with exactly one
interior lattice point (the reflexive polygons; e.g. Rabinowitz 1989, Poonen–Rodriguez-Villegas 2000).
(K4) Blanco–Santos: complete lists of lattice 3-polytopes of width $>1$ with $n\le 11$ lattice points
(M. Blanco, F. Santos, *Enumeration of lattice 3-polytopes by their number of lattice points*,
Discrete Comput. Geom. 60 (2018); data at <https://personales.unican.es/santosf/3polytopes/>).
A lattice polytope with an interior lattice point has width $\ge2$, so it appears in these lists
when it has at most 11 lattice points.

## 2. Theorem B (reduction to "tight" polytopes)

**Theorem B.** Let $d\ge2$, $k\ge1$, and assume
$\mu(Q)\le\frac{d-2}2+\frac1{k'+1}$ for every lattice $(d-1)$-polytope $Q$ with $k'\ge k$ interior
lattice points. Let $P$ be a lattice $d$-polytope with $k(P)=k$. If there is a primitive $u$ with
$w_u(P)\ge2$ and $k(\pi_uP)\ge k$, then $\mu(P)\le\frac{d-1}2+\frac1{k+1}$.

*Proof.* By Lemma 1 and the hypothesis applied to $\pi_uP$:
$\mu(P)\le\frac{d-2}2+\frac1{k+1}+\frac12$. $\square$

By Lemma 2 the hypothesis $k(\pi_uP)\ge k$ holds whenever $u$ is not parallel to a difference of two
interior lattice points of $P$. So Theorem B leaves only **tight** polytopes: those in which every
primitive $u$ with $2u\in P-P$ is parallel to the difference of two interior lattice points.

*Remarks on the extremal examples.* If an extremal example $[0,k+1]\oplus T_1\oplus\dots\oplus T_m$ has a
summand $T_i=[-1,1]$, it is non-tight: take $u$ along that summand ($w_u=2$, and the projection keeps the
$k$ points of the long segment). For instance $[-1,1]\oplus[0,k+1]$ in the plane with $u=e_1$ gives
$\pi_uP=[0,k+1]$. Summands $S(\mathbf 1_l)$ with $l\ge2$ have no chord of length 2 (for the triangle
$S(\mathbf1_3)$: $(T-T)\cap2\mathbb Z^2=\{0\}$), so for example $[0,k+1]\oplus S(\mathbf 1_3)$ is tight.
Such examples are handled instead by Lemma 1 along the long segment (chord $k+1$) together with
Conjecture A in dimension $d-1$.

*Tight polytopes exist for every $k$*, e.g. the pyramid $M_k(0,0)$ over $S(\mathbf1_3)$ with apex at
height $k+1$; it is handled by Lemma 1 along the vertical direction. Tight polytopes are not always
handled by Lemma 1 plus the facet-area bound: see §6 for explicit examples (where nevertheless the
exact covering radius is well below the bound).

## 3. Theorem A: dimension three, two interior points

**Theorem A.** If $P$ is a lattice 3-polytope with at least two interior lattice points, then
$\mu(P)\le\frac43$. In particular Conjecture D (inequality) holds for $d=3$, $k=2$.

*Proof.* Fix two interior lattice points $p\ne q$ and let $u_0$ be the primitive vector in direction
$q-p$. We distinguish cases. Throughout, $\pi_uP$ is a lattice polygon (for $\pi_u\mathbb Z^3\cong\mathbb Z^2$)
with an interior lattice point (Lemma 2), so (K1) gives $\mu(\pi_uP)\le1$.

**Step 1.** If some primitive $u$ has $w_u\ge2$ and $k(\pi_uP)\ge2$, then by Lemma 1 and (K2),
$\mu(P)\le\frac12+\frac13+\frac12=\frac43$.

**Step 2.** If some primitive $u$ has $w_u\ge3$, then by Lemma 1 and (K1), $\mu(P)\le1+\frac13$.

From now on assume that neither step applies.

**Case A: $w_{u_0}\ge2$.** Since Step 1 does not apply to $u_0$, $Q:=\pi_{u_0}P$ has exactly one interior
lattice point. Since Step 2 does not apply, $2\le w_{u_0}<3$. Lemma 1 gives
$\mu(P)\le\mu(Q)+\frac12$. By (K3) $Q$ is one of 16 polygons. Their exact covering radii (computed,
§7 item 2) are
$1$ (three classes), $5/6$ (three), $3/4$ (five), $2/3$ (four), $1/2$ (one). If $\mu(Q)\le5/6$ we are done.
Otherwise $Q$ is equivalent to one of
$$\Delta_3=\mathrm{conv}\{(1,0),(0,1),(-1,-1)\},\quad
T_2=\mathrm{conv}\{(-1,-1),(-1,1),(1,0)\},\quad
D=\mathrm{conv}\{(1,0),(1,-1),(-1,0),(-1,1)\},$$
each with unique interior lattice point $0$. Choose $M\in GL_3(\mathbb Z)$ and a translation that
send $u_0\mapsto e_3$, $p\mapsto 0$ and $Q$ to the chosen normal form (a block matrix
$\mathrm{diag}(g,1)$ composed with a matrix sending $u_0$ to $e_3$). Now the vertices of $P$ lie over
lattice points $y$ of $Q$. Over each such $y$ the vertices of $P$ span a vertical segment
$\{y\}\times[\alpha_y,\beta_y]$ with integer ends. Such a segment is a chord in direction $e_3$, so
$\beta_y-\alpha_y\le w_{e_3}<3$, i.e. $\beta_y-\alpha_y\in\{0,1,2\}$. Segments over the vertices of $Q$ are
nonempty, and $P$ is the convex hull of these segments. The unimodular maps
$(y,s)\mapsto(y,s+\ell(y)+c)$, with $\ell\in\mathrm{Hom}(\mathbb Z^2,\mathbb Z)$ and $c\in\mathbb Z$, fix $Q$, the
line $\mathbb Re_3$ and the projection. With them we normalise:

* $\Delta_3$ (lattice points $v_1=(1,0),v_2=(0,1),v_3=(-1,-1),0$): $\alpha_{v_1}=\alpha_{v_2}=0$. Then
  $c=1,\ \ell(v_1)=\ell(v_2)=-1$ shifts $\alpha_{v_3}$ by $3$, so $\alpha_{v_3}\in\{0,1,2\}$.
* $T_2$ (lattice points $A=(-1,-1),B=(-1,1),C=(1,0),M=(-1,0),0$): $\alpha_A=\alpha_C=0$ ($A,C$ is a basis);
  $c=1,\ \ell(A)=\ell(C)=-1$ shifts $\alpha_B$ by $4$ ($B=-A-2C$), so $\alpha_B\in\{0,1,2,3\}$.
* $D$ (lattice points $\pm E,\pm G,0$ with $E=(1,0),G=(1,-1)$): $\alpha_E=\alpha_G=0$; then
  $c=1,\ \ell(E)=\ell(G)=-1$ shifts $\alpha_{-E},\alpha_{-G}$ both by $2$, so $\alpha_{-E}\in\{0,1\}$.

The remaining parameters are bounded because every vertical fibre of $P$ has length $\le w_{e_3}<3$.
The fibre over $0$ contains the averages
$(\alpha_{v_1}+\alpha_{v_2}+\alpha_{v_3})/3$ (for $\Delta_3$), $(\alpha_A+\alpha_B+2\alpha_C)/4$ (for $T_2$), and
$(\alpha_E+\alpha_{-E})/2$ and $(\alpha_G+\alpha_{-G})/2$ (for $D$), and likewise with $\beta$. The fibre over
$M$ contains $(\alpha_A+\alpha_B)/2$ and $(\beta_A+\beta_B)/2$. Comparing with the length bound gives:
$|\alpha_{-G}-\alpha_{-E}|<6$, so $\alpha_{-G}\in[-5,6]$ for $D$; for an optional segment over $0$ (or $M$)
one gets $\alpha,\beta\in[-2,3]$ ($\Delta_3$), $[-2,4]$ ($T_2$, both $0$ and $M$), $[-5,3]$ ($D$). The
enumeration uses these ranges or larger ones (§7 item 3). The interior lattice points of $P$ lie over
interior lattice points of $Q$, hence on the line $\{0\}\times\mathbb R$.

Every polytope arising this way with at least two interior lattice points was generated, and its
covering radius was computed exactly. All values are $\le4/3$ (§7 item 3: 221, 3350 and 21943
polytopes for $\Delta_3,T_2,D$; the maximum $4/3$ is attained, e.g. by $M_2(0,0)$, which has
$w_{e_3}=3$). This settles Case A.

**Case B: $w_{u_0}<2$.** For every primitive $u\not\parallel u_0$, $\pi_uP$ contains the two distinct
interior lattice points $\pi_up\ne\pi_uq$. Since Step 1 does not apply, $w_u<2$. So $w_u<2$ for
**every** primitive $u$, i.e. $(P-P)\cap2\mathbb Z^3=\{0\}$. Consequently no two lattice points of $P$
are congruent modulo 2 (otherwise $a-b\in(P-P)\cap2\mathbb Z^3$), so $|P\cap\mathbb Z^3|\le8$. Also
$|P\cap\mathbb Z^3|\ge6$ (at least 4 vertices and 2 interior points). By (K4), $P$ is equivalent to a
polytope in the Blanco–Santos lists of sizes 6, 7, 8. For all polytopes in these lists with at
least two interior lattice points the exact covering radius was computed (§7 item 4). All satisfy
$\mu\le1+\frac1{k+1}\le\frac43$. $\square$

**What the proof uses.** The planar results (K1), (K2) of CSS; the classical count (K3); the
completeness of the Blanco–Santos enumeration (K4); and three exact computations. It does not use the
earlier unreviewed repo drafts.

## 4. Corollary C: what remains for $k=2$ in higher dimension

Write $\mathrm{D}_2(d)$ for the statement "every lattice $d$-polytope with at least two interior lattice
points has $\mu\le\frac{d-1}2+\frac13$". $\mathrm{D}_2(2)$ is CSS Theorem 6.3, and $\mathrm{D}_2(3)$ is
Theorem A. We use the inequality of Conjecture A in dimension $d-1$
($\mu\le\frac{d-1}2$ for every lattice $(d-1)$-polytope with an interior lattice point). CSS prove it for
$d-1\le3$; for all dimensions see the earlier proofs cited in
`research/css-weighted-simplex-covering/PROOF.md` and `FACET-AREA.md` §3.

**Corollary C.** Assume $\mathrm{D}_2(d-1)$. Let $P$ be a lattice $d$-polytope with interior lattice points
$p\ne q$, and let $u_0$ be the primitive vector along $q-p$. Then $\mu(P)\le\frac{d-1}2+\frac13$ unless one
of the following holds:

* **(H1)** $2\le w_{u_0}<3$; $w_u<2$ for every primitive $u\not\parallel u_0$; $\pi_{u_0}P$ has exactly one
  interior lattice point; and $\mu(\pi_{u_0}P)>\frac{d-1}2-\frac16$.
* **(H2)** $w_u<2$ for every primitive $u$. Then the lattice points of $P$ are pairwise incongruent
  modulo 2, so $|P\cap\mathbb Z^d|\le2^d$.

In both cases $\mathrm{vol}(P)<3\cdot2^{d-1}$, so (H1) and (H2) are finite families up to unimodular
equivalence (Lagarias–Ziegler).

*Proof.* As in Theorem A, Steps 1–2 and Cases A–B, with $\frac{d-2}2+\frac13$ in place of $\frac56$
and $\frac{d-1}2$ in place of $1$. In Case A, $\mu(P)\le\mu(\pi_{u_0}P)+\frac12$, which gives the last
condition of (H1). For the volume bound let $K=P-P$. In both cases the only nonzero lattice points of
$K/2$ are among $\pm u_0$: if $z=mu\in K/2$ with $u$ primitive and $m\ge1$, then $w_u\ge2m$. So the first
successive minimum of $K/2$ is at least $2/w_{u_0}>2/3$ (or $>1$ in case H2), and all others exceed $1$.
Minkowski's second theorem gives $\mathrm{vol}(K/2)<\frac32\cdot2^d$. By Brunn–Minkowski
$\mathrm{vol}(P)\le\mathrm{vol}(K)/2^d=\mathrm{vol}(K/2)$. $\square$

For $d=4$, (H1) would need the canonical (one interior point) 3-polytopes with
$\mu>\frac43$, and (H2) the 4-polytopes with at most 16 lattice points. Neither list was available
here, so $\mathrm{D}_2(4)$ is open. (For simplices, $k=2$ in every dimension is the subject of the
unreviewed draft `research/css-weighted-simplex-covering/COLLINEAR.md`; not used here.)

## 5. The tight case in general: what does and does not work

Let $P$ be tight (§2). Tools available besides Lemma 1:

* **Facet-area bound** (unreviewed draft `FACET-AREA.md`, Theorem (1)):
  $\mu(P)\le\frac{d-1}2+\frac{A}{2V}$, with $V$ the normalised volume and $A$ the sum of normalised
  facet areas. Since $V=\sum_FA_Fh_F(x)$ for every $x$, where $h_F(x)$ is the lattice distance from $x$ to $F$,
  averaging over the interior points shows that it suffices that
  $\sum_FA_F(\bar h_F-\frac{k+1}2)\ge0$, where $\bar h_F$ is the mean distance of the interior lattice
  points from $F$. Facets whose normal is not orthogonal to any difference of interior points
  contribute $\ge0$. Facets parallel to such a difference can contribute negatively.
* **Fibre lemma** (proved here, not needed for Theorem A). Let $c(y)$ be the length (in units of $u$) of
  the fibre $P\cap\pi_u^{-1}(y)$ and $L_s=\{y:c(y)\ge s\}$, a convex body. Then
  $\mu(P)\le\inf\{t:\mu(L_{1/t})\le t\}$. *Proof:* if $tL_{1/t}+\pi_u\mathbb Z^d$ covers, then for every $x$
  some $z\in\mathbb Z^d$ makes the fibre of $tP+z$ over $\pi_u(x)$ have length $\ge1$. That fibre then
  contains a point of $x+\mathbb Zu$. Lemma 1 is the special case where $L_{1/t}$ is bounded below
  by a homothet of $\pi_uP$ (by concavity of $c$).

**Obstructions found (explicit examples, exact values computed):**

1. *Facet-area alone fails for collinear points with parallel facets*: the parallelogram
   $\mathrm{conv}\{(-1,0),(1,1),(-1,k),(1,k+1)\}$ has $A/(2V)=\frac{k+1}{4k}>\frac1{k+1}$ for $k\ge2$. It is
   non-tight ($u=e_1$, $w=2$), so Theorem B handles it.
2. *No lattice simplex inside $P$ need contain all interior points.* In the same parallelogram, no
   triangle with vertices among its lattice points contains $(0,1)$ and $(0,k)$ in its interior. So the
   simplex results (e.g. the collinear draft) do not transfer by inclusion.
3. *Lemma 1 (all directions, with the planar bounds) fails already in the plane* for tight polygons,
   e.g. the triangle $\mathrm{conv}\{(-1,1),(1,-2),(0,3)\}$ ($k=3$, collinear interior points, chord
   $7/2<4$). There the facet-area bound works.
4. *In dimension 3 neither Lemma 1 (with D in dimension 2) nor the facet-area bound suffices*: e.g.
   $P=\mathrm{conv}\{(2,1,-1),(-2,1,2),(-1,0,2),(0,2,-2),(-2,2,0)\}$ ($k=2$, bound $4/3$): best bound from
   Lemma 1 over all directions (with (K1)/(K2) for the projection) is $10/7$, facet-area bound $15/11$, yet
   $\mu(P)=8/7$. Likewise $\mathrm{conv}\{(0,-1,0),(-1,1,0),(-1,1,1),(2,0,-1),(2,2,-1)\}$ ($k=2$; $10/7$, $15/11$,
   $\mu=8/7$) and $\mathrm{conv}\{(1,-1,1),(-1,2,1),(0,2,-2),(-2,1,2),(1,0,1),(2,0,-2)\}$ ($k=4$, bound
   $6/5$; $37/30$, $17/14$, $\mu=41/50$). In the planar triangle of item 3 the values are $11/14$
   (projection), $5/7$ (facet-area) and $\mu=5/7$.
   Theorem A covers the $k=2$ ones through Case A/B and the enumerations. This is why a hand proof in
   all dimensions needs a new idea for tight polytopes.
5. *For $k=3$ in dimension 3* the same scheme leaves tight polytopes with up to 24 lattice points
   (noncollinear case) or 16 (collinear case), beyond the Blanco–Santos lists (size $\le11$). This is the
   precise point where the present method stops for $(d,k)=(3,3)$.

## 6. Computational evidence beyond Theorem A (exploration, no counterexample)

* Random lattice 3-polytopes (coordinates in $[-3,3]$, 4–7 random points, with hill climbing toward
  large $\mu-\text{bound}$) and random 3-simplices with normalised volume $\le60$: no violation of
  Conjecture D. The near-tight cases all had collinear interior points. Among simplices with noncollinear
  interior points the largest ratio found was $\mu-\text{bound}=-1/28$ ($k=3$).
* All lattice 3-polytopes with 6, 7 or 8 lattice points and $k\ge2$ (2177 polytopes, Blanco–Santos lists):
  no violation; maxima $\mu=4/3$ ($k=2$, bound $4/3$, attained), $5/4$ ($k=3$, bound $5/4$, attained),
  $15/13$ ($k=4$, bound $6/5$).

## 7. Verification (scripts in `code/`)

Requirements: Python 3 with numpy, scipy, sympy; a C++ compiler. Compile `g++ -O2 -o mu mu.cpp` in
`code/`. Run every script from `code/`.

* `mu.cpp` / `cmu.py`: exact covering radius of a lattice polytope with an interior lattice point. The
  maximum of $x\mapsto\min_{z}\|x-z\|_P$ is attained at a vertex of the arrangement of the
  hyperplanes $\langle u_F,x\rangle+\beta_Ft\in\mathbb Z$ in $(x,t)$-space ($u_F$ primitive facet normals,
  $\beta_F$ the heights of the interior point). The program enumerates all such vertices from
  $(d+1)$-subsets of facets and evaluates the gauge exactly in integer arithmetic.
  It searches lattice translates in the box allowed by $\mu\le d/2$.
* **1.** `python3 crosscheck.py` — known values (unimodular triangle 2, $S(\mathbf1_3)$ 1,
  $[-1,1]\oplus[0,4]$ 3/4, $M_3(0,0)$ 5/4, $[0,3]^2$ 1/3, $S(\mathbf1_4)$ 3/2, the 4-dim terminal simplex
  of the earlier draft 2, octahedron 3/2) and 300 random simplices in $d=2,3,4$ against the exact
  group formula. Expected: `known values ok: True`, `mismatches: 0`.
* **2.** `python3 refl16.py` — all lattice polygons inside the three maximal reflexive polygons with
  exactly one interior point. Expected: 16 inequivalent classes (distinct invariants
  (boundary points, vertices, area, $\mu$)), with $\mu$ values as in §3.
* **3.** `python3 r1enum.py Delta3`, `... T2`, `... D` — the Case A enumeration. Expected output:
  `Delta3 ... with >=2 interior points 221`, `max mu 4/3`, `violations 0`;
  `T2 ... 3350`, `max mu 4/3`, `violations 0`; `D ... 21943`, `max mu ...`, `violations 0`.
* **4.** Download `Size_6_latticepoints.txt`, `Size_7_latticepoints.txt`, `Size_8_latticepoints.txt` from
  <https://personales.unican.es/santosf/3polytopes/> into a folder `bs/`, then `python3 bscheck.py bs`.
  Expected: `polytopes with >=2 interior points: 2177 violations: 0`.
* `floatcheck.py LIST` — independent floating-point sampling check (the sampled maximum never exceeds the
  exact value). Run on the 16 reflexive polygons and the 3-dimensional examples above: all `OK`.

Running time: items 1, 2 a few minutes; item 3 roughly 10–30 minutes in total; item 4 about 15 minutes
(single core).
