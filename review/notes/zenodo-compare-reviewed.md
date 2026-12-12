# Zenodo comparison for reviewed entries (11 December 2026)

**What was compared.** The fourteen reviewed entries that `review/ZENODO-OVERLAPS.md` matched,
from abstracts only, to Zenodo records of Zixuan He (ten same-theorem candidates and four
partial-overlap candidates). For each, the entry's ranked theorem (from its proof file and review
report) was put side by side with the main theorem of the record's PDF.

**How.** Record metadata from `https://zenodo.org/api/records/<id>` (`created` is the server
creation time, UTC). All fourteen PDFs (plus one further record found below, 25035614, and the
second record 24859346 named for Wave 20.4) were downloaded on 11 December 2026 into a scratch
directory outside the repository and converted with `pdftotext`; none failed. The local copy of
all 7,297 titles and abstracts by this author was searched with case-insensitive regular
expressions on title + abstract (all patterns must match); the queries are listed per entry. This
is a comparison of statements and methods, not a correctness review; the entries' proofs were not
re-verified. Two small computations were made where a record's numbers could be checked cheaply
(Wave 13.4, Wave 43.8); both agreed with the record.

**Reference time.** This comparison used a historical screening cutoff of 9 December 2026, 12:21 UTC. The public release labels use the separate cutoff in the [overlap ledger](../ZENODO-OVERLAPS.md). Neither date establishes when a result was drafted.

**Classification words.** `SAME-THEOREM`: the ranked theorem is stated in the record; extras on
either side that are not part of the ranked headline are listed. `RECORD-STRONGER`: the record
states the ranked theorem and strictly more of it. `ENTRY-STRONGER`: the record has the
headline example or case, the entry strictly more. `PARTIAL-OVERLAP`, `DIFFERENT` as in the brief.
"Method same / variant / different" compares the proofs of the shared statement.

---

## 1. Wave 3.7 (rank 1) · record 25038504

**Statement.** Entry: for every $d\ge1$ and positive integers $p_0,\dots,p_{d-1}$ there is a
full-dimensional convex rational $d$-polytope whose Ehrhart coefficients have minimum periods
exactly $(p_0,\dots,p_{d-1},1)$. Record, Theorem 1 ("Simultaneous convex realisation"): for every
$n\ge1$ and $p_0,\dots,p_{n-1}\in\mathbb Z_{\ge1}$ there is a full-dimensional convex rational polytope
$P\subset\mathbb R^n$ whose coefficient periods, degree 0 to $n$, are exactly $(p_0,\dots,p_{n-1},1)$.
Record Theorem 2 adds a closed-form family with only the degree-$(n-1)$ coefficient periodic.
**SAME-THEOREM.**

**Method.** Different route. Record: for each $p_i>1$ a piece built from a reflected triangle by a
lattice-preserving shear, a rational "shadow" with periodic constant term (period made exact by
interpolation in a parameter $H$), $i$ coordinate segments to move the fluctuation to degree $i$,
then a convex unimodular assembly whose correction is polynomial. Entry: opposite-sign rational-apex
caps, wedge lift, moment-matched packages, smooth-corner cut for the penultimate period, triangular
solve, convex grafting lemma. Both share the high-level plan "one periodic piece per degree, glued
convexly with a polynomial correction".

**Timestamps.** Record created 2026-12-10 08:01 UTC, **after** the first commit. No `parallel_note`.
(The proof file's own header line reads "Private proof draft | 5 December 2026"; that is text in the
file, not a verified timestamp.)

**Corrections or contradictions.** None found; the record's dimension-1 example $[0,1/p_0]$ is the
entry's.

**Queries.** `Ehrhart` + `period` (2 hits: 25038504; 24794368, Ehrhart GCD property, unrelated);
`McAllister` (1 hit: 25038504).

**Proposed catalog lines.**
- credit_and_scope_notes: `McAllister–Rochais (2018) pose the period-sequence question for convex rational polytopes; Beck–Sam–Woods (2008) give divisor chains, McAllister–Rochais convex (1,p,1,…,1), and McAllister (arXiv:2002.03257) arbitrary sequences only for nonconvex polytopal balls plus convex (p0,p1,1,…,1). Claim: every (p0,…,p_{d−1},1) is the period sequence of a full-dimensional convex rational d-polytope. The same theorem is stated in He, Zenodo 10.5281/zenodo.25038504 (created 10 Dec 2026), by a different construction.`
- scope_summary: `Can every tuple of positive periods for the lower Ehrhart coefficients occur for a convex rational polytope, with leading period 1? — Yes in every dimension (same theorem in He, Zenodo 10.5281/zenodo.25038504, 10 Dec 2026, by another construction): rational cuts and local convex grafts prescribe the periods independently. This is not a classification of all Ehrhart quasipolynomials.`

## 2. Wave 1.1 (rank 9) · record 24858577

**Statement.** Entry: for each $d$ there is $C_d$ such that every full-dimensional lattice
$d$-polytope of lattice width $w>C_d$ has $\ell^*_1,\dots,\ell^*_d>0$, a simple zero at 0 and $d-1$
distinct negative zeros; coefficientwise $\ell^*(P;t)/V(P)=A_d(t)/d!+O_d(1/w)$, and the exponent
$-1$ is sharp. Record: Theorem 1, $\|\ell^*(P;t)/\mathrm{vol}(P)-A_d(t)\|_1=O_d(w^{-1})$ uniformly over
full-dimensional lattice polytopes; Theorem 2, Nill's Conjecture 1.3 (same root/positivity
conclusion). Normalizations differ by $d!$ only. **SAME-THEOREM**; the sharpness remark (§4.4,
example $m\Delta_d$) is in the entry only.

**Method.** Same as the entry's second proof (§4): toric $g$-polynomials bounded via flag counts,
proper-face contributions charged to normalized facet volumes, total facet volume
$\le C_d V(P)/w$ from a common interior point, lattice counts at $k=1,\dots,d+1$ by a Basu–Oertel
cube, Vandermonde inversion, root stability. The entry's first proof (mesh/staircase regular
subdivision, rate $w^{-1/2}$) is not in the record.

**Timestamps.** Record created 2026-12-05 09:51 UTC, **before** the first commit. No
`parallel_note`. (The proof file's status line reads "written 5 December 2026".)

**Corrections or contradictions.** None. The record's facet-volume constant is explicit,
$B(P)\le (d+1)(d+2)V(P)/w(P)$.

**Queries.** `local (h|Ehrhart)` (one relevant hit, 24858577; the rest physics); `Nill` (24858577
only relevant); `lattice width` (24858577; 25036714 unrelated); `Eulerian` + `Ehrhart` (24858577;
24859595 permutahedra, unrelated).

**Proposed catalog lines.**
- credit_and_scope_notes: `Nill (2026) Thms. 1.1–1.2 prove the ordinary-h* case for all lattice polytopes and the local case for simplices, and pose Conj. 1.3. The same theorem (Conj. 1.3 for all lattice polytopes, with coefficientwise rate O_d(1/w)) is stated in He, Zenodo 10.5281/zenodo.24858577 (created 5 Dec 2026), by the facet-volume argument of this entry's second proof; specific here: sharpness of the exponent and the subdivision-based first proof.`
- scope_summary: `Does large lattice width force real-rootedness of the local h* polynomial at fixed dimension? — Yes (also in He, Zenodo 10.5281/zenodo.24858577, 5 Dec 2026): the normalized coefficients approach the relevant Eulerian vector with inverse-width error, sharp, giving real-rootedness even for nonsimplices.`

## 3. Wave 36.4 (rank 12) · record 25038350

**Statement.** Entry: for $\pi$ uniform in $S_n$, $(R_n/\sqrt n,M_n/\sqrt n)\to(R,Y)$ with
$P(R\in dr,Y>y)=e^{-r}e^{-(1+r)y}dr$; $P(Y>y)=e^{-y}/(1+y)$; $\{M_n/\sqrt n\}$ uniformly integrable,
$\mathbb E M_n/\sqrt n\to e\,E_1(1)$; $\mathbb E R_n/\sqrt n\to1$. Record, Theorem 1:
$M_n/\sqrt n\to Y$ in distribution with $P(Y>s)=e^{-s}/(1+s)$; every positive moment converges;
$\mathbb E M_n\sim e\,E_1(1)\sqrt n$. **SAME-THEOREM** for the headline ($M_n$ law and mean, MO 510614).
Entry only: joint law with $R_n$ and $\mathbb E R_n/\sqrt n\to1$. Record only: all moments.

**Method.** Same route for the law: exact-size Poisson coupling, antichain of first points,
Cator–Pimentel Thm 2.2/(3.2)/Cor 5.5 stabilization, first change of the leftmost Hammersley
particle at rate $1+x$, integration against $e^{-x}$. Variant for the moments: the record bounds
the tail of $M_n$ through $J_n$ and Plancherel growth; the entry uses the insertion identity and
interval concavity.

**Timestamps.** Record created 2026-12-10 08:00 UTC, **after** the first commit. No `parallel_note`.

**Corrections or contradictions.** None; the constant $0.5963473623\ldots$ agrees.

**Queries.** `longest increasing` (16 hits; relevant: 25038350; 25026330 is MO 510595, Wave 37.2's
question, not this entry); `510614` (25038350 only); `Hammersley` (24914361, Aldous drift process,
unrelated); `first (value|label)` + `increasing` (25038350 only relevant).

**Proposed catalog lines.**
- credit_and_scope_notes: `[Hold resolved: Cleared with reviewed proof] Minimum possible first value M_n over all LIS of a uniform permutation: (R_n, M_n)/sqrt(n) -> (R, Y), P(Y>y) = e^(-y)/(1+y), E[M_n]/sqrt(n) -> e*E_1(1). The law of M_n and the mean are also proved in He, Zenodo 10.5281/zenodo.25038350 (created 10 Dec 2026), by the same Poisson/Busemann route, with convergence of all moments; specific here: the joint limit with R_n and E[R_n]/sqrt(n) -> 1. Credits Cator–Pimentel (2009) and Seppäläinen (1999). Uses Cator–Pimentel (2012) Thm 2.2, (3.2), Prop 3.1(3), Cor 5.5 (Busemann functions of Hammersley's process); verification campaign 2026-12: verified after a repair of the tagged-particle Poisson step.`
- scope_summary: `Exact joint limit (R_n, M_n)/sqrt(n) -> (R, Y) for rightmost LIS start and smallest possible LIS first value (MO 510614): P(Y>y) = e^(-y)/(1+y) and E[M_n]/sqrt(n) -> e*E_1(1) = 0.5963473623... The marginal law and mean of M_n are also in He, Zenodo 10.5281/zenodo.25038350 (10 Dec 2026).`

## 4. Wave 15.7 (rank 23) · record 25036636

**Statement.** Entry: for every $k\ge1$ a simple maximal planar graph with $O(k^D)$ vertices,
$D=1+6\log45/\log(45/44)$, has no straight-line plane drawing with vertices on $k$ pairwise disjoint
convex curves (curves: connected subsets of boundaries of convex sets). Record, Theorem 1: for every
$k$ a finite simple triangulation $G_k$ with $|V(G_k)|\le C(k+1)^c$ has no such drawing, any outer
face, same curve convention; the proof gives $c=1+2\gamma$, $\gamma=\log F/\log(F/(F-1))$ with $F$
the number of bounded faces of the dual of Tutte's 46-vertex graph minus one face, i.e. $F=45$ as in
the entry. **RECORD-STRONGER**, only in the size exponent ($1+2\gamma$ against $1+6\gamma$); the
qualitative answer to Q5 is identical.

**Method.** Variant of the same scheme: close each arc by a chord, add lines so that in each cell
the convex bodies are totally ordered by inclusion, a cell then holds at most $k$ strictly nested
supported triangles, and a recursively non-Hamiltonian triangulation forces $k+1$ nested triangles
into one cell. The record uses $k+43\binom k2$ lines (its Lemma 2) against the entry's $O(k^6)$.

**Timestamps.** Record created 2026-12-10 07:04 UTC, **after** the first commit. No `parallel_note`.

**Corrections or contradictions.** None; the record's smaller exponent does not contradict the
entry's upper bound.

**Queries.** `convex curve` (25036636; three unrelated); `CCCG` (25036636 is the only one on Q5;
the other six treat other CCCG questions); `planar` + `convex curve|convex arcs|disjoint convex`
(25036636 only relevant).

**Proposed catalog lines.**
- credit_and_scope_notes: `Answers CCCG 2025 Q5 (pairwise disjoint convex curves) negatively for every fixed k, with O(k^D) vertices; the same theorem, with a smaller exponent (O(k^2) cutting lines), is stated in He, Zenodo 10.5281/zenodo.25036636 (created 10 Dec 2026), by the same scheme. The non-Hamiltonian line–face obstruction and recursive amplification are prior (Cano–Tóth–Urrutia Obs. 1; Grünbaum–Walther 1973; Chaplick et al. 2020; Eppstein 2021). The intersecting-curve version (Eppstein, GD 2025) is not settled.`
- scope_summary: `Can a constant number of pairwise-disjoint convex curves support the vertices of every planar drawing under the stated constraints? — No (same answer, with a smaller size exponent, in He, Zenodo 10.5281/zenodo.25036636, 10 Dec 2026). The construction separates the relevant arcs and uses embedding rigidity to force the obstruction.`

## 5. Wave 27.8 (rank 40) · record 25067709

**Statement.** Entry: every finite $K_{2,3}$-free graph with a medico vertex is a partial cube
(labels $S_x$ with $d(x,y)=|S_x\triangle S_y|$), answering Hellmuth–Thekkumpadan Puthiyaveedu
Problem 2 for every $k\ge1$. Record, Theorem 3: every finite connected induced-$K_{2,3}$-free graph
with a medico vertex embeds isometrically into a finite hypercube; stated as the answer to the same
Problem 2. In these bipartite graphs induced and non-induced $K_{2,3}$ coincide (both sides say so).
**SAME-THEOREM.**

**Method.** Same argument, ordered differently (variant). Record: induction deleting a vertex of
maximal rank; one lower neighbour gives a fresh coordinate, several give the union $S$ of two
labels; $K_{2,3}$-freeness excludes a third label containing the common core; distance formula
$d(v,x)=1+\min_e|(S\setminus e)\triangle X|$; if all removable coordinates lie in $X$, distinct rooted
medians contradict the medico property. Entry: the same steps layer by layer.

**Timestamps.** Record created 2026-12-10 19:08 UTC, **after** the first commit. Catalog
`parallel_note`: "Parallel independent work with FlareZ123/sniper (Dec 8, 2026; our private draft
dated Dec 7). No claim of first public disclosure."

**Corrections or contradictions.** None. Note: the record's Theorem 1 answers Problem 5.2 of
arXiv:2612.06800 (convex $Q_3^-$ or convex $K_{2,3}$ in nonmedian $K_{2,4}$-free graphs with a medico
vertex), which is the subject of the archive section the entry omits under its courtesy policy.

**Queries.** `medico|median graph|1-median|partial cube` (4 hits: 25067709; 25034520, regular
graphs with one medico vertex are hypercubes, answering Problem 5.1 of arXiv:2612.06800, related
to but not this entry; two daisy-cube records, unrelated); `K_?\{?2,?3` (25067709, 25034520 relevant;
rest unrelated).

**Proposed catalog lines.**
- credit_and_scope_notes: `[Parallel with FlareZ123/sniper, Dec 8 2026] Private draft dated Dec 7. Scoped strictly to Hellmuth–Thekkumpadan Puthiyaveedu (2023) Problem 2 (partial-cube embedding); the same theorem is stated in He, Zenodo 10.5281/zenodo.25067709 (created 10 Dec 2026), Thm 3, with essentially the same labelling argument. A separate archive section addressing Dec 2026 arXiv:2612.06800 Problem 5.2 is omitted under our Q4-2026 courtesy policy (that problem is treated in the same Zenodo record, Thm 1). Radius-2 special case: Brešar–Klavžar (SIAM J. Discrete Math. 2007) Lemma 6. Source published as Ars Math. Contemp. 25 (2025) P3.06.`
- scope_summary: `Affirmative answer to Hellmuth–Thekkumpadan Puthiyaveedu (2023) Problem 2: every K_{2,3}-free graph with a medico vertex embeds isometrically into a hypercube (partial cube) via an explicit coordinate labeling; same theorem in He, Zenodo 10.5281/zenodo.25067709 (10 Dec 2026). (Separate Dec 2026 arXiv:2612.06800 Problem 5.2 section omitted under Q4 courtesy policy.)`

## 6. Wave 22.7 (rank 119) · record 25067709 (same record)

**Statement.** Entry: if $r$ is medico in a connected graph $G$ and $C$ is a nonempty geodesically
convex set, the vertex $g\in C$ nearest $r$ is unique, $d(r,x)=d(r,g)+d(g,x)$ on $C$, $g$ is medico
in $G[C]$, and the median of $(g,x,y)$ in $G[C]$ is that of $(r,x,y)$ in $G$. Record, Theorem 2: the
same four conclusions for a finite connected graph with a medico vertex $\mu$ and a nonempty
geodesically convex subgraph $H$ ($I_H(p,x,y)=I_G(\mu,x,y)$), stated as the answer to Problem 3.
**SAME-THEOREM**; the entry's statement does not assume finiteness, which is immaterial for
Problem 3 (finite graphs).

**Method.** Same: the ambient median of $(\mu,p,x)$ lies in $H$ and on $I(\mu,p)$, hence equals $p$;
then $z\in I_G(\mu,x)\iff z\in I_H(p,x)$, and intersecting with $I(x,y)\subseteq H$. The record also
cites the source's Lemma 5.9 and Proposition 5.19, as the entry does.

**Timestamps.** Record created 2026-12-10 19:08 UTC, **after** the first commit. Catalog
`parallel_note`: "Parallel independent work with FlareZ123/sniper (Dec 8, 2026; our private draft
dated Dec 7). No claim of first public disclosure."

**Corrections or contradictions.** None.

**Queries.** As for Wave 27.8.

**Proposed catalog lines.**
- credit_and_scope_notes: `[Parallel with FlareZ123/sniper, Dec 8 2026] Private draft dated Dec 7; dated private draft is not proof of first public disclosure. The same theorem is stated in He, Zenodo 10.5281/zenodo.25067709 (created 10 Dec 2026), Thm 2, with the same proof. Original 2023 Propositions 5.3/5.19 do not cover full convex inheritance. The gate step is already in the source's proof of Prop. 5.19 (modularity used only for existence); this entry adds the reverse median inclusion. Source published as Ars Math. Contemp. 25 (2025) #P3.06; Problem 3 not addressed in arXiv:2612.06800.`
- scope_summary: `Hellmuth–Thekkumpadan Puthiyaveedu Problem 3: all nonempty convex subgraphs are 1-median; the closest-point gate preserves every rooted median in the subgraph. Same theorem in He, Zenodo 10.5281/zenodo.25067709 (10 Dec 2026).`

## 7. Wave 20.4 (rank 42) · record 24700524 (see also 24859346)

**Statement.** Entry: $F(x)=F(x,1)$ is not D-finite; $F(x,y)$ is not D-finite; $F(s/(1+s^2))$
continues with infinitely many distinct simple poles on $0<s<1$ accumulating at 1; §4: $F(x,y_0)$ is
not D-finite for every real $y_0>0$. Record, Theorem 1: $G(s)=F(x(s),1)$ extends meromorphically to
$|s|<1$ with infinitely many simple poles in $(0,1)$ accumulating only at 1; neither $F(x,1)$ nor
$F(x,y)$ is D-finite. **SAME-THEOREM** (both clauses of Question 8.17 and the pole statement); the
entry's §4 strengthening (every fixed $y_0>0$) is not in the record, where the bivariate clause is
obtained by specialization at $y=1$.

**Method.** Same: Corollary 8.19 continued fraction as the $(0,0)$ entry of the inverse of a
tridiagonal operator ($T_{00}=1-s^2-s$, $T_{nn}=(1-s^2)^2-s^{2n+1}(1+s^2)$, off-diagonal
$-s^{2n+3}$, matching the entry's $d_n,b_n$), Schur complement / analytic Fredholm continuation,
negative directions accumulating as $s\to1$, a simple pole at each crossing.

**Timestamps.** Record created 2026-12-01 00:51 UTC, **before** the first commit. No
`parallel_note`.

**Corrections or contradictions.** None.

**Second record.** 24859346 (created 2026-12-05 10:15 UTC), "A signed weighted-walk proof of the
descent continued fraction for 4321- and 4231-avoiding involutions": a combinatorial proof of the
source's Theorem 8.18, the second open problem of the source's §9, which the entry explicitly does
not claim. No overlap with the entry's theorem.

**Queries.** `4321` (12 hits; relevant 24700524, 24859346); `involution` + `D-finite` (24700524;
24700518 vexillary, unrelated).

**Proposed catalog lines.**
- credit_and_scope_notes: `Non-D-finiteness proof for the stated §8.17 series beyond continued-fraction/finite searches. The same theorem (both clauses, via infinitely many simple poles of F(s/(1+s^2))) is stated in He, Zenodo 10.5281/zenodo.24700524 (created 1 Dec 2026), by the same resolvent and eigenvalue-crossing method; specific here: non-D-finiteness of F(x,y0) for every fixed real y0 > 0.`
- scope_summary: `Barnabei–Castronuovo–Silimbani Q8.17: ordinary and bivariate series are not D-finite (same theorem in He, Zenodo 10.5281/zenodo.24700524, 1 Dec 2026); here also F(x,y0) for every real y0 > 0.`

## 8. Wave 42.2 (rank 46) · record 25038366

**Statement.** Entry: from $I_n$, adding 1 to a uniform entry each step, $\mathbb E\tau=\infty$ for
every $n$; $P(\tau=\infty)$ is 1, 0, in $(0,1)$ for $n=1$, $2$, $\ge3$; for $n\ge3$ it is
$\lim A_L/n^{2L}$ with $0\le A_L/n^{2L}-P(\tau=\infty)=O_n(L^{1-n/2}(\log L)^{C_n})$. Record,
Theorem 1: $\mathbb E\tau=\infty$ for every $n\ge1$, $s_1=1$, $s_2=0$, $0<s_n<1$ for $n\ge3$;
Theorem 4: the same survival-count recurrence $S_k\downarrow s_n$ with explicit error
$e^{-k(\log2-1/2)}+4n^2K_n(k/2n^2)^{-1/4}$. **SAME-THEOREM**; the entry's finite-horizon rate is
faster for $n\ge3$, the record's error is explicit.

**Method.** Same outline (variant in the $n=2$ mean): translation-uniform count of singular integer
matrices in a box by subtracting one row and counting by primitive normal vectors (record:
$O(B^{n^2-\min(n,4)}\log B)$), Poisson clocks, deterministic diagonal increments to a large $DI_n$,
union bound over late arrivals. For $n=2$ the record uses a positive-quadrant survival bound of
order $(1+t)^{-1}$ for two independent coordinates; the entry uses a Doob $h$-transform with
$h(x)=x$.

**Timestamps.** Record created 2026-12-10 08:00 UTC, **after** the first commit. No `parallel_note`.

**Corrections or contradictions.** None.

**Queries.** `453553|matrix increment|singular.*walk|random.matrix walk` (8 hits; 25038366 only
relevant); `singular` + `matri` + `walk|increment` (25038366 only relevant).

**Proposed catalog lines.**
- credit_and_scope_notes: `Credits the 2023 MO 453553 comments for n=2 zero escape (lattice-walk recurrence) and the Katznelson-count heuristic for n≥3. The same theorem (infinite mean for every n; escape probability 1, 0, strictly between 0 and 1) is stated in He, Zenodo 10.5281/zenodo.25038366 (created 10 Dec 2026), by the same translated-box count and Poisson embedding, with an explicit finite-horizon error of order k^(-1/4); specific here: the finite-horizon error O_n(L^(1−n/2)(log L)^C_n).`
- scope_summary: `MO453553: infinite expected singular time for every n; escape probability 1,0,strictly between 0 and 1 in dimensions 1,2,≥3, respectively, with convergent exact recurrence and error bound. Same theorem in He, Zenodo 10.5281/zenodo.25038366 (10 Dec 2026).`

## 9. Wave 59.2 (rank 49) · record 25040500

**Statement.** Entry: for $t,d\ge1$, $k\mapsto A_{t,d,k}$ (defined by
$\binom{\binom nt}d=\sum_kA_{t,d,k}\binom nk$) is log-concave without internal zeros; also
$A_{t,d,k}/\binom kt$ log-concave on $k\ge t$, strict log-concavity at interior points, support
$[\min\{k:\binom kt\ge d\},td]$. Record: for every $t,d\ge1$ the sequence has interval support, is
strictly log-concave at interior points, and $A_{d,k}/\binom kt$ is log-concave on $k\ge t$.
**SAME-THEOREM.**

**Method.** Same: marked-edge recurrence
$(d+1)A_{d+1,k}=\binom kt\bigl((1-d/\binom kt)a_k+\sum_{j\ge1}\binom tj a_{k-j}\bigr)$, freezing the
zero-shift coefficient at its central value, Toeplitz minors / Cauchy–Binet for the constant kernel,
convexity of $1/\binom kt$, and the identity comparing the moving and frozen convolutions.

**Timestamps.** Record created 2026-12-10 23:09 UTC, **after** the first commit. No `parallel_note`.

**Corrections or contradictions.** None.

**Queries.** `nested binomial|468413` (25040500 only); `hypergraph` + `isolated|log-concav`
(25040500 relevant, four unrelated); `real-root` + `nested|binomial basis` (25040500; two unrelated).

**Proposed catalog lines.**
- credit_and_scope_notes: `Credits MO 468413 thread for cover counts; prior Lean proof in open-math-agents refutes shifted claims, not the main unshifted log-concavity proved here. The same theorem, with the same marked-edge recurrence and moving-weight comparison, is stated in He, Zenodo 10.5281/zenodo.25040500 (created 10 Dec 2026).`
- scope_summary: `MO468413 main unshifted two-level log-concavity conjecture proved by variable-diagonal convolution (same theorem and method in He, Zenodo 10.5281/zenodo.25040500, 10 Dec 2026); a different published clause than Wave57.05.`

## 10. Wave 2.3 (rank 101) · record 24668302

**Statement.** Entry: for all $1\le a\le b$, every rowmotion orbit of $J(T(a,b))$,
$T(a,b)=\{(i,j):1\le i\le a,\ i\le j\le a+b-i\}$, has mean $|\max I|$ equal to $ab/(a+b)$
(condition (2) of Hopkins Conj. 4.9 for the trapezoid pairs, with DWYZ's bijection). Record,
Theorem 1, same poset: every rowmotion orbit of ideals has average down-degree $ab/N$, $N=a+b$; each
middle column is occupied a fraction $a/N$ of the orbit; every antichain-toggle-symmetric law has
expected down-degree $ab/N$ (DWYZ Conj. 6.3); matched rectangle and trapezoid orbits have equal sums.
Further: average $Hab/(a+b)$ on every bounded piecewise-linear orbit at every real cap $H\ge0$, a
birational product $(\omega/\alpha)^{ab}$, and the common down-degree polynomial (Hopkins Conj. 3.12,
3.20). **RECORD-STRONGER**: the record proves the entry's theorem and its piecewise-linear and
birational extensions.

**Method.** Different. Record: Johnson–Liu transfer correspondence with the rectangle, a column
identity, boundary counting $2S=aHL+(b-a)B$, and column occupation frequencies on the rectangle.
Entry: folding $\Phi^+(A_{N-1})$ by its Dynkin involution with one root forced, Armstrong–Stump–Thomas
bijection, rotation of circular parenthesis words; $b=a+1$ in a supporting file.

**Timestamps.** Record created 2026-11-30 05:34 UTC, **before** the first commit. No `parallel_note`.

**Corrections or contradictions.** None.

**Queries.** `trapezoid|rowmotion|homomes` (49 hits; relevant 24668302; 24956177 is rational
Tamari, 24807856 height-two partitions, neither this entry); `down-degree` (24668302 only relevant).

**Proposed catalog lines.**
- credit_and_scope_notes: `Proves the down-degree homomesy for all a ≤ b (condition (2) of Hopkins 2019 Conj. 4.9); with Dao–Wellman–Yost-Wolff–Zhang's orbit bijection (EJC 2022) this settles the trapezoid case of Conj. 4.9. Earlier: a ≤ 2, a = b (Hopkins), a = 3 (Dao et al., arXiv:2002.04810v1). The same theorem, with piecewise-linear (every real cap) and birational extensions and the full distribution, is in He, Zenodo 10.5281/zenodo.24668302 (created 30 Nov 2026), by a different route (Johnson–Liu correspondence).`
- scope_summary: `What is the rowmotion orbit average of antichain size for the trapezoid at discrete height one? — Proved homomesy with common mean ab/(a+b); the claims for other heights are not counted. Height-one clause; https://doi.org/10.1080/10586458.2020.1731881. The same theorem and its extension to every real height are in He, Zenodo 10.5281/zenodo.24668302 (30 Nov 2026).`

---

## 11. Wave 13.4 (rank 36) · record 24668448 (partial-overlap candidate)

**Statement.** Entry: for every fixed $k\ge1$ the OGF $S_k(x)$ of inversion sequences sortable by an
ordinary pop stack of depth $k$ (MSS Def. 3.9) is algebraic, given by an explicit $(2k+3)$-state
automaton and a first-return matrix system; unlimited depth (MSS OQ 5.2) and $(r,1)$ stacks with
$r\ge2$ not treated. Record: (a) Theorem 1, for the unrestricted pop stack (OQ 5.2), an explicit
OGF $1+Y$ in terms of two kernel roots and orbit sums of $u\mapsto(1-zu)^{-1}$, with a finite
cutoff per coefficient; (b) Theorems 2–3 and §6, for the generalized $(r,1)$ stack of depth $k$
(every $r,k\ge1$; $r=1$ is the entry's machine), a sortability criterion by inversion-graph
components, a finite forbidden-pattern list, and an exact count at each length by a transfer
recursion over value subsets. No generating function and no algebraicity statement for finite
depth. **PARTIAL-OVERLAP**: same class and same open question (OQ 5.3, $r=1$), enumerated length by
length in the record; the entry's algebraic GF and automaton are not in the record.

**Method.** Different (component criterion + subset transfer vs. layered-word block encoding as
coloured walks with a finite control).

**Timestamps.** Record created 2026-11-30 05:38 UTC, **before** the first commit. No `parallel_note`.

**Corrections or contradictions.** The catalog scope line says "The unlimited-depth generating
function remains open." The record gives an explicit (non-closed-form) series for it. Cheap check:
a brute-force count of layered inversion sequences (maximal weakly decreasing runs with
$\max B_j\le\min B_{j+1}$) gives $1,2,6,23,101,485,2488,13414$ for $n=1..8$, matching the record's
$1+z+2z^2+6z^3+23z^4+101z^5+485z^6+\cdots$. The entry's own statement ("not treated") is accurate;
only the catalog's "remains open" needs changing. Credit sentence owed and added.

**Queries.** `pop-stack|pop stack` (6 hits; relevant 24668448; 24800599 pop-stacked permutations and
24807698 run-word automata are other questions); `inversion sequence` (many; checked 24668450,
"Two reverse passes", MSS OQ 5.4, and 25027712, MSS OQ 5.1, neither this entry); `Skogman`
(24668448, 24668450, 25027712).

**Proposed catalog lines.**
- credit_and_scope_notes: `Credits Mansour–Skogman–Smith v6 for depth 2; retained scope is uniform algebraic/automaton characterization for every fixed finite ordinary depth (unlimited depth unclaimed). Answers the enumeration part of MSS Open Question 5.3 for r = 1, k ≥ 2 at the level of an algebraic GF; MSS Props 3.15–3.16 give non-closed recursions for all k. He, Zenodo 10.5281/zenodo.24668448 (created 30 Nov 2026) gives a sortability criterion and exact per-length counts for every (r,1) depth-k stack (no generating function) and an explicit orbit-sum series for unlimited depth.`
- scope_summary: `Gave an exact algebraic generating function and finite automaton uniformly at every fixed finite ordinary pop-stack depth. Unlimited depth is not treated here; an explicit (orbit-sum) series for it is in He, Zenodo 10.5281/zenodo.24668448 (30 Nov 2026).`

## 12. Wave 5.6 (rank 17) · listed record 25063796; closer record 25035614

**Statement.** Entry: for $\sigma=254163$, $\omega_\sigma(0,z)=1/P_\sigma(0,z)$ has Taylor radius
$\le8$ and a pole on the negative real axis, answering Elizalde–Noy Q7.2 negatively at $u=0$; plus
inflations $\sigma_b$, an explicit pattern of every even length $m\ge6$, and a density-one set of
lengths. Listed record 25063796 (created 2026-12-10 23:10 UTC): algebraic degree of the cluster
series of $134\cdots(m-1)2m$, whose reciprocal avoidance EGF is entire; **DIFFERENT** from the entry.
Closer record **25035614**, "A finite-radius reciprocal for avoidance of the consecutive pattern
254163": Theorem 1, $1/2\le R\le8$ for the Taylor radius of $\omega_\sigma(0,z)$, and $P_\sigma(0,z)$
continued has a zero at $-R$, answering Q7.2 negatively at $u=0$. **ENTRY-STRONGER** (vs 25035614):
the headline counterexample is the same; the infinite families are in the entry only (the record's
last paragraph sketches when the argument would extend to another even-length pattern, without
constructing one); the lower bound $R\ge1/2$ is in the record only.

**Method.** Same (vs 25035614): overlap shifts $\{3,5\}$ only, so $(-1)^k=(-1)^{n+1}$ and
$\omega_\sigma(0,-z)=1+z+R_\sigma(1,z)$; the same periodic word 36527418 with marks at gaps 3, 5 gives
coefficients $\ge8^{-n}$ on $n=8j+6$; Pringsheim plus Ehrenborg's meromorphic continuation.

**Timestamps.** 25035614 created 2026-12-10 06:27 UTC, **after** the first commit. No
`parallel_note`.

**Corrections or contradictions.** None.

**Queries.** `Elizalde|Noy` (8 hits; relevant 25035614 and 25063796); `consecutive` +
`entire|reciprocal` (17 hits; relevant 25035614, 25063796; 25026348 and 25031817 treat other
patterns' cluster series); `254163|Question 7\.2` (25035614 only relevant).

**Proposed catalog lines.**
- credit_and_scope_notes: `Negative answer to Elizalde–Noy Q7.2 at u=0 (254163; all even m ≥ 6; density-one set of lengths). The 254163 counterexample, by the same argument, is also in He, Zenodo 10.5281/zenodo.25035614 (created 10 Dec 2026); the infinite families are specific to this entry. Uses the cluster formula (EN Thm 1.1) and Ehrenborg's meromorphic continuation (EJC 2014), which reduced Q7.2 to zeros of the avoidance EGF; Elizalde–Noy's Prop. 6.5 is the u=2 precedent.`
- scope_summary: `Negative answer to Elizalde–Noy Q7.2 (pure single consecutive pattern avoidance, u=0): reciprocal EGF need not be entire (counterexample 254163, also in He, Zenodo 10.5281/zenodo.25035614, 10 Dec 2026; infinite family for all even m >= 6 here).`

## 13. Wave 43.8 (rank 93) · record 24767679

**Statement.** Entry: for $n$ and rational weights $w_0,\dots,w_{n-1}\ge0$, the weighted mass of
graphical ordered tuples in $\{0,\dots,n-1\}^n$ is computable in $O(n^9)$ operations; a fixed number
of laws in $O(n^{9+3s})$; bipartite analogue. Record: Theorem 1 (fair D6: probability $1/2$ for every
$n\ge15$, $1/2-1001/6^{14}$ at $n=14$, exact $a_n/6^n$ for $2\le n\le13$); Theorem 2 (faces
$\{1,\dots,b\}$, $b\ge4$: even sum suffices for $n\ge\lfloor(b+2)^2/4\rfloor-1$, failures at the
preceding length classified); Corollary 3 (closed-form probability for i.i.d. rolls with arbitrary
face probabilities at those lengths). **PARTIAL-OVERLAP**: the record's D6 answer is the case the
entry already treats as known, and Corollary 3 covers a large-$n$ regime of the entry's weighted
problem (faces $1..b$, a single law). The entry's algorithm for every $n$, several laws and the
bipartite case is not in the record.

**Method.** Different: Erdős–Gallai slack decomposition and face-profile enumeration vs. a
Durfee-index dynamic program.

**Timestamps.** Record created 2026-12-03 02:47 UTC, **before** the first commit. No
`parallel_note`.

**Corrections or contradictions.** None. A brute-force recount over face profiles with
Erdős–Gallai, made for this comparison, reproduced all of the record's $a_n$ for $2\le n\le13$,
$6^{14}/2-1001$ at $n=14$ and $6^{15}/2$ at $n=15$. (The entry's prior-work bullet says the MO
answers show $1/2$ "for $n\ge16$" and the gist "already for $n\ge15$"; the record agrees with 15.)
Credit sentence owed and added.

**Queries.** `518376` (24767679 only); `dice|die ` + `degree` (24767679 relevant; 25032978 "binary
degree slide" and the rest unrelated); `graphical|degree sequence` (24767679 relevant, others
unrelated).

**Proposed catalog lines.**
- credit_and_scope_notes: `Graphicality test is the Nash-Williams (Hässelbarth) Durfee-square criterion; the dynamic program extends Barnes–Savage (EJC 1995) and Wang (Discrete Math. 2019); equal weights = OEIS A005155 (Stanley); D6 case answered on MO 518376 and in He, Zenodo 10.5281/zenodo.24767679 (created 3 Dec 2026), which also gives closed forms for biased b-faced dice at lengths n ≥ ⌊(b+2)^2/4⌋−2; asymptotics Arratia–Liggett 2005. New: exact weighted evaluation for ordered draws at every n, fixed number of laws, bipartite analogue.`
- scope_summary: `Exact self-posed follow-up to MO518376: polynomial-time weighted mass of realizable labelled degree tuples, for any fixed number of possibly different rational die laws, on ordinary or bipartite graphs. Ordinary D6 and unrestricted equal-weight cases already known (D6 also in He, Zenodo 10.5281/zenodo.24767679).`

## 14. Wave 57.5 (rank 94) · record 25040500 (same record as Wave 59.2)

**Statement.** Entry: classification of palindromic $h_{t,d}$; $f_{t,2}$ has one real root for even
$t$ (refuting real-rootedness for every even $t\ge4$); shifted log-concavity fails for every odd
$t\ge3$ and large $d$. Record: only the unshifted log-concavity of $A_{t,d,k}$; it states "No
real-rootedness or statement about the shifted polynomial is needed" and, in its prior-work
paragraph, attributes refutations of real-rootedness and shifted palindromicity/log-concavity to a
public proof registry. **DIFFERENT**: no statement of the entry is in the record.

**Method.** Not applicable.

**Timestamps.** Record created 2026-12-10 23:09 UTC, after the first commit. No `parallel_note`.

**Corrections or contradictions.** None. No credit sentence owed; nothing was edited for this entry.

**Queries.** `nested binomial|468413` (25040500 only); `palindrom` + `binomial` (3 hits, unrelated);
`real-root` + `nested|binomial basis` (25040500; two unrelated).

**Proposed catalog lines.** None (no change).

---

## Additional records found

- **25035614** (Wave 5.6): same counterexample 254163; closer than the listed 25063796. Table C of
  `review/ZENODO-OVERLAPS.md` should point Wave 5.6 to 25035614 (created 10 Dec 2026, so table B
  if the headline is counted; the entry's infinite families are not in it).
- **24859346** (Wave 20.4): combinatorial proof of the continued fraction; no overlap with the
  entry's theorem.
- **25067709, Theorem 1** (Wave 27.8): answers arXiv:2612.06800 Problem 5.2, the subject of the
  entry's omitted archive section.
- **25034520** (related to Waves 27.8/22.7, created 10 Dec 2026): regular graphs with one medico
  vertex are hypercubes (arXiv:2612.06800 Problem 5.1); not an overlap with either entry.

## Suggested corrections to `review/ZENODO-OVERLAPS.md` (for the coordinator)

- Wave 15.7: record stronger in the size exponent ($1+2\gamma$ against $1+6\gamma$).
- Wave 5.6: replace 25063796 by 25035614; classification ENTRY-STRONGER (same 254163 counterexample).
- Wave 57.5: DIFFERENT; can be dropped from table C.
- Wave 13.4: the record also gives the unlimited-depth series that the catalog calls open.

## Summary

| ID | Record | Classification | Method | Record created (UTC) | vs first commit |
|---|---|---|---|---|---|
| Wave 3.7 | 25038504 | SAME-THEOREM | different | 2026-12-10 08:01 | after |
| Wave 1.1 | 24858577 | SAME-THEOREM (entry adds sharpness, second proof) | same as entry's §4 proof | 2026-12-05 09:51 | before |
| Wave 36.4 | 25038350 | SAME-THEOREM (entry adds joint law with R_n; record adds all moments) | same (variant for moments) | 2026-12-10 08:00 | after |
| Wave 15.7 | 25036636 | RECORD-STRONGER (smaller size exponent) | variant | 2026-12-10 07:04 | after |
| Wave 27.8 | 25067709 | SAME-THEOREM | variant (same argument, vertex order) | 2026-12-10 19:08 | after |
| Wave 22.7 | 25067709 | SAME-THEOREM | same | 2026-12-10 19:08 | after |
| Wave 20.4 | 24700524 | SAME-THEOREM (entry adds every y0 > 0) | same | 2026-12-01 00:51 | before |
| Wave 42.2 | 25038366 | SAME-THEOREM (entry has faster horizon error) | same (variant for n = 2 mean) | 2026-12-10 08:00 | after |
| Wave 59.2 | 25040500 | SAME-THEOREM | same | 2026-12-10 23:09 | after |
| Wave 2.3 | 24668302 | RECORD-STRONGER | different | 2026-11-30 05:34 | before |
| Wave 13.4 | 24668448 | PARTIAL-OVERLAP | different | 2026-11-30 05:38 | before |
| Wave 5.6 | 25035614 (listed: 25063796, DIFFERENT) | ENTRY-STRONGER | same | 2026-12-10 06:27 | after |
| Wave 43.8 | 24767679 | PARTIAL-OVERLAP | different | 2026-12-03 02:47 | before |
| Wave 57.5 | 25040500 | DIFFERENT | n/a | 2026-12-10 23:09 | after |
