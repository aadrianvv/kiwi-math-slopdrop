---
id: P1a
rank: 5
path: projects/colorful-convex-partitions/02-prime-groups.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NEW-EXTENSION — extends HKV Conj. 3 known cases (BRSZ 2019 Thm 4 for m=d, Kano–Kynčl Thm 4 for k=d, m=d+1) to every m for prime n
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none (03-generic-power-diagrams.md depends on 02); external: BLZ Thm 6.1, KHA §2 / Kantorovich–Brenier–McCann, HKV Lemma 4
summary: The prime-group proof of HKV Conjecture 3 (every d≥2, k≥d, feasible palette, n=p prime) and its generic single-power-diagram corollary check line by line; only expository additions were needed.
---

# P1a — Prime-group colorful partition theorem (02) and generic regular corollary (03)

## 1. Statement reviewed

**02.** Let $`p`$ be prime, $`d\ge2`$, $`k\ge d`$, and $`X\subset\mathbb R^d`$ a colored set of $`kp`$ points in general position (every $`\le d+1`$ points affinely independent), with stocks $`c_i`$ satisfying $`\sum_i\min(c_i,p)\ge dp`$ (equivalently, by HKV Lemma 4, $`X`$ admits some partition into $`p`$ d-colorful $`k`$-sets). Then $`X`$ has a partition into $`p`$ d-colorful $`k`$-sets with pairwise disjoint convex hulls. This is HKV Conjecture 3 (arXiv:1602.02264, p. 2) for $`n=p`$, all $`m`$.

**03.** If moreover $`X`$ is *generic* (every square minor of the matrix with rows $`(e_i-e_j)\otimes(x,1)`$, $`x\in X`$, $`i\ne j`$, that is not identically zero as a polynomial is nonzero at $`X`$; a dense open condition), the partition can be taken strictly regular: one power diagram whose open cells contain the groups.

## 2. Proof read

**Count criterion (README common step, now inlined in 02).** Necessity/sufficiency checked; equivalence with HKV Lemma 4 inequality (1) checked ($`\sum\min(c_i,n)=kn-\sum_{c_i>n}(c_i-n)`$). OK.

**Arithmetic (threshold) lemma.** Rechecked every line by hand: greedy values nondecreasing (a decrement only raises the next value at its own index) ⇒ $`z_i\le t`$ and remaining next values $`\ge t`$; $`t\ge1/(p-2)\ge1/(p-1)`$ whenever a decrement occurs ($`p=2`$ never decrements); $`m>r`$ from $`m(p-1)\ge S\ge pr`$; $`\sum_J(x_i-1)=p+B-1`$ from the stopping equality; $`e_i+1\ge t(x_i-1)`$ on $`J`$; $`tB\le\sum_J e_i+|J|-t(p-1)\le\sum_Je_i+m-r`$ (uses $`|J|=m-r+1`$, $`t(p-1)\ge1`$); identity $`pz_i=e_i+(p-x_i)z_i`$; $`\sum_ie_i+m-r=S-rp=j`$. OK. Independently implemented and checked on 171,839 profiles (see §6).

**Branches.** $`\ge d`$ heavy colors: merge to $`d`$ classes of size $`\ge p`$ (I added "keep $`d-1`$ heavy colors, merge the rest"). Exactly $`d-1`$ heavy: light total $`S\ge p`$. Otherwise $`r=d-\#\text{heavy}\ge2`$ and $`S\ge pr`$. OK. Merging safe (distinct merged colors ⇒ distinct original colors). OK.

**Test map.** I wrote it out explicitly: heavy balancing vectors in $`W_p^{\oplus(d-r)}`$ (they sum to zero since each heavy color has exact total mass $`c_i`$), light markers $`(x_{\ell,i}-h_i)_+\cdot(r-\sum\min(x_{\ell,i'},1))_+`$. Row cap $`r-1`$ (positive marker needs $`x>h_i\ge1`$; $`r`$ such colors kill the shortage) and column cap $`b_i=x_i-1`$ (fewer than $`c_i/h_i=x_i`$ cells can exceed $`h_i`$ since total mass is $`c_i`$). OK. Continuity/equivariance of site-indexed equal-mass power diagrams: KHA §2, Theorem 2.1 and the remark after it ("essentially uniquely determined and depend continuously"). OK.

**Freeness of K.** A nonempty invariant simplex would contain a full column orbit ($`p`$ vertices) against $`b_i<p`$; prime order ⇒ any nontrivial element generates $`C_p`$. OK; same for the clone complex (cap 1).

**Averaged clone chain map.** Checked the chain-map identity explicitly: a lift of $`\sigma\setminus v`$ ($`v`$ in column $`i`$, $`n_i`$ vertices of $`\sigma`$ there) has $`b_i-n_i+1`$ extensions, and $`\#\mathrm{lifts}(\sigma)=\#\mathrm{lifts}(\sigma\setminus v)\cdot(b_i-n_i+1)`$; falling factorials with factors $`\le b_i<p`$ are units mod $`p`$. Augmentation preserved; equivariant. The transfer of the vanishing of $`e^a`$ from $`K'`$ to $`K`$: any augmented equivariant chain map $`C_*(K)\to P`$ (free resolution) computes the map $`H^*(BC_p)\to H^*_{C_p}(K)`$, so $`\mathrm{Index}(K')\subseteq\mathrm{Index}(K)`$ exactly as for a genuine equivariant map. OK.

**Explicit section on the clone complex.** Checked: tensor $`\sum_\ell\pi(e_\ell)\otimes v_\ell=0`$ iff all $`v_\ell`$ equal; nonnegative representations w.r.t. $`a+1`$ rays with only relation $`\sum u_t=0`$ differ by multiples of $`(1,\dots,1)`$; rows with $`\le a`$ vertices have a zero coefficient; total weight 1 ⇒ common vector nonzero ⇒ some type positive in all $`p`$ rows ⇒ $`p`$ distinct clones of one type, but $`\le p-1`$ per type (allocation possible because $`\sum b_i\le r(p-1)=(a+1)(p-1)`$). OK. Sharpness sanity (by hand): $`p=2,a=1`$ with three cap-one columns gives a hexagon with antipodal action, where $`w_1\ne0`$ — the cap-sum bound cannot be relaxed.

**Index argument.** $`U_1=\{\Phi_H\ne0\}`$, $`U_2=\{\Phi_L\ne0\}`$ open invariant; $`e^{d-r}\in\mathrm{Index}(U_1)`$, $`e^{r-1}\in\mathrm{Index}(U_2)`$; product property ⇒ $`e^{d-1}\in\mathrm{Index}(F(\mathbb R^d,p))`$ if no zero. BLZ Theorem 6.1: $`\mathrm{Index}_{\mathbb Z/p}F(\mathbb R^d,p)=H^{\ge(d-1)(p-1)+1}`$; $`e^{d-1}`$ has degree $`(d-1)(p-1)`$ and is nonzero ($`e=((p-1)/2)!\,t^{(p-1)/2}`$ up to unit for odd $`p`$, $`e=t`$ for $`p=2`$). Contradiction. Edge cases $`r=d`$ ($`U_1=\emptyset`$) handled by the text. OK.

**Limit and witnesses.** Light cell mass tends to $`S/p`$ (I added the bound: within $`\beta`$ of $`S/p`$). Markers vanish at limiting masses by continuity. Positive shortage ⇒ all $`x_i\le h_i`$, at most $`r-1`$ exceed one, excess $`\le j/p`$ ⇒ capped mass $`\ge r`$: contradiction. Heavy masses $`c/p\ge1`$. So capped mass $`\ge d`$ per cell. OK.

**Rounding.** Flow network rechecked (I added an upper-capacity formulation: witness lane capacity $`d`$, filler lane $`k-d`$, fractional flow of value $`kp`$ saturating all sink arcs; integral max flow). This is BRSZ's method (§§2–3). OK.

**Power-diagram intercept compactness (re-check of the earlier "repair").** The bisector offsets are bounded because every cell has limiting mass $`k\ge1`$, hence an eligible point, on each side: $`u_\nu\cdot x\le b_\nu+\varepsilon_\nu`$ for $`x`$ eligible for $`\ell`$ and $`u_\nu\cdot x'\ge b_\nu-\varepsilon_\nu`$ for $`x'`$ eligible for $`\ell'`$. Subsequence limit $`(u,b)`$ weakly separates the eligible sets. Sound; written out in the file. Weak separation + general position ⇒ disjoint hulls (at most $`d`$ affinely independent points on the hyperplane; a convex combination landing on the boundary hyperplane uses only points on it). OK.

**03.** Gordan's alternative; infeasibility iff a circuit of rows has a one-signed dependence; circuits and Cramer signs are determined by vanishing/signs of minors of $`M(X)`$; at generic $`X`$ these are locally constant. Representatives in ball ∩ open cell are strictly realised by the stage-$`\nu`$ diagram; for late $`\nu`$ they are in the neighbourhood of constancy. OK. The lexicographic combination $`Mf_i+g_{ij}`$ is correct for finite inputs. The original sentence "the same upgrade applies to the partial composite results" was not verified by me for any specific file; I scoped it to proofs having the two stated features (no claim withdrawn, wording made conditional).

## 3. Edge cases and hypotheses

- $`p=2`$: no decrements; argument works but the case is already a consequence of BRSZ Thm 4 (merge singleton classes in pairs).
- $`d=2`$: BLZ Thm 6.1 needs $`d>1`$; fine; already known (HKV Thm 1 + Lemma 8).
- $`r=d`$ (no heavy color): only $`U_2`$; fine. $`b_i=0`$ columns: no vertices. $`m`$ arbitrary.
- General position is used only in the final hull-disjointness step; genericity in 03 is strictly stronger and is stated as such.
- $`k\ge d`$ follows from feasibility.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| HKV, arXiv:1602.02264, Conj. 3, Lemma 4, Lemma 8, Thms 1, 2, 5, 7 | problem statement, count criterion, known cases | opened and read (pp. 1–6) |
| Blagojević–Lück–Ziegler, arXiv:1207.2852, Thm 6.1, Thm 8.3, §6.1 | index of $`F(\mathbb R^d,p)`$; monotonicity/product properties | opened and read (§6.1–6.2, §8.1) |
| Karasev–Hubard–Aronov, arXiv:1306.2741, §2 Thm 2.1, Thm 1.10 | equal-mass site-indexed power diagrams, continuity | opened and read |
| Blagojević–Rote–Steinmeyer–Ziegler, arXiv:1705.03953, Thm 4, Lemma 5, §3 | $`m=d`$ case for all $`n`$; ball smoothing + flow rounding | opened and read (§§1–2) |
| Kano–Kynčl, arXiv:1503.06856, Thm 4 | $`k=d`$, $`m=d+1`$ known case | opened and read (abstract, §1) |
| Blagojević–Palić–Soberón–Ziegler, arXiv:1710.05118, Thms 1.3–1.6, 2.1–2.2 | related continuous results, affine-arrangement test spaces | opened and read (§§1–2) |
| Roldán-Pensado–Soberón survey, arXiv:2010.00478, §3.2 | status of the conjecture | opened and read §3.2 |
| Aurenhammer–Hoffmann–Aronov 1998 (DCG) | power diagrams with prescribed capacities | not opened (standard; KHA §2 cited instead for the statement used) |
| Jojić–Vrećica–Živaljević / Jojić–Panina–Živaljević (cited in PRIORITY.md) | context only, not used | not opened |

## 5. Prior work

Queries: web search "Holmsen Kynčl Valculescu conjecture colorful islands disjoint convex hulls prime number of parts" and "Kano Suzuki conjecture rainbow simplices disjoint colored point sets proof arXiv"; arXiv API: `abs:colored AND abs:islands`, `abs:"colored point sets" AND abs:"convex hulls"`, `abs:"d-colorful"`, `abs:colorful AND abs:equipartition`, `abs:Holmsen AND abs:conjecture AND abs:colored`, `abs:"convex partition" AND abs:colored AND abs:prime`, `abs:"colored point set" AND abs:"disjoint convex"`; Semantic Scholar citation lists of HKV (arXiv:1602.02264) and BRSZ (arXiv:1705.03953) — 12 and 11 citing works, none claiming new cases of Conjecture 3 (latest: arXiv:2610.27956, planar necklaces); GitHub repository search (unauthenticated) "colorful convex partitions", "Holmsen Kyncl Valculescu": 0 results (code search not available unauthenticated).

Closest: BRSZ Thm 4 ($`m=d`$, every $`n`$); Kano–Kynčl Thm 4 ($`k=d`$, $`m=d+1`$); HKV ($`d=2`$; $`k-1=m=d`$); BPSZ (continuous analogues, prime powers, number-of-measures conditions that do not give capped witness counts); survey (2020) lists the conjecture as open otherwise.

Classification **NEW-EXTENSION**: the prime case is new exactly for odd primes $`p`$, $`d\ge3`$, palettes with at most $`d-2`$ classes of size $`\ge p`$ and not reducible to the Kano–Kynčl case (e.g. $`p=3,d=3,k=3`$, stocks $`(2,2,2,2,1)`$ — an open case of the Kano–Suzuki conjecture). The method combines known tools (BLZ index, KHA power diagrams, BRSZ rounding); the threshold lemma, thresholded marker test map and clone chain-map vanishing are the new ingredients. Prime powers are not covered (caps up to $`n-1\ge p`$; see P1f/19). The 03 corollary: NO-EARLIER-MATCH, minor.

## 6. Reproducibility

No theorem-critical computation (none was bundled). Added, both SANITY-ONLY, standard library:

- `checks/check-prime-threshold-lemma.py` — independent exact implementation of the greedy; checks properties (1), (2), caps $`<p`$ and the capped-mass consequence on every light profile with ($`p\le11,r\le3,j\le8`$) and ($`p\le7,r\le5,j\le6`$). Output `threshold lemma verified on 171839 stock profiles, grid [(11, 3, 8), (7, 5, 6)]`, 7–22 s. (A first attempt with $`p\le13,r\le4`$ was too slow and was stopped; the grid was reduced.)
- `checks/check-prime-groups-small-cases.py` — brute force of the theorem's conclusion on 160 random general-position instances with $`n=3`$, $`d=3`$, profiles $`k=3:(2,2,2,2,1),(2,2,2,1,1,1)`$; $`k=4:(2^6),(5,2,2,2,1)`$; exact hull-disjointness test. All pass, ~2–5 s.

Both commands, outputs and times are in the Reproducibility table of 02.

## 7. Changes made

- f177c05 [P1a] Add sanity checks for the prime-group threshold lemma and small cases
- 8344aba [P1a] Make the prime-group proof self-contained and credit prior work
- 68ec620 [P1a] State the generic regular corollary precisely and scope its reach

No mathematical repairs; additions are definitions, an explicit formula for the test map, an index-language restatement, and written-out details of steps the text compressed (intercept bound, flow capacities, light-mass limit).

## 8. Open gaps and coordinator requests

No open gaps.

Requests (shared files, read-only for me):

1. `projects/colorful-convex-partitions/AUDIT.md`, table "Exact checks on this edition": append rows
   `| check-prime-threshold-lemma.py | SANITY-ONLY: greedy threshold lemma of the prime proof on 171,839 light profiles. |`
   `| check-prime-groups-small-cases.py | SANITY-ONLY: brute-force n=3, d=3 instances (incl. Kano–Suzuki profile (2,2,2,2,1)) admit colorful hull-disjoint partitions. |`
2. `projects/colorful-convex-partitions/README.md`, "Integral rounding" paragraph: replace "take unit normals with bounded offsets for the separators of the smoothed cells" by "take unit normals for the separators of the smoothed cells; their offsets are bounded because each cell has a positively eligible point on each side (see [02](../../projects/colorful-convex-partitions/02-prime-groups.md))".
3. RANKING/catalog: no scope or status change. Suggested credit wording for P1a: "Prime case of HKV Conjecture 3 (all d≥2, k≥d, palettes); new beyond BRSZ 2019 Thm 4 (m=d) and Kano–Kynčl Thm 4 for odd p, d≥3, ≤d−2 heavy colors; uses BLZ Thm 6.1, KHA §2, BRSZ rounding."
4. Cross-entry: the README's "Further … composite" entries (U4, U8, 05, …) that invoke the 03 regular upgrade should be checked by part β against the two features now stated in 03.
