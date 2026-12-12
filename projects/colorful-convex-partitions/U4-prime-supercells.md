# Slack rounding and twice-prime colorful partitions in 3D

> **Verification campaign (2026-12):** VERIFIED (as part of the three-dimensional count chain, group P1b) — [report](../../review/reports/p1b.md)

For every prime p and every k≥4, the Holmsen–Kynčl–Valculescu conjecture in R³ holds for 2p blocks of size k. This extends the prime-block method in the prior handoff. The key is that total fractional shortage strictly smaller than one can be rounded away.

## Prime-supercell criterion with slack

Let n=pq, p prime. After feasible mergers, suppose there are four colors with A heavy, |A|≥pq; all minority populations b,c,d are <pq, and their sum S is ≥2pq. Set T=S/p, H=T−q. If there is a threshold h such that

- h≥H and p(h−H)<1;
- lambda_X=ceil(|X|/h)−1 for each nonempty minority color X has lambda_X<p and the sum of the three lambda_X is at most 2p−2,

then the points admit p pairwise hull-disjoint supercells, each of size qk and feasible for q colorful blocks. Zero-sized colors can be omitted from the cap sum. This conclusion requires only an integer flow, not exact fractional feasibility.

### Step A: the Euler class calculation

Let G=C_p, W its reduced real permutation representation, and K the complex of partial assignments of one minority label per row, with the three stated column caps. The action is free because no column can occupy all p rows. Apply the cloning argument proved in [the prime theorem](02-prime-groups.md) with row cap one: each original column becomes its cap-many column-cap-one clones, and normalized lifting is well-defined over F_p. Allocate these clone columns to two ray types with at most p−1 clones in each type. Sending the two types to opposite rays is the a=1 case of the nonzero ray section proved there. Consequently e(W) vanishes on K/G.

### Step B: find convex supercells with the relaxed color bounds

Smooth each original point into a unit ball and add a vanishing positive background to the total measure on a fixed compact convex support. Use the continuous site-indexed power diagram partition giving equal total mass, as in [Karasev–Hubard–Aronov, §2](https://arxiv.org/abs/1306.2741). For each site configuration take the centered vector of A masses in W. In a cell i write m_i for its total minority mass. For each minority X mark excess above max(q,m_i−q,h). There is at most one positive marker in each cell: max(q,m_i−q)≥m_i/2. If a color has a positive marker in r cells, then r h<|X|, so r≤lambda_X.

If there is no configuration with both A deviations and all markers zero, the open sets where the A vector is nonzero and where the marker vector is nonzero cover the configuration space. After quotienting by C_p, the Euler class vanishes on the first by the tautological section and on the second by the normalized marker map to K/G and Step A. The relative cup product makes e(W)² zero on the configuration quotient. But e(W)² is nonzero there in dimension three by [Blagojević–Lück–Ziegler, Theorem 6.1](https://arxiv.org/abs/1207.2852): its degree is 2(p−1), strictly below the index ideal, and it is a nonzero polynomial generator power. This contradicts naturality.

Pass to a subsequence as ball radii and background mass tend to zero. The fractional assignment matrix converges; each point has mass 1, each cell total qk, A mass |A|/p≥q, and minority mass T. Marker bounds give each minority mass ≤max(q,T−q,h)=h. Pairwise separating planes also have limits, by compactness of unit normals and bounded offsets between nonempty supports. Any point carrying positive mass to a cell is on the corresponding closed side of each limiting plane.

### Step C: absorb a deficit of less than one

Each cell has capped total color mass at least 3q−(h−H). Indeed at most one minority can contribute to a deficit below 2q after truncating all minorities at q. In that case the capped minority sum is q+T−x with x≤h, and the shortfall is at most h−(T−q). A contributes q.

Use a directed flow: each point has source capacity 1, and may enter precisely those cell-color nodes where its limiting fraction is positive. Each cell-color can send at most q units through that cell's witness lane; all cell-color nodes can alternatively use the filler lane. Each witness lane has sink capacity 3q, and each filler lane capacity q(k−3). A cell's fractional allocations can send at least qk−(h−H): send up to 3q of the capped mass through witnesses, and q(k−3) via filler. All lanes together therefore carry strictly more than pqk−1. By integral max flow there is a flow of pqk, saturating all witness and filler lanes. This gives qk points per cell and capped sum at least 3q on the assigned colors. Finally all assigned points lie in the appropriate closed halfspaces, and an intersection between two assigned hulls would give an affine dependence among their disjoint subsets on their pairwise separating plane. General position precludes that. The criterion follows.

## Prime block count and twice-prime block count

Use [HKV, Lemmas 4 and 8](https://arxiv.org/abs/1602.02264) to merge to at most four colors. If at least two colors have ≥n points, merge the others into a third of ≥n by feasibility, and use [published discrete three-color equipartition](https://arxiv.org/abs/1705.03953). Otherwise A is the unique heavy class and the criterion applies as follows.

**q=1 (audit of the earlier prime draft).** Take h=S/p−1. If S=2p or 2p+1, the three caps sum at most S−3≤2p−2, using h≥1 and the integer populations. For S≥2p+2, strict caps give sum lambda < S/h ≤ 2p−2+4/(p+2)<2p−1 for p≥3. No hard profile exists at p=2. Thus h−H=0 and the earlier prime result follows.

**q=2 (new extension).** Write S=4p+j, j≥0, with b,c,d≤2p−1. For the unrelaxed h=2+j/p, the cap of a color of size 2f or 2f+1 is at most f−1 or f, respectively.

- j=0: the number of odd populations is 0 or 2; the cap sum is at most 2p−2.
- j=1: if fewer than three populations are odd, the same bound holds. If all three are odd, write them as 2f_i+1. The sum of the f_i is 2p−1. Set h=2+1/f_max. The largest cap drops by at least one, so the sum is ≤2p−2. Moreover p(h−H)=p/f_max−1<1 since f_max≥(2p−1)/3>p/2 for p>2.
- j=2: with no odd populations the bound holds. With two odd populations, to avoid a drop in either of their caps both corresponding f_i must satisfy f_i<p/2. Then each odd population is at most p and the third, even one is at most 2p−2, contradicting S=4p+2. Thus at least one cap drops and the bound holds.
- j≥3: for p≥3 the strict cap sum is <S/h=2p−pj/(2p+j)≤2p−1. The bound follows.

All caps are <p as each population is <2p and h≥2. The criterion produces p feasible two-block supercells. The two-block case with arbitrary k is a three-color reduction: treat every class of size ≥2 as one group and pair singleton classes; truncated sum ≥6 supplies at least three groups of size ≥2. Apply the published three-color theorem in each supercell. The remaining p=2 case is the previously proved four-block result, valid for every k≥4.

Thus twice every prime works. The rounding condition is strict: losing one full unit of witness capacity is not automatically repairable. In particular the simplest q=4,p=2 test for the eight-group profile (8k−16,6,5,5) would need threshold h≥5 rather than H=4 just to achieve the cap bound, which exceeds the permitted slack. This result does not fill the eight-group gap.

## Prior work and what is new

- **Not new.** Equal-mass site-indexed power diagrams ([KHA, §2](https://arxiv.org/abs/1306.2741)); the index of the configuration space ([BLZ, Theorem 6.1](https://arxiv.org/abs/1207.2852)); smoothing and flow rounding ([BRSZ, §§2–3](https://arxiv.org/abs/1705.03953)); profiles with at least two heavy colors (BRSZ Theorem 4 after merging); the two-group base (BRSZ via bundling). The vanishing of the Euler class on the capped marker complex is the a=1 case of the cloning lemma of [02](02-prime-groups.md).
- **New here.** The supercell criterion with total slack p(h−H)<1 and its application to n=2p, p an odd prime, k≥4: the single-heavy four-color profiles (heavy class plus three minorities below 2p with sum at least 4p), which are outside BRSZ Theorem 4 and Kano–Kynčl. No earlier source with this scope was found (see the report). The size-three case of twice-prime counts is in [U6](U6-factor-switching.md).
