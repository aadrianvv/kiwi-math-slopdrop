> **ID:** `Wave 49.6` · **Category:** Self-Posed Follow-Up
> **Field:** Discrete geometry and tilings · **Source Year:** —
> **Target / Source:** [Self-posed research target](https://mathoverflow.net/q/350931)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check-toroidal-ribbon-parity.py`](checks/check-toroidal-ribbon-parity.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Scope & Prior-Work Credit:** Self-posed variant on the plain m×n torus (edges glued without shift). Planar parity: Pak (2000), Moore–Pak (2002); 3×3 toroidal counterexample: MO 350931 comments. The poser's own torus has a shift; for that cylindric setting the height-parity question is treated in Alexandersson–Kantarci Oğuz (2023, §5). New here: the d-periodicity theorem on plain tori, odd-height constructions and the prime-power classification.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-49-6.md)

---

# Toroidal ribbon height parity is controlled by Fourier twists

**49.06, exact follow-up to [Alexandersson's 2020 ribbon-tiling question](https://mathoverflow.net/questions/350931/tiling-rectangle-with-trominoes-an-invariant).** The planar parity theorem is known. The toroidal assertion as posed is false, with a $`3\times3`$ counterexample already given in the comments. Here we give a sharp dimension criterion for every odd prime-power ribbon length on tori with both dimensions at least the ribbon length, and a Fourier obstruction for all odd lengths. Neither the old counterexample nor the planar parity is scored as new. The question's author added in a comment (22 Jan 2020) that the torus he has in mind is not the plain gluing but carries a shift; that cylindric setting is studied in [Alexandersson–Kantarci Oğuz, *Cylindric Schur functions*, arXiv:2311.07382](https://arxiv.org/abs/2311.07382), §5 (Theorem 23, Corollary 24: the total height parity is tiling-independent for good pairs and for inner-strict cylindric diagrams; Example 18: it can vary in general). The plain torus treated here is a different, self-posed variant.

Take an $`m\times n`$ toroidal square grid, $`m,n\ge2`$. A length-$`k`$ ribbon, $`k>1`$ odd, is a path of $`k`$ distinct cells with successive steps east or north, taken modulo the periods. The parity of its height is the parity of its north steps (equivalently: measure its height in a lift to the plane). When both dimensions are at least $`k`$, this agrees with the parity of the number of rows met minus one. For a tiling write $`V_j`$ for the total number of north steps at position $`j`$ in its paths. Set $`B_0=0,\ B_j=V_j-V_{k-j}`$ for $`1\le j<k`$, and $`d=\gcd(k,m,n)`$.

**Theorem.** $`B_j`$, viewed as a sequence on $`\mathbb Z/k`$, is $`d`$-periodic. In particular every tiling has even total height if $`d=1`$. If $`k\mid m,n`$, both parities occur. Thus for an odd prime $`p`$, among tileable tori, an odd height sum occurs if and only if both dimensions are divisible by $`p`$. For an odd prime power $`k=p^a`$ with $`m,n\ge k`$ and $`k\mid mn`$, both parities occur exactly when $`p\mid m,n`$. We also give an arithmetic sufficient condition for the other composite lengths; their mixed cases are not claimed in full.

## Twisted signed-area addition

Lift a toroidal tiling to the plane. Lifts of the ribbons are ordinary east/north ribbon polyominoes, hence disks, and partition the plane: distinct cells within a tile have distinct images by hypothesis. Let $`K`$ be the boundary edge graph of this plane cell decomposition, viewing each entire ribbon as a single face. It is connected, and its face boundaries generate its finite cycles: adjoining these faces is just the planar square complex with the internal edges of each ribbon erased.

Take $`\zeta=e^{2\pi i a/k}`$, for $`1\le a<k`$. Give a horizontal edge from $`(x,y)`$ to $`(x+1,y)`$ increment $`+\zeta^{x+y-1}`$, and a vertical edge from $`(x,y)`$ to $`(x,y+1)`$ increment $`-\zeta^{x+y-1}`$. Reverse traversal negates the increment. These are the Moore–Pak edge increments on tile boundaries, with east/south positive. A unit cell has oriented boundary sum $`2\zeta^{x+y-1}(1-\zeta)`$; along a length-$`k`$ ribbon its cell indices $`x+y`$ are consecutive. The tile boundary sum is therefore zero. By the cycle statement there is a complex coordinate $`F(v)`$ at each boundary vertex, given by integrating increments along a path from any fixed base vertex. It is path-independent.

There are constants $`A,C`$ with

```math
F(v+(m,0))=\zeta^m F(v)+A,\qquad
F(v+(0,n))=\zeta^n F(v)+C.
```

Indeed, each deck shift rescales the edge increments by its corresponding unit complex number, and the graph is connected. The associated affine isometries commute, since the shifts do; one may equivalently use $`(\zeta^m-1)C=(\zeta^n-1)A`$. If either multiplier is not 1, the corresponding isometry has a unique fixed point, which the other isometry must also fix. Place this common fixed point at the origin. Both deck actions are now rotations, possibly one identity.

Proposition 3.3 of [Moore–Pak, *Ribbon Tile Invariants from the Signed Area*](https://www.math.ucla.edu/~pak/papers/MoorePak.pdf) identifies the signed area of each developed tile boundary as a common nonzero multiple of $`\sum_{j=1}^{k-1} e_j\sin(2\pi a j/k)`$, where $`e_j\in\{0,1\}`$ indicates its north step. The harmless factor/sign depends on using indicators rather than $`\{\pm1\}`$ step encodings; $`\sum_{j=1}^{k-1}\sin(2\pi a j/k)=0`$. The geometric step that passes this identity to a torus is important: for any oriented boundary edge $`uv`$, its twice-area contribution $`\mathrm{Im}(\overline{F(u)}F(v))`$ is **unchanged by deck shifts in the centered coordinates**. Hence it is well-defined on an oriented torus edge orbit, and its reversed contribution is negative. In the sum of once-around boundaries of one tile per orbit, the two sides at every boundary edge orbit cancel. Thus the sum of developed signed areas is zero whenever at least one of the multipliers is not 1. Simple summation of a planar area invariant would not justify this when increments twist across the seams.

We obtain $`\sum_j V_j\sin(2\pi a j/k)=0`$ whenever the order of $`\zeta`$ does not divide $`d`$. The Fourier transform of $`B`$ at $`a`$ is exactly $`2i`$ times this sine sum (taking the character with the positive exponent). Its support is therefore contained in the frequencies $`a`$ divisible by $`k/d`$. Fourier inversion implies $`B_{j+d}=B_j`$. If $`d=1`$, this and $`B_0=0`$ force $`V_j=V_{k-j}`$, so all north steps sum to an even integer. For odd $`k`$, the total north-step parity is the parity of the number of even-height-in-rows ribbons asked about in the source.

## Explicit odd tilings whenever both dimensions are multiples of k

The $`k\times k`$ base torus has one ribbon starting at each cell with $`x+y=0\bmod k`$. Give all the ribbons the same $`k-1`$ step sequence with exactly one north step. After $`j`$ steps the translated starts cover the whole $`j`$-th diagonal exactly once. Hence these $`k`$ ribbons partition the torus and their north-step sum is $`k`$, odd.

To increase the width by $`k`$, insert $`k`$ columns at a vertical seam. At each crossing, insert the $`k`$ new cells in the crossing row between its adjacent original cells. A path with $`t`$ crossings becomes a length-$`(t+1)k`$ path and splits into $`t+1`$ paths of $`k`$ cells. Each cut falls in the corresponding enlarged crossing step: the original step had index $`j\in[0,k-2]`$, and earlier insertions shift its index by a multiple of $`k`$, so the $`k`$ added edges at this index include the cut. The severed edges are horizontal, hence the north-step sum does not change. At most one ribbon crosses at a given row. Each unused new row segment receives one horizontal $`k`$-ribbon. To increase the height by $`k`$, insert rows in exactly the transposed way: at every crossing this inserts $`k`$ north steps and removes one on splitting, adding $`k-1`$, even. Every unused new column segment receives a vertical $`k`$-ribbon, also of even height. Thus repeated seam insertions preserve odd parity and give all dimensions that are multiples of $`k`$. Straight horizontal $`k`$-ribbons give the even tiling on these tori. More generally, for odd prime $`p`$ an area divisible by $`p`$ is always tileable by straight ribbons in the dimension divisible by $`p`$; if area is not divisible, it is not tileable.

## Odd prime powers, and a sufficient condition for other odd lengths

Assume $`m,n\ge k,\ k\mid mn,\ d>1`$. Temporarily subtract $`k`$ from each even dimension, to obtain positive odd $`m',n'`$. This preserves divisibility by every divisor of $`k`$; in particular both dimensions remain at least $`d`$. We can use the seamless extension above to restore the dimensions afterward.

On the smaller torus let $`s(x,y)=x+y\bmod d`$, a homomorphism, and $`r=k/d`$. For $`1\le u<d`$, take a step word of **length $`d`$** with $`u`$ east and $`d-u`$ north steps and choose its last step so that $`d-u-\mathbf 1_{\mathrm{last=N}}`$ is odd. Both choices of last step exist. Put $`v=(u,d-u)\in\ker s`$. If its order is divisible by $`r`$, partition each coset of $`\langle v\rangle`$ in $`\ker s`$ into consecutive blocks of $`r`$ elements along $`v`$. Start a ribbon from the first element of each block. Follow the step word $`r`$ times, dropping its very last step, giving a path of $`k`$ cells. Translating all the blocks by the $`j`$-step prefix for $`0\le j<d`$ covers level $`s=j`$ exactly once. Hence this is a tiling by distinct-cell ribbons. Each ribbon uses $`r(d-u)-\mathbf 1_{\mathrm{last=N}}`$ north steps, odd because $`r`$ is odd, and their number $`m'n'/k`$ is odd.

The sufficient condition on the smaller odd torus is therefore existence of a $`u\in[1,d-1]`$ with

```math
\frac{k}{d}\ \biggm|\ \mathrm{lcm}\left(
\frac{m'}{\gcd(m',u)},\,\frac{n'}{\gcd(n',d-u)}\right).
```

For $`k=p^a`$ and $`d=p^b>1`$, take $`u=d-1`$. Both step counts $`u`$ and $`d-u=1`$ are prime to $`p`$. The condition follows from $`p^{a-b}\mid\mathrm{lcm}(m',n')`$, since $`p^a\mid m'n'`$ and $`d=\gcd(p^a,m',n')`$. Seam insertion restores the original torus and preserves parity.

For even parity, take any factorization $`k=a_0b_0`$ with $`a_0\mid m,\ b_0\mid n`$, obtained by distributing each prime exponent of $`k`$; this works for all odd $`k`$ with $`k\mid mn`$. On the $`(a_0,b_0)`$ quotient torus follow a path that goes east $`a_0-1`$ times on each row, then north once to the next row, with the next row starting at the previous endpoint's column. This visits every quotient cell exactly once, using $`b_0-1`$ north steps, even because $`k`$ is odd. Its translates from all cells of the kernel of reduction modulo $`a_0,b_0`$ tile the original torus.

## Prior work and what is new

- Planar parity and the sine invariants: I. Pak, *Ribbon tile invariants*, Trans. Amer. Math. Soc. 352 (2000) 5525–5561; C. Moore and I. Pak, *Ribbon tile invariants from the signed area*, J. Combin. Theory Ser. A 98 (2002) 1–16 (Proposition 3.3: signed area $`2\sum_k a_k\sin(2\pi ka/n)`$ for $`\pm1`$ step labels; Proposition 3.4: additivity over a tiling of a simply connected region).
- Torus with plain gluing: the 3×3 counterexample is in the comments of MO 350931 (Ville Salo, 22 Jan 2020).
- Cylindric (shifted) tori, which is the setting the source's author had in mind: Alexandersson–Kantarci Oğuz (2023), §5, as quoted above. Their invariant is a pairing count on the boundary word, not a signed area, and their setting is not the plain torus.
- The diagonal step-word construction is related to Trotter–Erdős, J. Graph Theory 2 (1978) 137–142.
- New here: transporting the signed-area identity to the plain torus through the commuting affine holonomy (centred at a common fixed point), the resulting $`d`$-periodicity of $`B`$ with $`d=\gcd(k,m,n)`$, the odd-height tilings for $`k\mid m,n`$, and the classification for odd prime-power $`k`$ with $`m,n\ge k`$.

## Novelty and checks

Moore–Pak §3 and Pak’s original ribbon invariants establish the planar ingredients; the [public Lean proof for the precise rectangle problem](https://github.com/lefttosolve2/open-math-agents/pull/25707) formalizes the planar $`k=3`$ result only. Its source file was checked separately from the dashboard. The $`3\times3`$ toroidal failure was known from the original question’s comments. The new candidate is the holonomy/Fourier theorem and full prime-power classification for dimensions at least the ribbon length; searches for toroidal versions of signed area, ribbon height parity and the exact dimension condition did not show a matching theorem. The origin may be centered because of commuting affine deck rotations, not merely because the torus is compact.

The diagonal-periodic step word is related to [Trotter–Erdős's directed torus Hamiltonicity criterion](https://doi.org/10.1002/JGT.3190020206). Here only order divisible by $`k/d`$, rather than a Hamiltonian orbit on the full torus, is needed, and the truncation parity and multiple-crossing seam operation are part of the argument. Exact replay: 150 expanded odd torus tilings, 26 exhaustive small parity checks, and 250 prime-power constructions.

**Replay (verification campaign, 2026-12).** Role: SANITY-ONLY — the proof does not use the computation. `python3 checks/check-toroidal-ribbon-parity.py` (standard library only, about 15 s) builds the odd tilings of §2 for k = 3, 5, 7, 9, 11, 15 on k·a × k·b tori (a, b ≤ 5) and checks partition and odd parity, enumerates all ribbon tilings of small tori (k = 3, 5, area ≤ 42) and checks that both parities occur exactly when k divides both sides, and checks the prime-power construction of §3 on 250 tori. Expected output:

```
150 expanded odd-torus tilings and 26 exact small-torus parity enumerations verified.
250 prime-power tori verified, including partially shared divisors and multiple seam crossings.
```
