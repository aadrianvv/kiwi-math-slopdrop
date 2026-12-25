# Prescribing Ehrhart coefficient functions and face indices together

Research draft, 12 December 2026. AI-assisted and unrefereed.

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r001.md)

> **Lean 4:** [`r001_ranked_closure`](../../formalization/KiwiLean/R001Closure.lean) packages the independent [two-way characterization](../../formalization/KiwiLean/R001/FullCharacterization.lean), [fixed-index period spectrum and minimal-index corollary](../../formalization/KiwiLean/R001/PeriodSpectrum.lean), exact face indices, and optional origin symmetry using actual positive-dilation lattice counts. The [strict 100-module cold replay](../../formalization/replays/check-r001-cold.sh) passed with 264 allowed-axiom reports; see the [exact scope](../../formalization/R001-SCOPE.md).

Write $L_P(k)=\sum_{i=0}^d c_i(k)k^i$ for the Ehrhart quasipolynomial of a full-dimensional rational polytope in $\mathbb R^d$. Put $f_i(k)=c_i(k)-c_i(0)$. The $i$-index $m_i(P)$ is the least positive integer $m$ such that every $i$-face of $mP$ has affine span meeting $\mathbb Z^d$.

**Theorem.** Fix $d\ge2$ and $1=m_d\mid m_{d-1}\mid\cdots\mid m_0$. For rational-valued functions $g_i$ on $\mathbb Z$, $0\le i<d$, the following conditions are necessary and sufficient for some convex rational $P$ with these exact indices and some **single positive integer** $N$ to satisfy $f_i=N g_i$ for all $i$.

* For $i\le d-2$, $g_i$ is $m_i$-periodic and $g_i(0)=0$.
* Writing $m=m_{d-1}$, we have
  $$
  g_{d-1}(k)=-\sum_{r=1}^{m-1} a_r\{rk/m\},\qquad a_r\in\mathbb Q_{\ge0},
  $$
  and the denominators of the $r/m$ with $a_r>0$ have lcm $m$. The empty lcm is one.

  (The functions $\{rk/m\}$ are not linearly independent, so this condition means that *some* such representation exists. The coefficient functions $c_i$ are periodic, hence defined on all of $\mathbb Z$; *clarification added in the verification campaign*.)

One may require $P=-P$. This describes the periodic parts up to scaling. The ordinary polynomial part and the least achievable scale are left open.

**Corollary.** For prescribed indices the possible least periods $p_i$ are exactly $p_d=1$, $p_{d-1}=m_{d-1}$ and arbitrary $p_i\mid m_i$ for $i\le d-2$. In particular the smallest possible individual indices for a period sequence, $m_i=\operatorname{lcm}_{j\ge i}p_j$, can all be attained together. Take $g_i(k)=1_{p_i\mid k}-1$ in the lower degrees and $g_{d-1}(k)=-\{k/m\}$. For convex rational polytopes this answers, relative to prescribed indices, the informal remark in the first paragraph of [Beck–Sam–Woods, §6](https://arxiv.org/abs/math/0702242) that the extent of period collapse below the top two coefficients is "still a mystery" (they pose no precise question there). Their further question concerning a particular simplex is separate.

**Necessity.** McMullen's period bound ([P. McMullen, *Lattice invariant valuations on rational polytopes*, Arch. Math. 31 (1978/79) 509–516](https://doi.org/10.1007/BF01226481), Theorem 6, as quoted in [McAllister–Rochais, Theorem 1.1](https://arxiv.org/abs/2601.22992): $c_i$ has period dividing $m_i$) gives the lower-degree conditions. The facet formula [Machado–Robins, Theorem 6.3](https://arxiv.org/abs/1912.08017) gives $f_{d-1}(k)=-\sum_F \operatorname{vol}^*(F)\{kb_F\}$, using primitive outer normals, support numbers $b_F$ and relative facet volumes. The facet index is the lcm of the denominators of the $b_F$. This is also the least period since the function vanishes exactly on multiples of that lcm. (That the least period of $c_{d-1}$ equals the facet index is [Beck–Sam–Woods, Theorem 3](https://arxiv.org/abs/math/0702242).)

## 1. Local pieces

We use the [Wave 3.7 convex grafting lemma and smooth corner construction](../../results/discrete-geometry-and-tilings/wave-3-7-ehrhart-all-convex-period-sequences/PROOF.md), Appendix and §§5–6. On a sufficiently large lattice host with sufficiently many smooth vertices we can perform finitely many disjoint operations. A cap with lattice base and a direction strictly relaxing all other facet inequalities contributes its Ehrhart function modulo ordinary polynomials. The cap survives intact on the outer side of its base plane, after an integral unimodular affine change. The connector has integral vertices. A direct cut at another smooth vertex, removing $\sum x_j<h$ in lattice orthant coordinates, contributes
$$
-\binom{\lceil hk\rceil+d-1}{d}.
$$
Its degree $d-1$ fluctuation is $-h^{d-1}\{-hk\}/(d-1)!$. Thus $h=1-r/m$ gives each desired generator with a positive rational factor. All new vertices from this cut have denominator dividing that of $h$. Throughout we allow nonnegative rational multiplicities, clearing denominators once at the end.

For $0\le i\le d-2$, set $n=d-i-1\ge1$. Choose integers $p>1$, $U\ge1$, $P_*=pU$ and $q\in\{1,P_*-1\}$ (the two choices are labelled $+$ and $-$). Use the cap
$$
x\in\mathbb R^n_{\ge0},\quad y\ge0,\quad s+P_*y/q\le U,\quad
0\le z_j\le 1+qU-P_*y\quad(1\le j\le i),\qquad s=\sum x_l.
$$
The base $y=0$ is integral. Taking $dy=-1$ and all $dx_l,dz_j$ sufficiently small and positive strictly relaxes every other facet. Since each fibre length is affine and positive, vertices project to vertices of the underlying simplex (interpolate the same fractional positions in the intervals). The only nonintegral vertices are those of the exposed $i$-cube over $y=q/p$, $x=0$. Its affine span has exact denominator $p$. Integer dilations $a$ coprime to $p$ preserve these assertions.

Here is an elementary count in place of a weighted cone formula. At dilation $k$ write $t=Uk$. For the plus sign sum over integer heights $h=y$ with $L=t-P_*h\ge0$. The summand is
$$
\binom{L+n}{n}(k+1+L)^i.
$$
For the minus sign first count over the larger simplex $s+y\le t$ with polynomial weight $(k+1+qt-P_*y)^i$, ignoring whether it is positive outside the cap. This sum is polynomial in $k$ by ordinary power summation. Subtract the excess, writing $h=t-s-y$. The excluded points satisfy $s<t-P_*h=L$, which already ensures $y\ge0$ for $h\ge0$. Thus the signed correction at each $h\ge0$ with $L\ge0$ is
$$
-\sum_{s=0}^{L-1}\binom{s+n-1}{n-1}(k+1+P_*s-L)^i.
$$
Both expressions are polynomials in $L,k$ of $k$-degree at most $i$ with respective leading coefficients
$$
A_+(L)=\binom{L+n}{n},\qquad A_-(L)=-\binom{L+n-1}{n}.
$$
By the Bernoulli difference formula, summing $L^j$ over these $h$ gives, modulo polynomials in $k$,
$-P_*^j B_{j+1}(\{k/p\})/(j+1)$. Consequently all fluctuations have period dividing $p$, vanish above degree $i$, and in degree $i$ equal, modulo constants,
$$
F_\pm(k)=-\sum_{j=0}^n [L^j]A_\pm(L)\frac{P_*^j}{j+1}B_{j+1}(\{k/p\}).
$$
Dilating by $a$ replaces this by $a^i F_\pm(ak)$.

## 2. All periodic functions from positive copies

Work modulo constants. For fixed $i$ and $p>1$, project $p$-periodic functions onto frequencies of exact order $p$ by the discrete Fourier transform. This is a rational projection in the original coordinates, since the set of frequencies is Galois stable. Its kernel is the sum of spaces of proper divisor periods, by grouping frequencies according to their exact orders. We show that the nonnegative rational cone of the projected caps above is the entire rational image.

First their **linear span** is full. Varying $U$ through $n+1$ positive integers separates the powers of $P_*$ by Vandermonde inversion. The first two coefficients of $A_+$ are nonzero. We therefore have in the span all unit translates of $B_1(\{k/p\})$ and $B_2(\{k/p\})$. We can use the odd sawtooth instead of $B_1$ by taking the odd part under $k\mapsto-k$.

For clarity, let $G=(\mathbb Z/p\mathbb Z)^\times$. For $b=1,2$ let $H_b$ denote the periodic Bernoulli function, using the midpoint value zero at integers for $b=1$. At an exact-order frequency $v\in G$, its normalized discrete Fourier coefficient is
$$
\widehat H_b(v)=-\frac{b!}{(2\pi\mathrm i)^b}
\lim_{R\to\infty}\sum_{0<|l|\le R,\ l\equiv v\bmod p} l^{-b}.
$$
This follows by sampling the symmetric Fourier sums of the Bernoulli function at the $p$ points. For a character $\chi$ of $G$ with $\chi(-1)=(-1)^b$, summing against $\chi(v)$ gives $-2b!L(b,\chi)/(2\pi\mathrm i)^b$. This is nonzero by the Euler product for $b=2$ and Dirichlet nonvanishing for $b=1$ (odd characters are nonprincipal). The unit translates permute these coordinates by the regular action of $G$. Thus every character line occurs in their complex span, proving full rational rank as well.

Next there is **no sign restriction**. Average each projected cap over the units, compensating the positive dilation factors $a^i$ by rational weights. This gives a constant vector on the exact-order frequencies. Its coordinate is rational by Galois symmetry. In its expression as a polynomial in $P_*$, the contribution from $B_b$ averages to zero for odd $b>1$ by parity, and for even $b$ the average is nonzero by the same Fourier formula with the trivial character. Hence the highest surviving power is the largest odd $j\le n$. Its coefficients for the two caps have opposite signs, since $[L^j]A_+>0$ and $[L^j]A_-<0$. For large $U$ these averages supply both signs of the invariant line. For any generator $v$, the negative of its unit orbit sum is therefore available. Adding all orbit terms except the identity gives $-v$. This proves the cone assertion.

Induction over divisors now realizes any rational $p$-periodic function modulo constants in degree $i$, using caps of denominators dividing $p$. First match the exact-order frequencies and then correct the kernel with proper divisors. We can insist that a cap of denominator exactly $p$ occurs, even for target zero, by including one first and solving for the residual.

## 3. Simultaneous construction and exact indices

After the direct cuts, process $i=d-2,\ldots,0$. The preceding contributions at degree $i$ have periods dividing $m_i$ by the divisibility chain. Apply §2 with $p=m_i$ to the remaining target, including an exact-denominator cap if $m_i>1$. For $m_i=1$ there is nothing to do. Clear all multiplicities together. To obtain central symmetry start with a cube centered at zero and create smooth vertices by paired opposite integral corner truncations after large integer dilations. Perform every final operation together with its negative at the opposite vertex. Reflection preserves the count, doubling the common scale.

Every specified cap cube remains a face since the polytope agrees locally with the cap near its outermost face and lies on the inward side of its supporting plane. Thus the $i$-index is a multiple of $m_i$ for $i\le d-2$. The facet index follows from the facet formula and the exact period already proved.

For the converse bound take a $j$-face. If it has an integral vertex there is nothing to check. If all vertices come from one operation, for a cut their denominators divide $m_{d-1}$, and for a cap they lie on its $i$-cube so $j\le i$ and their denominators divide $m_i\mid m_j$. Finally, if vertices come from different operations, the relative interior meets the unchanged region outside the closed disjoint corner neighborhoods. Indeed the relative interior is connected and approaches each such vertex. At that point the polytope locally equals the dilated lattice host, so the minimal face has the same affine span as the host's minimal face there (use the lineality space of the local tangent cone). This span contains a lattice point. These cases prove all upper bounds and finish the construction.

## Scope and comparison

For the broader question of prescribing entire coefficient functions see [McAllister–Moriarity, p. 2](https://arxiv.org/abs/1509.03680). The scaling and subtraction of constant terms in our theorem are important limitations. [McAllister–Rochais](https://arxiv.org/abs/2601.22992) discuss characterizing Ehrhart quasipolynomials and focus on coefficient periods. [McAllister](https://arxiv.org/abs/2002.03257), [Wave 3.7](../../results/discrete-geometry-and-tilings/wave-3-7-ehrhart-all-convex-period-sequences/PROOF.md) and [He](https://doi.org/10.5281/zenodo.25038504) treat period sequences. The minimal-index special case of the corollary also appears implicit in He's construction, §§3–5. In his piece of index $i$ the nonintegral vertices are confined to the translated $i$-cube of denominator dividing $p_i$. A face meeting the integral hull contains an integral point, by restricting its supporting functional to that hull. Any other face is confined to a single piece, so a $j$-face of this kind has $j\le i$ and index dividing $p_i$. McMullen's bound and index divisibility give the reverse divisibility for the lcm. We therefore do not claim priority for this special case. The present extension uses Wave 3.7's placement and two pyramid shapes. It replaces residue averaging over all arguments by the character calculation and a positive cone argument at each exact order. The new claims concern arbitrary residue values up to the stated equivalence and exact face indices, including symmetric realizations. A search of arXiv, recent Zenodo records and the local solved-conjectures comparison found no matching theorem. This search does not establish priority.

## Prior work and what is new

*Added in the verification campaign (2026-12); the paragraph above is the author's comparison and is kept.*

- **Question.** No source poses this exact statement. The general problem of determining which quasi-polynomials are Ehrhart quasi-polynomials is stated in [McAllister–Rochais](https://arxiv.org/abs/2601.22992) (Electron. J. Combin. 25(1) (2018) #P1.64, abstract and §1), and for polygons [McAllister–Moriarity, p. 2](https://arxiv.org/abs/1509.03680) call determining all coefficient functions "out of reach". The theorem answers a weakened form: periodic parts modulo constants and up to a common positive integer scale, together with the index sequence.
- **Necessity is classical.** McMullen (1978, Theorem 6): $c_i$ has period dividing $m_i$; the codimension-one formula of [Machado–Robins, Theorem 6.3](https://arxiv.org/abs/1912.08017) (stated for real dilations with $\bar B_1^+$; at integers it gives the displayed $f_{d-1}$); [Beck–Sam–Woods, Theorem 3](https://arxiv.org/abs/math/0702242): $c_{d-1}$ has least period equal to the $(d-1)$-index. Beck–Sam–Woods also realize every index chain with all McMullen bounds tight (as recalled in McAllister–Rochais, §1).
- **Construction ingredients that are not new.** The convex grafting lemma, the smooth-corner host and the corner-cut count are those of the repository's [Wave 3.7](../../results/discrete-geometry-and-tilings/wave-3-7-ehrhart-all-convex-period-sequences/PROOF.md) (Appendix, §§5–6); the two cap shapes are the two pyramids of Wave 3.7, §2 with wedge coordinates as in its §3. Analytic inputs: Faulhaber/Bernoulli difference formula, Fourier series of the periodic Bernoulli functions, $L(2,\chi)\ne0$ (Euler product) and $L(1,\chi)\ne0$ for nonprincipal $\chi$ (Dirichlet).
- **Period sequences.** Every period sequence $(p_0,\dots,p_{d-1},1)$ is realized convexly in Wave 3.7 and, by another construction, in Z. He, *Every Ehrhart coefficient-period sequence has a convex realisation*, Zenodo [10.5281/zenodo.25038504](https://doi.org/10.5281/zenodo.25038504) (record created 2026-12-10T08:01:56Z, before this draft became public). He's construction (§§3–5: one piece per period, nonintegral vertices on a translated $i$-cube over the shadow tip of denominator $p_i$, assembled with an integral hull) also attains the minimal indices $m_i=\operatorname{lcm}_{j\ge i}p_j$ by the argument in the paragraph above, although He does not state indices. That special case of the Corollary is therefore not claimed.
- **What this writeup adds.** Prescription of the periodic parts themselves (not only their periods), up to one common scale and modulo constants, for an arbitrary prescribed index chain, with exact indices and optionally $P=-P$; the necessary conditions are shown to be sufficient. The new ingredient is the cone argument of §2 (character computation plus the opposite-sign averaged caps) at each exact order, and the face-index bookkeeping of §3. Campaign search (December 2026: arXiv API, Zenodo API, web search, MathOverflow via web search) found no earlier or parallel work prescribing coefficient values or non-minimal indices; this is a negative search result, not a priority certificate.

## Reproducibility

*Added in the verification campaign (2026-12).* Role: `SANITY-ONLY`; the proof does not use the computation. Dependencies: Python 3 with SymPy (campaign replay: Python 3.13, SymPy 1.14). Command, from the repository root:

```
python3 self-posed/r001-ehrhart-coefficient-fluctuations/check.py
```

Expected output (about 1 s):

```
1152 residue polynomials agree in all claimed degrees
full rational ranks for periods 2 through 30
```

The first check counts the lattice points of the §1 caps directly by height (no complement trick) for $1\le n\le4$, $0\le i\le2$, $p\in\{2,3,5,6,8\}$, $U\in\{1,3\}$ and both signs, fits the constituent polynomial on each residue class exactly, and compares degrees $\ge i$ with $F_\pm$; it tests the cap alone, not the grafted polytope. The second checks the linear-span claim of §2 with the non-midpoint sawtooth; it does not test the sign (cone) argument.

**Finite checks.** From the repository root run `python3 self-posed/r001-ehrhart-coefficient-fluctuations/check.py` with SymPy. Direct height counts agree with the predicted fluctuations in degrees $i$ and above for 1,152 constituent polynomials. The Bernoulli translates with divisor periods have full rational rank modulo constants for every modulus from 2 through 30. The argument does not depend on these checks.
