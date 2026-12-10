> **ID:** `Wave 20.8` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2026
> **Target / Source:** [Kuo-Han Ku, arXiv:2606.12880, §5.1 ff.](https://arxiv.org/abs/2606.12880)
> **Verification Status:** 🟡 Partial Lean 4 coverage of this entry. Ku 5.1 (including the quantitative grid bound), 5.3, 5.4 and the explicit ternary counterexample to 5.6 are checked. The extra torus optima and the sharp ternary exponential rate are also checked. The general fixed-alphabet limit via density Hales–Jewett is not formalized. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Scope & Prior-Work Credit:** C5.1 and C5.3 are one transferred question (counted once); qualitative C5.6 high-dimensional limit follows from density Hales–Jewett (2012). Retained scope: modular one-excess/two-hit, exact k=6 torus, and quantitative ternary bounds.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-20-8.md)

---

# A modular obstruction, a torus counterexample, and the high-dimensional density limit

## Statement and setup (added in verification)

All definitions are those of Ku, [arXiv:2606.12880v1](https://arxiv.org/abs/2606.12880) §2. For $`k\ge2`$ a *$`k`$-line* of $`\mathbb Z^d`$ is a set $`p+[0,k-1]\vec d`$ with $`p\in\mathbb Z^d`$ and $`\vec d\in\{-1,0,1\}^d\setminus\{0\}`$ (Definition 2.2). On the standard board $`[\ell_1]\times\cdots\times[\ell_d]`$ the $`k`$-lines are those contained in the box; on the toric board $`\prod_i\mathbb Z/\ell_i`$ they are the images of all such sets. A *configuration* $`S\subseteq B`$ satisfies $`|L\setminus S|\ge2`$ for every $`k`$-line $`L`$; *saturated* means inclusion-maximal (Definition 2.4); $`D(k,B)`$ is the maximum of $`|S|/|B|`$ over saturated configurations (Definition 2.6), which equals the maximum over all configurations because a configuration of maximum size is saturated; $`D(k,\mathbb Z^2)=\lim_{\ell\to\infty}D(k,[\ell]^2)`$ (Definition 2.7, Propositions 2.8–2.9). On the $`k\times k`$ torus the $`k`$-lines are exactly the $`4k`$ level sets of $`x`$, $`y`$, $`x+y`$, $`x-y`$ modulo $`k`$. The four conjectures of Ku §5.1, quoted from v1 (p. 20–21):

- **Conjecture 5.1.** For every $`k\in3\mathbb N`$, $`D(k,\mathbb Z^2)<1-\frac2k`$.
- **Conjecture 5.3.** (Restatement of Conjecture 5.1) For every $`k\in3\mathbb N`$, there is no subset $`A\subseteq(\mathbb Z/k\mathbb Z)^2`$ satisfying $`|L\cap A|=2`$ for every axis-parallel or diagonal line $`L`$.
- **Conjecture 5.4.** For every $`k\in3\mathbb N`$, there is no subset $`A\subseteq(\mathbb Z/k\mathbb Z)^2`$ with $`|A|\le2k+2`$ satisfying $`|L\cap A|\ge2`$ for every axis-parallel or diagonal line $`L`$.
- **Conjecture 5.6.** For every $`k\in\mathbb N_{\ge2}`$ and $`d\in\mathbb N`$, $`D(k,[k]^d)=1-\frac2k`$.

Ku shows (§5.1.1, using his Theorem 3.8 and Lemma 3.2) that for each $`k\in3\mathbb N`$ the three statements $`D(k,\mathbb Z^2)<1-2/k`$, $`D(k,(\mathbb Z/k)^2)<1-2/k`$, and "no $`A`$ as in Conjecture 5.3" are equivalent, and that $`D(k,\mathbb Z^2)<1-2/k`$ forces $`D(k,\mathbb Z^2)\le1-2/k-1/(2k^2-k)`$ (Corollary 3.9). A hole set $`A`$ is the complement of a configuration.

**Theorem (what is proved below).**
1. For every $`k\in3\mathbb N`$ there is no $`A\subseteq(\mathbb Z/k)^2`$ with $`|A|\le 2k+1`$ meeting every torus $`k`$-line at least twice. In particular Conjectures 5.3 and 5.1 hold, with $`D(k,\mathbb Z^2)\le1-2/k-1/(2k^2-k)`$.
2. Conjecture 5.4 is false. As literally stated it already fails at $`k=3`$ (Ku notes $`D(3,(\mathbb Z/3)^2)=1/9`$, i.e. an 8-hole set); the explicit 14-hole set below shows it also fails at $`k=6`$, and bundled witnesses show it fails at $`k=9,12,15,18`$. Consequently $`D(6,(\mathbb Z/6)^2)=22/36`$.
3. Conjecture 5.6 is false: for each fixed $`k\ge3`$, $`D(k,[k]^d)\to0`$ as $`d\to\infty`$; for $`k=3`$, $`\binom d{\lfloor d/2\rfloor}3^{-d}\le D(3,[3]^d)\le(2/3)^d`$, so $`D(3,[3]^3)\le 8/27<1/3`$ already, and in fact $`D(3,[3]^3)=6/27`$. (For $`k=2`$ the conjectured value $`0`$ is trivially correct.)

**Source:** Kuo-Han Ku (2026), [Monochromatic k in a row](https://arxiv.org/abs/2606.12880), §5.1. A feasible configuration contains at most $`k-2`$ points of any $`k`$-line, so its complement hits every $`k`$-line at least twice. Maximal configurations and all feasible configurations have the same maximum density: a maximum feasible one is automatically saturated.

**Full draft answers.**
- Conjecture 5.1 is true, as is its equivalent Conjecture 5.3: for every $`3\mid k`$, $`D(k,\mathbb Z^2)\le1-2/k-1/(2k^2-k)`$.
- The stronger torus size conjecture 5.4 is false already at $`k=6`$. However, $`2k+1`$ holes never suffice on the $`k\times k`$ torus when $`3\mid k`$.
- The hypercube conjecture 5.6 is false. For each fixed $`k\ge3`$, $`D(k,[k]^d)\to0`$ as $`d\to\infty`$. At $`k=3`$ one has the explicit bounds $`\binom d{\lfloor d/2\rfloor}/3^d\le D(3,[3]^d)\le(2/3)^d`$; in particular the exponential rate is exactly $`2/3`$, and already $`D(3,[3]^3)=2/9<1/3`$.
- No claim is made about Conjecture 5.2, the comparison between the infinite grid and the torus, or the characterization of minimum-density saturated configurations.

## 1. Torus: adapt Pólya's modular square identity

Put $`n=k`$ with $`3\mid n`$. In $`(\mathbb Z/n)^2`$ the four line families are the level sets of $`x,y,x+y,x-y`$. Let $`S_2=\sum_{i=0}^{n-1} i^2=n(n-1)(2n-1)/6`$. If a set of holes $`A`$ meets each line exactly twice, then each of the four coordinates over A has square sum $`2S_2`$ modulo n. However

```math
(x+y)^2+(x-y)^2=2x^2+2y^2
```

gives $`4S_2\equiv8S_2\pmod n`$, or $`4S_2\equiv0\pmod n`$. Since $`4S_2/n=2(n-1)(2n-1)/3`$ is not integral, this is impossible. (Details: the square of a residue class modulo n is a well-defined class, and each value $`0,\ldots,n-1`$ of each of the four linear forms occurs exactly twice on A, so each square sum is $`\equiv2S_2`$; summing the identity over A gives the congruence. If $`3\mid n`$ then $`(n-1)(2n-1)\equiv(-1)(-1)=1\pmod 3`$, so $`2(n-1)(2n-1)/3\notin\mathbb Z`$.) The method is the classical modular obstruction for toroidal queens (Pólya), applied to this explicit multiplicity-two question. By Ku's Theorem 3.8, the torus obstruction implies the asserted strict grid bound; no new local-to-torus reduction is needed.

In fact suppose there are $`2n+1`$ holes and each line is hit at least twice. In each family the n lines partition the torus, each line carries at least two holes and the total is $`2n+1`$, so there is exactly one level with a third point; denote the four corresponding excess levels by $`a,b,c,d`$ in the order $`x,y,x+y,x-y`$. Since the baseline first moment $`2\sum_{i=0}^{n-1}i=n(n-1)`$ vanishes modulo n, first moments give $`c=a+b,\ d=a-b\pmod n`$. The excess square contributions themselves then cancel in the displayed square identity. The same impossible $`4S_2\equiv0`$ remains. Any smaller set is already excluded by the size-$`2n`$ case and the line lower bound.

For $`n=6`$, take the following 14 holes, grouped by the first coordinate in order $`0,\ldots,5`$:

```math
\{0,4\},\quad \{2,3\},\quad \{0,1\},\quad
\{4,5\},\quad \{1,3\},\quad \{0,1,2,5\}.
```

The four occupancy vectors, in order, are

```math
(2,2,2,2,2,4),\quad (3,3,2,2,2,2),\quad
(2,3,2,2,3,2),\quad (2,2,2,2,3,3).
```

Each has minimum two, refuting Conjecture 5.4 away from the trivial $`n=3`$ example. (At $`n=3`$ the conjecture as printed is already false: any two points of $`(\mathbb Z/3)^2`$ lie on a common 3-line, so a configuration has at most one point and its complement is an 8-hole set meeting every line at least twice; Ku records $`D(3,(\mathbb Z/3)^2)=1/9`$ himself. The surrounding text of Ku §5.1.1 suggests $`k\in3\mathbb N\setminus\{3\}`$ was intended; the $`n=6`$ witness refutes that version too.) In particular $`D(6,(\mathbb Z/6)^2)=22/36`$ by the earlier impossibility of 12 or 13 holes. The attached replay also verifies explicit witnesses with exactly $`2n+2`$ holes for $`n=9,12,15,18`$; these finite cases are not claimed for arbitrary n.

## 2. Hypercubes: density Hales–Jewett and the ternary exponent

A combinatorial line in $`[k]^d`$ varies all its designated coordinates together through $`1,\ldots,k`$ while fixing the rest. It is a $`k`$-line under the paper's Definition 2.2 (direction in $`\{0,1\}^d\setminus\{0\}`$). (Indeed for a set $`I\ne\emptyset`$ of active coordinates the combinatorial line is $`p+[0,k-1]\mathbf 1_I`$ with $`p_i=1`$ on $`I`$, which lies in $`[k]^d`$.) A configuration contains at most $`k-2`$ points of each such line, so every feasible configuration is combinatorial-line-free. For every fixed $`k\ge3`$, the density Hales–Jewett theorem (Furstenberg–Katznelson, *J. Anal. Math.* 57 (1991) 64–119; combinatorial proof by D. H. J. Polymath, [*Ann. of Math.* 175 (2012) 1283–1327](https://annals.math.princeton.edu/2012/175-3/p06), Theorem 1.4) states that for every $`\delta>0`$ and $`d\ge d_0(k,\delta)`$ every subset of $`[k]^d`$ of density at least $`\delta`$ contains a combinatorial line; hence $`D(k,[k]^d)\to0`$ as $`d\to\infty`$. This refutes the proposed positive constant $`1-2/k`$, without needing to turn an unconstrained monochromatic line into a line of the selected color.

For $`k=3`$ use the alphabet $`\{0,1,2\}`$. For a point x put $`M(x)=\{i:x_i=1\}`$. If distinct x,y have $`M(x)=M(y)`$, they differ only by 0 versus 2 and so are the endpoints of a geometric 3-line in the cube. Any feasible set, containing no pair from a 3-line, has at most one point of each middle support. This gives the upper bound $`2^d`$ points. For the lower bound take all ternary words with exactly $`\lfloor d/2\rfloor`$ coordinates equal to 1 and all other coordinates equal to 0. Distinct such words have incomparable middle supports. In any geometric 3-line the two endpoints have equal middle support, whereas the middle point has strictly larger middle support than the endpoints. Hence the selected words never occupy two points of a single line. This gives the claimed binomial lower bound, and by Stirling both bounds have the same dth-root density limit $`2/3`$.

For d=3 the additional finite identity $`D(3,[3]^3)=6/27`$ is verified by an exact exhaustive independent-set recursion in the bundled replay [`checks/check_ku_density.py`](checks/check_ku_density.py). It uses no numerical assumptions or solver verdicts.

## Prior work and what is new

- **Transfer torus → grid:** Ku, Theorem 3.8 / Corollary 3.9 and the equivalence discussion in §5.1.1 (arXiv:2606.12880v1). Used verbatim; nothing new.
- **Modular square-sum obstruction:** G. Pólya, "Über die ‚doppelt-periodischen' Lösungen des n-Damen-Problems", in W. Ahrens, *Mathematische Unterhaltungen und Spiele* II, 2nd ed., Teubner 1918, pp. 364–374 (no toroidal n-queens solution when $`3\mid n`$). The torus lines here are exactly the toroidal-queen lines; the multiplicity-two and one-excess versions are a direct adaptation of Pólya's argument.
- **High-dimensional limit:** an immediate consequence of the density Hales–Jewett theorem (Furstenberg–Katznelson 1991; Polymath 2012, Theorem 1.4). The $`k=3`$ bounds are elementary (one point per "middle support"; a middle layer of the Boolean lattice as construction).

What this writeup adds: the observation that Pólya's argument settles Ku's Conjectures 5.1/5.3 (and the $`2k+1`$-hole strengthening), the explicit 14-hole witness on the $`6\times6`$ torus (Ku reports only that an exhaustive search gives $`D(6,(\mathbb Z/6)^2)<2/3`$, without the value or a witness) and the $`k=9,\ldots,18`$ witnesses refuting Conjecture 5.4, the remark that DHJ refutes Conjecture 5.6, and the two-sided $`k=3`$ rate $`2/3`$. Searches (arXiv listing and full-text search for the paper title and its conjecture statements; "toroidal queens exactly two per line"; general web search) found no earlier resolution; this is a negative search result, not a priority certificate.

## Reproducibility

- [`checks/check_ku_density.py`](checks/check_ku_density.py) (Python 3 standard library; < 1 s) verifies the five torus witnesses in [`checks/torus_hole_witnesses.json`](checks/torus_hole_witnesses.json), the congruence $`4S_2\not\equiv0\pmod n`$ for $`3\mid n<350`$, and $`D(3,[3]^3)=6/27`$ by exhaustive clique search over all 27 points. The witness verification is **THEOREM-CRITICAL** for the refutation of Conjecture 5.4 (the 6×6 witness is also checkable by hand from the occupancy vectors above); the congruence loop is **SANITY-ONLY** (the proof is the one-line computation in §1); the exhaustive $`D(3,[3]^3)=6/27`$ computation is THEOREM-CRITICAL only for that exact value — the refutation of Conjecture 5.6 at $`(k,d)=(3,3)`$ already follows from the bound $`8/27<1/3`$.
- [`checks/verify_witnesses_from_definition.py`](checks/verify_witnesses_from_definition.py) (added in verification, **SANITY-ONLY**) re-verifies the witnesses independently by enumerating every toric $`k`$-line $`p+[0,k-1]\vec d`$ straight from Ku's Definition 2.2 rather than via the four level-set families.
- Exact commands and expected output: [`checks/REPLAY.md`](checks/REPLAY.md).
