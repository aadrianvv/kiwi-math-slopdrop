> **ID:** `Wave 14.7` · **Category:** Partial Theorem
> **Field:** Discrete geometry and tilings · **Source Year:** 2026
> **Target / Source:** [Equilateral sets in the geodesic l_p torus (Alon, OWR 2026 #7)](https://arxiv.org/abs/2606.03987)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/equilateral_torus_p2.py`](checks/equilateral_torus_p2.py), [`checks/equilateral_torus_subgroups.py`](checks/equilateral_torus_subgroups.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Alon (2026 v1) for prime-power examples and O(n log n) at p=1,2; retained scope is subgroup classification and sharp pi^2/4 constant.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-14-7.md)

---

# A sharp linear bound for equilateral subgroups of the geodesic l1 and l2 tori

**Scope.** Substantial partial result for Alon's linear-growth question: all finite subgroups for p=1 and p=2, including a sharp asymptotic constant and constructions exceeding 2n+1 in the unrestricted problem. It does not bound arbitrary equilateral sets from above or settle other exponents. Draft, not independently refereed.

**Theorem.** A finite equilateral subgroup G of (R/Z)^n in geodesic l1 satisfies |G| <= 1 + (pi^2/4)n. The coefficient is asymptotically best possible even for unweighted coordinates. An abstract nontrivial finite abelian G has such an embedding, in some dimension, exactly when every odd Sylow subgroup has rank at most two, or G is elementary abelian of odd prime exponent. The 2-primary subgroup is unrestricted.

More precisely, the proof gives the unique total width for each inverse pair of nontrivial characters, once the distance D is specified, allowing rational positive coordinate weights. In the unweighted model one clears denominators by scaling D and repeating coordinates.

## Fourier and inversion proof

Write A for the dual group; its cyclic subgroups are denoted K,H. Assign each coordinate's weight to its character, split equally between chi and -chi, with no split needed for a character equal to its inverse. The resulting even function w on nonzero characters gives the distance to the identity as F(x)=sum_chi w(chi) f(chi(x)), where f(t)=min_{j in Z}|t-j|. The circle Fourier coefficients at nonzero k are -1/(pi^2 k^2) for odd k and zero for even k (integration on the two linear pieces). The series converges absolutely. The equilateral condition is that every nontrivial Fourier coefficient of F is -D/|G|; the constant coefficient is then forced by F(0)=0.

For each nontrivial K, order m, look at Fourier equations for the generators psi of K. Only characters generating a cyclic H containing K enter. The diagonal block H=K is the multiplicative convolution matrix on (Z/m)^* with kernel -pi^-2 times sum_{k odd, k congruent u (mod m)} k^-2. On weights symmetric under inversion (here meaning chi to -chi, so units u to -u), the eigenvalues, up to complex conjugation, are -2/pi^2 times sum_{k>=1 odd, (k,m)=1} eta(k)/k^2 for even Dirichlet characters eta modulo m. The absolutely convergent Euler product has no zero factor and is nonzero (each factor differs from 1 by O(p^-2)). Therefore the diagonal blocks are invertible. Descending in subgroup inclusion gives uniqueness. Automorphisms of A given by multiplication by any unit modulo its exponent preserve the equations, so the unique coefficient is constant on the generators of each H. Reduction of units from the exponent to any divisor is surjective by the Chinese remainder theorem. Write y_H for the common value.

If r=|H|/m, the Fourier coefficient in a generator position of K is zero for r even. If r is odd, the exponents contributing from a given generator of H are r times the odd exponents in the corresponding residue class modulo m, and their sum scales by r^-2. The reduction of units from |H| to m has fibers of size phi(|H|)/phi(m). Summing over the generators of H and using sum_{k odd, (k,m)=1, k nonzero} 1/k^2=(pi^2/4) prod_{p|m, p odd}(1-p^-2) gives the equations

```math
\begin{aligned} \sum_{\substack{H\ge K\\ [H:K]\text{ odd}}} z_H &= \frac{4D}{|G|}\, b(m),\\ z_H &= y_H\,\frac{\varphi(|H|)}{|H|^2},\\ b(m) &= \frac{\varphi(m)}{m^2 \prod_{p\mid m,\; p\text{ odd}}(1-p^{-2})}. \end{aligned}
```

These equations, and their inversion below, are only used for nontrivial K. The poset for a fixed 2-primary part factors into the posets of cyclic subgroups of the odd Sylow groups. The intervals in a cyclic p-group are chains, so the Moebius value is zero for a p^2-or-higher index, -1 for a cover. Put b_p(1)=1 and b_p(p^a)=1/(p^{a-1}(p+1)) for a>=1, p odd. For K with Sylow components K_p, the unique solution is

```math
\begin{aligned} z_K &= \frac{4D}{|G|}\,\frac{\varphi(|K_2|)}{|K_2|^2}\prod_{p\text{ odd}} a_p(K_p),\\ a_p(J) &= b_p(|J|) - \sum_{L\text{ covers }J} b_p(|L|). \end{aligned}
```

For odd P of rank d, if J=0 the cover count is (p^d-1)/(p-1). If J is nonzero, it has no covers when a generator is not in pP, and exactly p^(d-1) when a generator is in pP. Indeed the p-root equation for a fixed generator has p^d solutions when solvable; each covering subgroup supplies exactly p solutions, all generators. Thus rank one yields all positive local factors; rank two yields zero exactly when J has a generator in pP, including J=0, and positive otherwise. Rank >=3 yields negative at J=0 and at nontrivial p-divisible generators. If such a rank occurs and G has another primary factor, choose a nontrivial K in that factor and choose generators outside pP at every *other* rank-two-or-larger odd prime, yielding exactly one negative factor. If there is no other primary factor and exponent >p, use a nonzero p-divisible generator. Both violate positivity. With G elementary abelian of odd prime exponent, only the discarded trivial K has a negative factor, so all others are positive. Conversely, in the allowed cases all weights are nonnegative rational multiples of D and hence give unweighted embeddings by scaling D. Equilateral positive distance makes the map injective.

## Linear bound and sharpness

In the rank-at-most-two case the support among characters consists of all characters whose component at every odd rank-two prime lies outside pP, with the trivial character excluded. Thus support size is at least |G| prod_{p odd}(1-p^-2)-1 = (8/pi^2)|G|-1. Each coordinate accounts for at most two support elements. More precisely, if any rank-two factor occurs, the trivial character is already absent, so 2n >= (8/pi^2)|G|; otherwise the support consists of all nonidentity characters and 2n >= |G|-1. The exceptional elementary abelian groups also have full nontrivial support.

For sharpness take G=prod_{p in S} (Z/p)^2 for a finite nonempty set S of odd primes. The support consists of all characters nonzero at every prime in S. They have the same order and the formula gives identical weights, so take one unweighted coordinate per inverse pair. Exactly |G|/n=2 prod_{p in S}(1-p^-2)^-1, which grows to pi^2/4. For S={3,5}, this gives an equilateral 225-point set in 96 dimensions. The support in this construction is unchanged by negation and inversion of the chosen representative does not affect a distance.

## Prior-work screen

- Alon, *Equilateral sets in the torus*, https://web.math.princeton.edu/~nalon/PDFS/equitor.pdf, asks the unrestricted linear question; see also OWR 2026 meeting report https://ems.press/content/serial-article-files/53597, problem 7.
- Ge, Xu and Zhou, https://arxiv.org/abs/2606.03987, Theorem 1.6 already has 2n+1 at odd prime powers for all p, and their next result improves the lower bound for certain varying p; the bound O(n log n) for fixed p=1 does not give our linear subgroup theorem. Do not claim the prime-power example itself.
- Equivalence to constant nonzero Lee-weight linear codes over Z/M is explicit: choose M as the exponent, encode each character value by its integer numerator modulo M. Wood's constant-weight classification and the odd-prime-power completion by Byrne and Weger (https://arxiv.org/abs/2112.06635) cover the corresponding prime-power-modulus restrictions; these are not novelty claims. A targeted screen did not locate the mixed-prime sharp asymptotic coefficient or the displayed general factorization. Mixed-modulus literature still to double-check before a final novelty label.

- **Verification campaign additions.** The source question is Alon's Question 7 in the Oberwolfach report *Combinatorics*, OWR Report 1/2026 (DOI 10.4171/OWR/2026/1), p. 71: "Is it true that, for every finite $`p\ge1`$, we have $`e(T_p^n)\le C_pn`$? Can it be true that moreover, if $`2n+1`$ is a prime, then $`e(T_p^n)=2n+1`$?", from N. Alon, *Equilateral sets in the torus* (the note linked above, which also conjectures linearity). The arXiv paper in the header link is Ge–Xu–Zhou, *Kusner's conjecture: exact values and linear bounds*, arXiv:2606.03987v1 (2 Jun 2026). The coding-theory references are: J. A. Wood, *The structure of linear codes of constant weight*, Trans. Amer. Math. Soc. 354 (2002) 1007–1026, whose abstract states that it determines exactly which modules underlie linear codes over $`\mathbb Z/N\mathbb Z`$ of constant Lee weight and of constant Euclidean weight, with a uniqueness theorem for virtual constant-weight codes (the full text could not be consulted in this review, so it is not known whether the mixed-modulus classification above, or the sharp constant, is already there); and E. Byrne, V. Weger, *Bounds in the Lee metric and optimal codes*, Finite Fields Appl. 87 (2023) 102151, arXiv:2112.06635, §6 (rank at most two for odd prime powers, after Wood; minimal-length constructions). Under the equivalence above, an equilateral subgroup for $`p=1`$ (resp. $`p=2`$) is a linear code of constant Lee (resp. Euclidean) weight with repeated coordinates allowed.
- **A consequence for the second part of Question 7.** For $`S=\{3,5\}`$ the construction gives 225 points in $`T^{96}`$, equilateral for both $`p=1`$ and $`p=2`$, and $`2\cdot96+1=193`$ is prime; so $`e(T_p^{96})\ge225>193`$ for $`p=1,2`$, and the equality asked about fails at $`n=96`$ for these two exponents. (Observation added in review; it is immediate from the verified example.)

## Short direct check of the mixed-prime construction

For a fixed nonzero x, at an active prime p (x_p nonzero) the dot product
with a uniformly sampled nonzero character has probability 1/(p+1) of zero
and p/(p^2-1) of each nonzero value. This law equals
[p^2/(p^2-1)] Uniform(C_p) minus [1/(p^2-1)] delta_0.
At inactive primes the value is zero. Expand the product of these signed
mixtures. A term with uniform factors indexed by J averages f on the
subgroup of odd order r=prod_{p in J}p; the average is (1-r^-2)/4 by
summing 1,...,(r-1)/2 twice. The constant parts sum to 1/4. The remaining
parts cancel because at each active prime the local factor is
[p^2/(p^2-1)]p^-2 - 1/(p^2-1)=0. Thus the mean distance per coordinate is
exactly 1/4, also after replacing inverse pairs by single coordinates.
This construction does not rely on the Fourier classification.

Replay: checks/equilateral_torus_subgroups.py verified 2,399 nonzero
differences by exact arithmetic in 14 groups (including the unique signed
solution in non-embeddable cases), and 7 orbit representatives for the
11,025-point example. In the 225-point example it verifies all 224 nonzero
differences, each sufficing for every pair with that difference.

## The same sharp bound and classification also hold at p=2

Replace f by f^2, so the common value in the Fourier equations is D^2,
where D is the geodesic l2 distance. Its circle Fourier coefficient at
k nonzero is (-1)^k/(2 pi^2 k^2), by integrating t^2 over [-1/2,1/2].
The proof of diagonal-block invertibility is unchanged in outline:
for an even order m, primitive exponents are odd, and the eigenvalue
is a nonzero constant times L(2,eta); for odd m, the alternating Dirichlet
series is [eta(2)/2 - 1]L(2,eta), also nonzero. Uniqueness and symmetry
again reduce the unknowns to z_H.

Let m=|K|, u the odd part of m, s its 2-part, and
A(m)=prod_{p|m}(1-p^-2). The sum of 1/k^2 over all signed nonzero primitive
exponents modulo m is (pi^2/3) A(m). The same sum with sign (-1)^k
is minus this for even m, and minus half of it for odd m.
For an index r=|H|/m odd, signed contributions are scaled by r^-2
as before; for even r signs are always positive and one must use the
unsigned sum. Thus the equations are

```math
\sum_{\substack{H\ge K\\ [H:K]\text{ odd}}} z_H - c(s)\sum_{\substack{H\ge K\\ [H:K]\text{ even}}} z_H = \frac{D^2}{|G|}\, B(s)\prod_{p\text{ odd}} b_p(|K_p|),
```

where c(1)=2, c(s)=1 for s>=2, B(1)=12, and B(s)=8 phi(s)/s^2 for s>=2.
The factors b_p were defined above. For each fixed cyclic 2-primary K_2,
invert the odd cyclic-subgroup poset to obtain

```math
z_{(K_2,J)} - c(|K_2|)\sum_{H_2>K_2} z_{(H_2,J)} = \frac{D^2}{|G|}\, B(|K_2|)\prod_{p\text{ odd}} a_p(J_p).
```

If K_2 is trivial, this is required only for nontrivial J; otherwise
it holds for all J. This causes no boundary issue since an upward
inversion interval starting at a nontrivial subgroup never includes
the trivial subgroup. Descending in the 2-primary cyclic poset shows
that z_(K_2,J) equals the odd product times a strictly positive rational
multiple of D^2. The support and sign analysis, sharp bound, and
classification are therefore the same as for p=1. The proof gives
rational squares of weights, or unweighted repeated coordinates
once D^2 is scaled.

For the sharpness examples the same coordinates work: the average of
f^2 on an odd cyclic group of order r is (1-r^-2)/12 (sum of consecutive
squares), so the signed-mixture cancellation gives mean f^2 equal to
1/12 for each nonzero difference. In particular 225 points in 96
dimensions, and the entire mixed-prime sequence, work simultaneously
for p=1 and p=2.

Independent p=2 replay: checks/equilateral_torus_p2.py verified 2,021
nonzero differences exactly, including all 224 nonzero differences of
the 225-point construction. The p=2 upper baseline is also O(n log n)
by Ge–Xu–Zhou Theorem 1.5, for arbitrary sets.

## Reproducibility (verification campaign)

From this directory: `python3 checks/equilateral_torus_subgroups.py` (about 0.5 s; prints the five unweighted examples and ends `2399 exhaustive nonzero difference checks; 11025 points in 4608 unweighted dimensions, 7 orbit checks`) and `python3 checks/equilateral_torus_p2.py` (about 0.8 s; it imports the first script, which reruns and reprints its output, then prints `p=2 verified 2021 exact nonzero differences`). The second script must be run with `checks/` on the import path (as above, or `cd checks`); `python3 -I` fails with `ModuleNotFoundError`. Standard library only. Both scripts evaluate the closed-form weights of the solution formula in exact arithmetic, check their signs against the stated classification, and check that the resulting distances are constant on all nonzero differences of the listed groups; the 11,025-point case checks one difference per order, justified by transitivity. The computation is SANITY-ONLY: the proofs above do not use it.
