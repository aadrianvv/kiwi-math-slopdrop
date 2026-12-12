> **ID:** `Wave 42.2` · **Category:** Result on Externally Posed Problem
> **Field:** Analysis, probability and optimization · **Source Year:** 2023
> **Target / Source:** [MathOverflow 453553](https://mathoverflow.net/q/453553)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/random-matrix-walk-replay.py`](checks/random-matrix-walk-replay.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits the 2023 MO 453553 comments for n=2 zero escape (lattice-walk recurrence) and the Katznelson-count heuristic for n≥3; retained scope is the n=2 infinite mean, rigorous positive escape for n≥3, and the finite-horizon recurrence with error bound.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-42-2.md)

---

# Escape from singularity in the incremental random-matrix walk

**Theorem.** Start from (I_n), and at each step increase one uniformly selected entry by one. Let (τ) be the first singular time, with value (+∞) if no such time occurs. Then (𝔼τ= +∞) for every (n). The probability of escaping forever is (1) for (n=1), (0) for (n=2), and strictly between (0) and (1) for every (n ≥ 3). For (n ≥ 3) its value is given by the exact finite-horizon recurrence below with an error (O_n(L^{1-n/2}(log L)^{C_n})) at horizon L. This addresses [MO453553](https://mathoverflow.net/questions/453553), with the full expectation and a qualitative classification plus convergent evaluation of the escape probability; no elementary closed form for the intermediate probabilities is claimed.

## A singular-count bound uniform under large common translations

Fix n. If all entries lie in intervals of radius at most R around a common real number u, with additional shifts of size at most R allowed, the number of singular integral matrices is
```text
 O_n(R^{n^2-n}log(2R)),
```
uniformly in u. Subtract the first row from every other row. The difference rows now have entries (O_n(R)); the first row still lies in a shifted box of side (O_n(R)).

If the difference matrix has rank at most (n−2), [Katznelson's rectangular fixed-rank count](https://doi.org/10.1090/S0002-9939-1994-1169034-3) (Y. R. Katznelson, *Integral matrices of fixed rank*, Proc. AMS 120 (1994) 667–675: for n > m > k the number of n×m integer matrices of rank k in a ball of radius T is ≍ T^{kn}) gives at most (O_n(R^{n(n-2)})) choices of difference matrices (apply the bound to the transpose if necessary). There are (O_n(R^n)) first rows, giving the claimed order without the logarithm.

If the differences have rank (n-1), their hyperplane has a primitive integer normal v, unique up to sign, with (0 < |v| ≤ C_n R^{n-1}) by the cofactor formula. Its integral lattice (Λ=v⊥ ∩ ℤ^n) has covolume (|v|) in that hyperplane, since v is primitive. In this case (Λ) contains (n-1) independent difference vectors of length (O_n(R)). In any shifted box of side (O_n(R)) it has (O_n(R^{n-1}/|v|)) points: use the bounded-diameter fundamental parallelepiped of the sublattice spanned by those difference vectors, count each coset by volume in the enlarged hyperplane ball, and sum over the index of that sublattice. The first row of a singular matrix must lie in the same hyperplane, so for fixed v there are (O_n((R^{n-1}/|v|)^n)) choices of all n rows after subtraction. Summing in dyadic shells, each with (O_n(T^n)) integer normals of length at most T, gives the logarithm. The translation of the original box was not assumed bounded by R.

## Escape in dimensions three and higher

Use independent unit-rate Poisson clocks for the entries, so the embedded jump chain is precisely the original walk. From (KI_n), at time t, each entry has point probabilities at most (C(1+t)^{-1/2}). For all large t, with probability (1-O_n(t^{-D})) for any fixed requested D, all the entries lie within (C_D(√(t log(t+2))+log(t+2))) of their respective means, by Poisson concentration. Apply the uniform singular-count bound with (u=t) and (R=C_D(√(t log(t+2))+log(t+2))+K). For
```text
 T_K=K^2/(log K)^4,     t ≥ T_K,
```
one has (R ≤ C√t · (log(t+2))^2) uniformly for large K. Thus the probability of occupying the singular set at time (t ≥ T_K) is dominated by (C_n t^{-n/2}(log(t+2))^{C_n}+O_n(t^{-D})). For n≥3 its integral from (T_K) to infinity tends to zero as (K→∞). The probability of ever being singular after (T_K) is at most (n^2) times that integral: at the first singular time after (T_K), conditional on that stopping time being finite, the expected subsequent holding time in the current singular state is (1/n^2). This includes the case that the process is already singular at (T_K), by memorylessness.

Before (T_K), write (M_t=KI_n+tJ+E_t), where J is the all-ones matrix and the entries of (E_t) are centered Poisson martingales. The smallest singular value of (KI_n+tJ) is at least K. By the martingale maximal inequality, the probability that some error entry has magnitude at least (K/(2n)) at any time up to (T_K) is (O_n(T_K/K^2)=o(1)). On its complement the error operator norm stays at most (K/2), so there is no singularity. Hence the walk started from (KI_n) escapes with probability tending to one. Starting at (I_n), a prescribed finite sequence of diagonal increments reaches (KI_n) while staying nonsingular, with strictly positive probability. This proves positive escape. Conversely two increments at positions (1,2) and (2,1), in that order, make the leading 2×2 block all ones, with identity on the remaining block; there is positive probability of a hit.

For the exact value, let (a(M)) count histories of shifts from (I_n) to a matrix M that have avoided singularity. Set (a(I_n)=1), set (a(M)=0) on singular matrices, and otherwise use (Σᵢⱼ a(M-E_{ij})), with predecessors outside the nonnegative-increment region assigned zero. Let (A_L) sum (a(M)) at increment total L. The escape probability is (lim_{L→∞} A_L/n^{2L}). For (K=1) the same occupancy bound applies from large t. Put (T=L/(2n^2)). The probability that the Lth Poisson jump has occurred before T is exponentially small in L; other singular hits after discrete time L occur in continuous time ≥T and are bounded by the occupation integral. This gives the error claimed in the theorem, not just an unquantified monotone limit.

## Dimension two: almost sure hit, but infinite mean

The almost sure hit is the argument already in the source comments: ((M_{11}-M_{12},M_{22}-M_{21})) is a simple symmetric two-dimensional lattice walk, recurrent; when both differences become zero the columns are equal.

For the expectation write the matrix entries as a,b,c,d and define
```text
 S=a+b+c+d,     X=a-b-c+d,     R=a+b-c-d,     C=a-b+c-d.
```
Then (4 det M=SX-RC). Under the original law the increments of X and R are independent Rademacher bits, and the increment of C is their product. First start at (KI_2), so (S_0=X_0=2K), (R_0=C_0=0). Tilt X by the Doob transform of simple random walk killed at zero, using the harmonic function (h(x)=x) on positive integers. Call the tilted law Q; retain an independent Rademacher sequence for the R increments so that the C increments remain the products. For any length-L event on positive X paths, the original probability is its Q-expectation weighted by (X_0/X_L).

We show that, for K large, under Q the following holds at all steps with probability at least (3/4): (X_j>D log(S_0+j)) and both (|R_j|,|C_j| ≤ √(D(S_0+j) log(S_0+j))). Take D a fixed large constant. Conditional on the entire X path, either R or C separately is a symmetric walk, so the two latter violations have total probability (O(S_0^{1-D/2})) by tail bounds and summation. For X, it stays above K deterministically through K steps. For subsequent times use dyadic blocks ([2^k K,2^{k+1}K]). Under Q the probability to ever hit threshold h from position x>h is at most (h/x), by the nonnegative martingale (1/X) or its supermartingale at the boundary. Also (E_Q[1/X_t] = P_{X_0}(τ_0>t)/X_0 ≤ C/√(t+1)), by the reflection estimate for the original one-dimensional walk ((τ_0) denotes its zero time). Therefore the probability of a low X in a given block is at most (C D log(S_0+2^{k+1}K)/√(2^k K)), and the sum is (O(log K/√ K)). This proves the assertion. On the resulting event the determinant stays positive.

Under Q, (E_Q[X_L^2]=X_0^2+3L), from its up/down probabilities ((x±1)/(2x)). With Q-probability at least (3/4), (X_L ≤ 2√(X_0^2+3L)). Intersect this with the good event and use the change of measure. It gives an original survival probability at least (X_0/(4√(X_0^2+3L))) for every L (weakening the constant if desired). The sum over L diverges. The same fixed diagonal-increment path as above reaches (KI_2) from (I_2) with positive probability while staying nonsingular; hence the mean from (I_2) is infinite as well. In dimension one the walk never hits.

## Prior work and what is new

The source already gives dimension-two recurrence (comment by user 1001, 28 Aug 2023: the pair (M_{11}−M_{12}, M_{22}−M_{21}) is a recurrent planar walk), and Amitay explicitly suggested Katznelson's exponent and union bound for n≥3, citing [Y. R. Katznelson, *Singular matrices and a uniform bound for congruence groups of SL_n(ℤ)*, Duke Math. J. 69 (1993) 121–136](https://doi.org/10.1215/S0012-7094-93-06906-2) (singular integer matrices with entries bounded by T number ≍ T^{n²−n} log T, for boxes centred at the origin). The translated-box count above follows Katznelson's lattice/normal-vector counting; the Poisson embedding, the Doob h-transform of the killed walk by h(x)=x and the occupation-time/strong-Markov hitting bound are standard tools. That heuristic did not address the large common drift, escape from the specified initial state, or the mean in dimension two. We credit those starting observations; the uniform translated-lattice bound, escape from a large identity and transfer back, finite-horizon tail control, and the dimension-two infinite-mean argument are the claimed additions. No earlier proofs of these complete statements were located in the question, by exact-target searches, or in public proof repositories. No independent priority certification is implied.

Zenodo record (added in the verification campaign, 11 December 2026): the same theorem is stated in Z. He, *Singularity avoidance and infinite mean times for the matrix increment walk*, Zenodo [10.5281/zenodo.25038366](https://doi.org/10.5281/zenodo.25038366) (record created 10 December 2026, after this collection's public release), Theorem 1: $`\mathbb E\tau=\infty`$ for every $`n`$, and the escape probability is 1, 0 and strictly between 0 and 1 for $`n=1`$, $`n=2`$ and $`n\ge3`$. The route is the same in outline (a translation-uniform count of singular integer matrices obtained by subtracting one row, a Poisson clock embedding, survival up to a large multiple of the identity; for $`n=2`$ a positive-quadrant survival bound of order $`(1+t)^{-1}`$ in place of the Doob transform used here). The record's finite-horizon recurrence (its Theorem 4) has the explicit error bound $`e^{-k(\log2-1/2)}+4n^2K_n(k/2n^2)^{-1/4}`$; the error $`O_n(L^{1-n/2}(\log L)^{C_n})`$ here decays faster.

## Reproducibility

Role: **SANITY-ONLY** — the proof uses no computation. Command (from this directory): `python3 checks/random-matrix-walk-replay.py` (standard library only; under 1 s). Expected output: the surviving-history counts `2 [1, 4, 14, 56, 192, 768, 2876, 11016, 40800, 163200]` and `3 [1, 9, 75, 615, 5133, 42477]`, then `determinant identity, tilted moment, and finite-horizon recurrences pass`.

The [exact replay](checks/random-matrix-walk-replay.py) checks the determinant coordinate identity, the Doob-transform moment/supermartingale formulas, and the finite-horizon recursion in dimensions one to three. No simulation or finite check is used to justify the asymptotic conclusions.
