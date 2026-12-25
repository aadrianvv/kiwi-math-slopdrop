# t-prob3: survey of probability/ notes l–z

*AI-generated research draft. It has not been peer reviewed.*

**Result.** Labbé's Conjecture 1.10 (disproved as stated, proved under a sharp logarithmic moment condition) and the second half of his
Conjecture 1.12 (proved): see [../labbe-eves/PROOF.md](../labbe-eves/PROOF.md).

## Method

A script pulled the title and the scope sentences of all notes l–z. I read these extracts, not every note in full.

## Candidates worked on

- **Labbé (EJP 2014), Conjectures 1.10 and 1.12.** Written up, see above. Not refereed, no machine check.
- **Meyre–Werner (1995), conjecture (14)**: pointwise density of cone occupation at 0. DROPPED, already claimed: a stronger result was
  posted on 21 December 2026 (Zenodo [10.5281/zenodo.25507236](https://doi.org/10.5281/zenodo.25507236); I read only the abstract).
  My independent sketch, for the record: A₁/(1−A₁) has the law of X, the C-time accumulated when the D-clock reaches 1. The exit time
  from a ball inside C is an independent smooth summand of X. Paths that stay in a thin layer of C are removed by a local resampling
  lemma. This gives |f^(k)(v)| ≤ C_k v^(−1−k) P(X ≤ Cv), and so the density asymptotics from the CDF asymptotics.
- **Addario-Berry–Oliveira–Peres–Sousi (EJP 2016), the 1/3 conjecture** for two walks and a frozen trap. NOT SOLVED, left early.
  Chains with at most four states are done (Zenodo [10.5281/zenodo.24707986](https://doi.org/10.5281/zenodo.24707986), 1 December 2026).
  - Reformulation: the claim says E π(R) ≤ 2/3, where R is the union of the two ranges up to the meeting time.
  - Numerical minimisation on 3 to 6 states (floating point) agrees with the infimum 1/3 + (2/3)Σπ³, approached by multi-scale chains.
  - Obstruction: the pointwise symmetrised inequality h(a,b;c)+h(b,c;a)+h(a,c;b) ≥ 1 is false (numerically 0.928 for a star with
    three leaves), so averaging over the stationary law is essential.
- **Planar Wiener-sausage perimeter** (Spodarev, d = 2): already covered in the repo by the Honzl–Rataj note.

## Read, no idea pursued

- Nagy–Schütt–Werner, Problem 7 (symmetric s-concave measures with s < −1): not attempted.
- Pruss, Open Problem 1 and the continuous radial conjecture: not attempted beyond reading the source.
- Mörters–Peres open problem (2) (Lipschitz curves), Liggett's exclusion problem in d ≥ 3, stable-walk LIS exponents for 1 < α < 2: no idea.

## Not done

A small verification script for `labbe-eves` (symbolic check of the generator identities, numerical check of two inequalities, a Monte
Carlo illustration) was drafted but not saved or run: the session's permission check refused the command. The proof does not use it.

## Second round (25 December 2026)

- **Pemantle, Tree-indexed processes (Stat. Sci. 1995), §5, Conjectures 1 and 2** (capacity is necessary for an arbitrary target set).
  Proof written: [../pemantle-tree-capacity/PROOF.md](../pemantle-tree-capacity/PROOF.md). Not refereed.
  Route that fails, for the record: the exact recursion for the joint capacity on Gamma x B uses S/(1+S), S = sum q/(1-q), which is not
  concave in (q_1,...,q_m), so Jensen's inequality does not give the comparison level by level. It does for spherically symmetric trees, by
  averaging over automorphisms. The constant in the comparison is larger than 1 in general.

## Third round (25 December 2026) - closing entries

- **Benjamini, Warwick 2015 Question 5 (inverse-square equilibrium on the line)**. NOT NEW: already answered by
  arXiv:2610.06944 (2026, title states the result; found by OpenAlex after our proof was written; text not compared). Our own proof,
  unrefereed, is in `../inverse-square-equilibrium/PROOF.md`. Not to be counted as a closed problem.
- **Gournay/Mathieu, Warwick 2015 Question 6 (are Green balls Folner?)**. PAPER SKETCH ONLY, nothing written out or checked. With M(t)=t|B_t|:
  unit flux through each level set suggests |dB_t| >= c/t, so the boundary ratio is >= c/M(t). Hoped for: non-Liouville => M bounded on
  many radii => not Folner; Liouville => M(t)->infinity off a sparse set of radii => Folner along most radii. Missing: proofs of both,
  and every radius in the Liouville case (ties, boundary edges on which G is nearly flat). Next step: write the non-Liouville half.
- **Peres-Sousi fixed-shape Pascal principle**. No result. The first-order one-jump test (flux of the normal derivative) is passed by every
  centrally symmetric shape, so it cannot classify. Next step: second-order (Hessian) one-jump test, or two jumps.
- **Pitman-Tang Patterns, Open Problem 2(2)**: too loosely posed to close. **Pemantle Conjectures 3, 4**: no idea independent of the
  unrefereed text; the unrestricted form of 3 is already false (Sidorenko-type counterexample noted in the repo).
