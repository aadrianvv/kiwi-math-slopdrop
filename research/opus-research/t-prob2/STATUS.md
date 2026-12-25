# Territory t-prob2 (probability notes c to k): survey and status

*AI-generated research draft, not peer reviewed.*

**Survey method.** The limit sentences of all 352 notes were extracted and read; about 20 notes were read at greater length. Not every source paper was opened.

**Result.** Khoshnevisan–Révész–Shi (Ann. IHP PR 40 (2004), 1–24), §5, open problem (1)(a),(b): solved, exact modulus of
u ↦ L⁰₁(W_u). See `../sheet-line-local-time-modulus/PROOF.md`. The earlier notes do not treat this problem.

**Second result.** Same paper, §5, open problem (4): solved, normalisation n^{1/4}(log n)^{-1/2} and explicit limit law. See `../sheet-line-ratio-limit/PROOF.md`.

**Third result.** Khoshnevisan, *Slices of a Brownian sheet* (arXiv:math/0510518), §8, the conjecture attached to Open Problems 1 and 3: for d = 2 some
slices have an uncountable zero set of positive H_φ-measure, and for d = 4 the same holds for double times. Proof in `../sheet-slice-cantor-zeros/PROOF.md`.
The finite/infinite questions themselves were already answered in K. Chen's EPFL thesis (2026), the d = 2, 4 sheet cases only in sketch; Open Problem 2 by
Y. Shmalo (zenodo 24233317, 2026); Open Problem 4 by Chen–Woessner (arXiv:2405.20019).

**Next candidates, with an idea (nothing below is proved).**
- Same paper, problem (2), beyond the exponent. Notes `khoshnevisan-revesz-shi-sheet-line-local-time-exact-exponent.md` and
  `...-logarithmic-enhancement.md` give c·h·log^{2k}(1/h) ≤ P(inf_{s∈[1,2]^k} L⁰₁(s) < h) ≤ C·h·log^{160k+5}(1/h). Expected: the lower bound is the
  exact order. Idea: cover [1,2]^k by log^{2k}(1/h) boxes of side 1/log²(1/h). Inside a box the lines differ from its corner line by an independent
  perturbation of relative size M_j/log(1/h) on the j-th time scale. Killed Ornstein–Uhlenbeck operator norms then lose at most
  exp((C/log(1/h)) Σ_j M_j) over 2 log(1/h) scales, whose mean is bounded by Jensen's inequality. Missing: scales on which a line hits zero but gains little
  local time, uniformly over a box. The posed question (exponent) is already answered by the earlier note; this would be a sharpening.
- Same paper, Theorem 2.4 (fixed line, iterated logarithm): the variational problem of the new note should give the exact constant. Not posed as open.

**Looked at, no idea or not worth it now.** Kovalenko and Goldman second-order coefficients (needs a variational theory of random hulls);
extremal investor at α = 1; Huang–Durrett sibling regime; Honzl–Rataj in dimension three; Gravner–Holroyd rate; Holroyd–Liggett maximal density.
