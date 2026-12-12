---
id: Wave 45.4
rank: 187
path: self-posed/wave-45-4-parity-bias-exact-extremizers/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — sharp exponent = Shparlinski (IPL 2007) upper exponent + Zaimi's MO 177985 witness (2014); exact maximizers not found elsewhere
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: For p ≥ 10^6 the maximizers of the subset-sum parity bias are exactly the dilates of the central interval (b = 0) or the single dilate with rb ≡ (p±1)/2 (b ≠ 0); argument checked, and exhaustive search confirms the classification for 11 ≤ p ≤ 23; the exponent 2G/(π log 2) is Shparlinski's 1−ρ exactly and was credited.
---

## 1. Statement reviewed

Bias_b(T) = |#{D ⊆ F_p : ΣD = b, |D∩T| even} − #{… odd}| (MO 177985's definition; added to the file,
which used "bias" undefined). I_p = {p/4 < t < 3p/4}, P_p = Π_{t∈I_p} |tan(πt/p)|. Theorem: for every
prime p ≥ 10^6 and every b, the maximizers of Bias_b over nonempty T are all dilates r^{-1}I_p if b = 0,
and exactly the one set r^{-1}I_p with rb ≡ (p±1)/2 if b ≠ 0. The maximum is (4P_p/p)(1 + O(e^{−ηp})) at
b = 0 and (4P_p/p)(cos(π/p) + O(e^{−ηp})) otherwise. Corollary: worst-case exponent 2G/(π log 2).

Source: MO 177985 (Joe Franklin, Aug 2014) asks whether Bias ≤ 2^{(1/2+o(1))p} for |T| ~ p/2. Zaimi's
answer disproves it with T = I_p. The entry is a self-posed follow-up (exact maximizers), labelled as
such. Its scope paragraph is accurate. I added a Scope & Prior-Work Credit header line.

## 2. Correctness

Read in full:
- Fourier formula: N_e − N_o = p^{-1} Σ_r ζ^{−rb} Π_t (1 + (−1)^{χ_T(t)} ζ^{rt}). The r = 0 term vanishes
  for T ≠ ∅. Π_t(1+ζ^{rt}) = 2 for r ≠ 0. Hence (2/p) Σ_{r≠0} ζ^{−rb} R(rT) ✓. Each factor's modulus is
  |tan(πt/p)| ✓.
- Per-point loss ≥ π/(2p): |4t − p| is odd, so dist(t/p, {1/4, 3/4}) ≥ 1/(4p), and
  |(log tan πx)'| = 2π/|sin 2πx| ≥ 2π ✓.
- Separation of dilates: the frequency-1 coefficient of 1_{I_p} has modulus cos(π/2p)/sin(π/p) ≥ 0.98p/π
  (p ≥ 11). For uI_p with u ≢ 0, ±1, the geometric sum is ≤ 1/sin(2π/p) ≤ p/(1.8π). Recomputed:
  0.98/π − 1/(1.8π) = 0.135 ≥ κ = 1/10 ✓.
- Triangle-inequality step: a set within κp/3 of r^{-1}I_p is ≥ 2κp/3 from every other pair of dilates ✓.
  A nondilate loses ≥ π/(2p) on the dominant pair. The terms at ±r are complex conjugates, since
  R(−S) = conj R(S) ✓.
- Dilate value: R(±I_p) = P_p > 0. Pairing t, −t gives (−i tan)(−i tan(−·)) = tan² ✓. So the bias is
  (4P_p/p)|cos(2πrb/p)| + error ✓. b = 0 is dilation-invariant exactly ✓.
- Explicit threshold: α = 1/30 with neighbourhoods of radius 1/480 gives ≥ p/40 − 4 ≥ p/80 discrepant
  points, each with |w| ≥ π/240, so the loss is ≥ πp/19200 ✓. The normalized discarded mass is
  ≤ (p/2)e^{−πp/19200}, which is about 10^{−65} at p = 10^6 ✓. Gaps: cos(π/p) − e^{−π/(2p)} ≥
  π/(2p) − 5π²/(8p²) > 1/p ✓, and cos(π/p) − cos(2π/p) ≥ 6/p² ✓. Both exceed 2p^{−2} ✓.

Read for coherence only: the Riemann-sum limit (logarithmic singularity avoided by ≥ 1/(2p)). The
classification does not use it. Recomputed p^{−1}log₂P_p = 0.8314, 0.8403, 0.84117 at p = 101, 1009,
10007, converging to 0.841267 ✓.

No issues found.

## 3. Edge cases and hypotheses

0 ∈ T gives bias 0 ✓. T = ∅ is excluded (bias = number of D with sum b) ✓. I_p = −I_p, so the b ≠ 0
maximizer is a single set ✓. The theorem is eventual by design. My exhaustive check shows it holds
already for 11 ≤ p ≤ 23 and fails for p = 3, 5, 7. The entry's phrase "exceptions up to 19" refers to
these small primes. I added a clarifying note.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 177985 question, Zaimi answer and comments | definition, Fourier formula, witness | opened via the SE API, read in full |
| Shparlinski, IPL 103 (2007) 83–87, doi:10.1016/j.ipl.2007.02.011 (added) | credit only: upper exponent 1−ρ | Crossref and zbMATH 1184.68270 metadata. The Dagstuhl 2006 preprint was opened: it claims 2^{−n/2+o(n)} via a misapplied lemma. The published value ρ ≈ 0.1587 was taken from Li–Luo §5. The IPL text itself was not opened. |
| Li–Luo, arXiv:1412.6268; IPL 116 (2016) 331–336 (added) | credit: statement of Shparlinski's ρ, Conj. 5.3 | opened, §5 read |

## 5. Prior work

Queries:
- arXiv API: `abs:"weighted sum function"`; `abs:"laced Boolean"`; `abs:"subset sums" AND abs:"finite field" AND abs:parity`; `abs:"weighted sum" AND abs:Boolean AND abs:Fourier`.
- zbMATH: `"weighted sum function"`, which gives Shparlinski 2007, Li 2012 and Li–Luo 2016.
- Zenodo API: `"177985"`, `"parity bias"` (19 hits, all unrelated: partitions, physics), `"weighted sum function"`, `parity AND subset AND "finite field" AND bias`, `Catalan AND parity AND subset AND tangent`, `"parity counting problem"`, `Zaimi`, `title:parity AND title:subset`, `description:"marked set"` and others: no match.
- Web searches for Shparlinski's bias bound and for the tangent/Catalan formulation: nothing beyond the papers above.

Finding: 1 − ρ = 2G/(π ln 2) exactly, because L(π/4) = (π/4)ln 2 − G/2 (checked to 20 digits). So
Shparlinski's 2007 upper exponent, as quoted in the question, is sharp. The matching lower bound is the
Riemann sum of Zaimi's 2014 witness. Neither source states the sharpness, and Li–Luo (2014/2016) still
call Shparlinski's bound "the best result" for ĝ. The entry already disclaims the exponent. I made the
identification and the IPL citation explicit.

The exact maximizer classification and the 1 + O(e^{−ηp}) asymptotic were not found anywhere.
Classification: NEW-EXTENSION of Zaimi's witness plus Shparlinski's bound.

## 6. Reproducibility

The proof relies on no computation. The replays described in the file (p = 23…61 neighbourhood DP,
central-set checks to 1009) are not bundled. My own sanity check was run in a scratch directory, not
bundled, and recorded in the proof file. It computes Bias for all T and all b at p ≤ 23 by numpy with
the Fourier formula and relative tolerance 1e−9; the values are integers below 6·10^4, so this is safe.
p = 23 took 7 s. It was cross-checked against an exact DP at T = I_p.

## 7. Changes made

- 2c6f312 [Wave 45.4] Credit Shparlinski's exponent as sharp, define the bias, record sanity check

## 8. Open gaps and coordinator requests

No open gap.
- `catalog.tsv` credit column: "Fourier formula and central-interval witness: Zaimi, MO 177985 (2014). The exponent 2G/(π log 2) equals Shparlinski's upper exponent 1−ρ (Inform. Process. Lett. 103 (2007) 83–87) exactly, so its sharpness is a short consequence of prior work. New: exact maximizers and exponentially small error."
- `catalog.tsv` scope / `RANKING.md` blurb: "Exact follow-up to MathOverflow 177985 (2014): for every prime p ≥ 10^6 and every target residue, the maximizers of subset parity bias are exactly the predicted dilates of the central interval, with exponentially small error. Fourier method and witness are Zaimi's; the sharp exponent equals Shparlinski's 2007 upper exponent."
- ARCHIVE-REQUESTS: the replays described in "Replays" are not bundled.
- Rank 187 looks about right.
