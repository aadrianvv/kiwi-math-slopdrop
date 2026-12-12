---
id: Wave 9.1
rank: 207
path: bijections-and-methods/wave-9-1-gessel-de-bruijn-formal-proof/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: full read
scope_change: none
prior_work: ALTERNATIVE-PROOF — identity is de Bruijn's (Asymptotic Methods in Analysis, p. 71); same formal route outlined (no proof) in a public GitHub task issue opened 1 Dec 2026; full same proof in Z. He, Zenodo 25029518 (created 2026-12-10 23:13 UTC, later record)
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: A correct purely formal (Gaussian-moment functional plus unit-shift uniqueness) proof of de Bruijn's identity Σ 2^{-k} v_{2k+1} x^k/k! = exp B(x), answering Gessel's ECA 2022 question (1); the source link pointed to an unrelated paper and was fixed.
---

## 1. Statement reviewed

v(y) = Σ v_j y^j/j! is the compositional inverse of u(z) = √(2z − 2 log(1+z)) (branch u = z + O(z²));
B(x) = Σ_{j≥2} B_j x^{j−1}/(j(j−1)) with u/(e^u − 1) = Σ B_j u^j/j!. Claim: Σ_{k≥0} 2^{−k} v_{2k+1} x^k/k! =
exp B(x) in Q[[x]], proved using only formal operations over Q.

Source: Mansour, Interview with Ira Gessel, ECA 2:2 (2022) #S3I8, p. 3, problem (1) (PDF opened): exactly
this identity, attributed to de Bruijn via the Gamma asymptotics, followed by "Is there a formal power
series proof?". Also Gessel's slides *Problems in Enumerative Combinatorics* (2023 deck), pp. 62–64
(opened), same statement and question. Conventions agree (x-leading root, factorials in v, B(x) from k = 2).
The entry's header and intro linked "Gessel, On Miki's identity, equation (12)" (miki2.pdf p. 6) as the
source: I opened that paper (Gessel, *On Miki's identity for Bernoulli numbers*, preprint dated 15 June
2003); its eq. (12) is a Miki/Faber–Pandharipande–Zagier generalisation and the paper does not contain
de Bruijn's identity. Fixed to the ECA interview (catalog URL column needs the same fix, §8).
Title and scope line do not overclaim (the entry says the identity is classical); scope line reworded to
credit de Bruijn rather than "Gessel". No Lean badge.

## 2. Correctness

The proof is one page; every step was checked.
- §1 covariance: verified the identity ∂_s[F(h_s)∂_z h_s A_s] = (∂_z − z)[(∂_s h_s)F(h_s)A_s],
  A_s = exp((z² − h_s²)/2), term by term; E annihilates the right side; each t-coefficient is polynomial in
  s, so the value is constant in s ✓. Substitution of h = z + O(t) (possibly with a constant term t) into
  F ∈ Q[z][[t]] is well defined coefficientwise ✓.
- §2: exponent of F_t is t z³/3 + … = O(t) ✓. With h = v(tz)/t, u(th) = tz gives (log(1+th) − th)/t² = −z²/2,
  so the integrand is v′(tz) and E[v′(tz)] = Σ v_{2k+1} t^{2k}/(2^k k!) ✓ ((2k−1)!!/(2k)! = 1/(2^k k!)).
  (∂_z − z)((1+tz)F_t) = (t − z)F_t, so E[zF_t] = tI, E[(1+tz)F_t] = (1+t²)I ✓. Affine substitution
  h = t + √(1+t²) z: recomputed 1+th = (1+t²)(1+t_+z), the coefficient of log(1+t_+z) becomes 1/t_+², the
  linear term −z/t_+, the constant (1/t² + 1) log(1+t²) − 1, the Jacobian √(1+t²): total
  exp((1/t² + 3/2) log(1+t²) − 1) I(t_+) ✓. Hence (*) log J(x) − log J(x/(1+x)) = (1/x + 1/2) log(1+x) − 1 ✓.
- §3: Λ[u^j] = j! n^{−j−1} and Λ[e^{−u}f] (n) = Λ[f] (n+1) (binomial series, finite per coefficient) ✓;
  b″ = Λ[u/(e^u−1) − 1 + u/2] ✓; (1−e^{−u})(…) = (u/2)(1+e^{−u}) − (1−e^{−u}) ✓; recomputed the second
  derivative of (n+1/2) log(1+1/n) − 1 ✓; this function has no n^0 or positive-power terms ✓; n^{−k} ↦
  k(k+1)n^{−k−2} is injective ✓. Uniqueness: a difference a x^k gives a k x^{k+1} + … ✓; both log J and B
  have zero constant term (J(0) = v_1 = 1) ✓.
- Recomputed (exact rationals, scratch then bundled): identity and (*) hold through x^13; coefficients
  1, 1/12, 1/288, −139/51840, … (Stirling's) ✓.
No issue found.

## 3. Edge cases and hypotheses

Branch of the root fixed by linear coefficient +1 (the other branch flips odd v_j signs; the statement
uses this branch) ✓. B_1 convention irrelevant (sum from j = 2) ✓. "Purely formal": no limit, integral
or Γ asymptotics is used; the only analytic-looking notation (n = 1/x, "derivative in n") is formal
−x² d/dx on Q[[x]] ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Mansour, Interview with Ira Gessel, ECA 2:2 (2022) S3I8, p. 3 | source question | opened and read |
| Gessel, slides *Problems in Enumerative Combinatorics*, pp. 62–64 | source question (restated) | opened and read (PDF via WebFetch) |
| Gessel, *On Miki's identity for Bernoulli numbers*, eq. (12) (previously cited as source) | nothing; wrong citation | opened; does not contain the identity; replaced |
| de Bruijn, *Asymptotic Methods in Analysis*, p. 71 (added) | credit for the identity | not opened (book); page from Gessel's MO answer 471184 (opened) |
| Brassesco–Méndez arXiv:1002.3894; Paris arXiv:1405.3423 (added) | credit (Lagrange-inversion formulas, analytic identification) | arXiv metadata; content as summarised in He's note; not read in full |
| He, Zenodo 25029518 (added) | — (same proof, later record) | PDF downloaded and read in full |
| trureturing GitHub issue #37958 (added) | — (same route outlined) | page read via WebFetch (summary only; GitHub API blocked) |

## 5. Prior work

Queries: Zenodo API `"de Bruijn" AND Bernoulli AND inverse` (1 hit: He 25029518), `Gessel AND "formal power
series" AND Bernoulli` (0), `"Stirling" AND "compositional inverse" AND Bernoulli` (0), `Gessel AND interview
AND Bruijn` (0), `"S3I8"` (0), `"Stirling series" AND formal` (1, unrelated). arXiv API: `abs:"de Bruijn" AND
abs:Stirling AND abs:inverse` (0), `abs:Stirling AND abs:"Lagrange inversion"` (7: Brassesco–Méndez 1002.3894,
Paris 1405.3423, others unrelated), `abs:"Stirling series" AND abs:formal` (2, resurgence, unrelated),
`abs:Gessel AND abs:"de Bruijn"` (0), `abs:"Laplace method" AND abs:"formal power series"` (0) and three more (0
relevant). MathOverflow (API search, 4 phrasings): only Q 471091 ("Reference request: Gessel interview's
generating function identities", 12 May 2024) — Gessel's answer 471184 gives de Bruijn p. 71 as the source
of the identity, no formal proof. Web search (extended): found He's record and the GitHub issue below; Zagier's
Bernoulli appendix and others unrelated. I did not have access to Comtet or Stanley EC2; nothing in the
searched literature, Gessel's MO answer or Brassesco–Méndez/Paris indicates a formal proof there (both papers
identify the Bernoulli side through the Γ asymptotics).

Zenodo 25029518 (Z. He, Glasgow), *A purely formal proof of de Bruijn's Bernoulli identity for inverse
series*: `GET /api/records/25029518/versions` and `q=conceptrecid:25029517&allversions=true` both return a
single version, **25029518, v1.0, created 2026-12-10T23:13:41 UTC** (PDF CreationDate 9 Dec 22:41 UTC is
internal metadata, not publication). The lower record number reflects ID reservation; there is no earlier
public version. Comparison: Theorem 1 = the entry's theorem (same conventions). Proof: same functional G
(= E), same deformation proof of the substitution rule (Lemma 1 = §1), same inverse-root substitution
(eq. (6) = I = J(t²)), same linear moment identity G((1+uX)W) = (1+t)S (= E[(1+tz)F] = (1+t²)I), the affine
map run in the opposite direction ((X−u)/√(1+t) vs t + √(1+t²) z), same shift equation (11) = (*), same
uniqueness argument (12). Only the Bernoulli step differs in presentation: He uses D = −t²∂_t and
(e^D − 1)/D on a symbol log z, the entry uses the transform Λ and a second derivative. He also credits
Brassesco–Méndez, Paris and Garoufalidis et al. Later record → classification unchanged.

GitHub issue the-omega-institute/trureturing #37958, "Research unit: a formal power series proof of Gessel's
inverse-series identity", opened 1 Dec 2026 (date as displayed on the page; exact UTC timestamp not
obtainable — the GitHub API is blocked here): a task description that outlines the same route (Gaussian
moment functional, integration-by-parts change of variable, inverse-root substitution, affine substitution
giving a shift under t ↦ t/(1+t), Bernoulli shift, normalisation for uniqueness) and reports two Lean
declarations (`gessel_identity_explicit`, `gessel_identity_of_normalized_root`) not included; it says
"priority for the fully formal argument remains unverified". A blobless clone of the repository's default
branch (HEAD dd4a3fc, 12 Dec 2026) has no file whose name mentions Gessel or this identity. It contains no
written proof.

Classification: the identity is KNOWN (de Bruijn 1958); the entry's contribution is a proof by a different
(formal) method → **ALTERNATIVE-PROOF**. The coordinator should weigh the 1 Dec 2026 outline: it is
pre-2-December and announces the same method, but gives no proof; the full write-up appears only in He's
later record.

## 6. Reproducibility

The proof relies on no computation. Added `checks/check_de_bruijn_identity.py` (exact Fraction arithmetic;
sympy only for Bernoulli numbers): computes u, inverts it by fixed-point iteration (asserting u∘v = id to
order 29), and checks the identity and (*) through x^13.
`python3 bijections-and-methods/wave-9-1-gessel-de-bruijn-formal-proof/checks/check_de_bruijn_identity.py`
→ both lines `True`, coefficients 1, 1/12, 1/288, −139/51840, …; 0.4 s. Documented in a new Reproducibility
section.

## 7. Changes made

- 599a111 [Wave 9.1] Fix source citation, add statement, prior work and sanity check

## 8. Open gaps and coordinator requests

No open gap. Requests:
- `catalog.tsv` source URL: replace `https://people.brandeis.edu/~gessel/homepage/papers/miki2.pdf#page=6` by `https://ecajournal.haifa.ac.il/Volume2022/ECA2022_S3I8.pdf#page=3` (the Miki paper does not contain the identity); same for the `RANKING.md` source link of rank 207.
- `catalog.tsv` scope/credit: "Identity is de Bruijn's (Asymptotic Methods in Analysis, p. 71), quoted by Gessel (ECA 2022 S3I8, problem 1); contribution is the requested purely formal proof (Gaussian moment functional, affine unit shift, uniqueness). Same route outlined without proof in a public GitHub task issue (trureturing #37958, 1 Dec 2026); same proof written out in Z. He, Zenodo 10.5281/zenodo.25029518 (created 10 Dec 2026, 23:13 UTC, after release)."
- Status icon ⬜→⚙️ (sanity check bundled).
- `review/ZENODO-OVERLAPS.md` row 111: confirmed single version, created 2026-12-10 23:13 UTC (after release); same theorem and same proof.
- Decide whether the 1 Dec 2026 GitHub outline warrants a notice; I did not classify it as containing the result because it has no proof.
- Rank 207: no strong reason to move; the method is shared with a pre-release outline and a later full note, so not higher.
