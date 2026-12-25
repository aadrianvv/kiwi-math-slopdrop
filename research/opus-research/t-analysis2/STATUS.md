# t-analysis2: survey of the real and harmonic analysis territory

*AI-generated research draft, not peer reviewed. 25 December 2026.*

**Closed result (first round):** [truncated-hilbert-bv](../truncated-hilbert-bv/PROOF.md). The Alaifari–Pierce–Steinerberger conjecture on the
truncated Hilbert transform is false. It is not from the notes folder; it was found through the arXiv survey described below.

## How the survey was done

1. The "not claimed / remains open" sentences of the notes in `analysis/` and the small folders were extracted and read, without the
   collections owned by other agents. Six notes were opened in part. Most notes either answer their question or stop at a wide gap.
2. arXiv abstracts containing "we conjecture", "open problem" or "open question" were pulled for math.CA (about 900) and for
   math.SP/CV/FA. A filtered part of them was read, looking for a statement with a visible mechanism.
   Each candidate was then checked in OpenAlex and by web search.

## Candidates

| Candidate | Outcome |
|---|---|
| Alaifari–Pierce–Steinerberger, h(κ) ≥ c₁e^{−c₂κ} ([1311.6845](https://arxiv.org/abs/1311.6845)) | **Disproved**, see above. |
| Pelekis–Vlasák, k-antichains in [0,1]ⁿ of measure kn ([1908.04727](https://arxiv.org/abs/1908.04727)) | Already proved: J. M. Campbell, [arXiv:2606.28606](https://arxiv.org/abs/2606.28606). (A short route: level sets Σφ(xᵢ) = c for a singular increasing homeomorphism φ:(0,1)→ℝ and generic c.) |
| Acosta Babb, Conjectures 1–3 on Bessel–Fourier coefficients ([2410.17681](https://arxiv.org/abs/2410.17681)) | Already settled on Zenodo: 23718295 (kernel positivity fails at M = 2) and 24572922 (Conjecture 2 true; its abstract reports a contradiction for the single-parity pattern of Conjecture 3). Only abstracts were read. |
| Georgakopoulos–Kolountzakis, discontinuous forces | Closed by a companion note in the repository. |
| Goebel, Question 2 on sup_T g(C,T) = 0 | No idea. A nonexpansive retraction onto a minimal set would do it, but none exists in general. |
| Voros–Avila critical slope, uniqueness | No idea. |
| Hedenmalm, optimal growth exponent | No idea. |
| Bañuelos–Kulczycki–Siudeja 5.7, intermediate times | No idea beyond the numerics already suggested by scout 3. |

## Leftovers (observations, not proved or not new enough to claim)

- **Acosta Babb, Conjecture 1, range of α.** At M = 2 the kernel is negative near x = 1 exactly when α > α₂, where
  (j₂/j₁)^{α₂+1} = 2J₁(j₁)/|J₁(j₂)|, so α₂ ≈ 0.34263. Floating-point tests (M ≤ 200 in the interior; slope at x = 1 for even
  M up to 4000) suggest that α ≤ α₂ is the exact range for all M. Unproved.
- **Out of scope.** arXiv:1712.10327 (sums of elementary symmetric polynomials) belongs to algebraic combinatorics and was not pursued.

## Second round

More abstracts were read (math.SP, CV, FA, AP; "we conjecture", "remains open", "we do not know").

| Candidate | Outcome |
|---|---|
| Kupavskii–Pach–Tardos, Lipschitz-controlling sequences, m ≤ d ([1704.03062](https://arxiv.org/abs/1704.03062)) | **Proved for all m < d**; the case m = d ≥ 2 is open. See [lipschitz-controlling](../lipschitz-controlling/STATUS.md). |
| Métras–Tschanz, finitely many infinite Steklov critical lengths ([2401.10743](https://arxiv.org/abs/2401.10743)) | Already proved for every n ≥ 3 in two Zenodo preprints of November 2026 (24464931, 24490530; abstracts read). |
| Zeng, λ_{k+1} − λ_k ≤ (λ₂ − λ₁)k^{1/n} ([1606.06429](https://arxiv.org/abs/1606.06429)) | False: for a long thin box the ratios (λ_{k+1} − λ_k)/(λ₂ − λ₁) start 1, 5/3, …, and 5/3 > 2^{1/n} for n ≥ 2. Not claimed as a result: version 2 of [1606.02589](https://arxiv.org/abs/1606.02589) already acknowledges a counterexample by Kao and Osting to its first version. The corrected Conjecture 7.3 there fails at k = 1 whenever its shape coefficient is below 1. |

## Advice

Conjectures stated in abstracts are being settled quickly. Two of the three that yielded here within minutes had already been posted in
June to November 2026. Query OpenAlex (title search and citing works) before proving anything. An arXiv search alone misses
the Zenodo items.

## State at close

- **truncated-hilbert-bv.** Disproof written out in its own folder and sent to a referee; no referee verdict is recorded here.
- **lipschitz-controlling, m < d.** Proved. Checked only by its author and by `check.py`; not refereed.
- **lipschitz-controlling, m = d ≥ 2.** Open. Proved: a sufficient condition with an extra factor (log(n+1))^{d+1}, and the fixed-point
  criterion (Lemma 2 there).
  - *What failed.* In the proof for m < d the Lipschitz error and the rounding error are both geometric series. For m = d they
    cannot both be: each dyadic scale costs a constant, which gives the logarithms. Sending low-density cubes to denser neighbours
    works for one scale, but the cost and the multiplicity add up along a curve that has holes at every scale.
  - *Most promising next step.* Decide the combinatorial question behind Lemma 2: does every set of A·nᵈ points in [−n, n]ᵈ, with
    A = A(j, d) large, admit an injective map h from {1,…,S}ᵈ whose images of monotone lattice paths have length at most Λ, where
    S ≥ 2(jn + j) + 1 + jΛ? One idea is to enlarge the family of low-density cubes until every remaining point is close to boundedly
    many of them, and to use the growth of density in the remaining cubes to pay for later scales. This is a heuristic only. The
    unresolved point is a cube almost filled by many small low-density cubes. A negative answer would not by itself disprove the
    conjecture, because Lemma 2 is only a sufficient criterion.
- **Acosta Babb, range of α.** Numerical observation only (see Leftovers). Next step: prove kernel positivity for α ≤ α₂ and all M.
- **All other candidates** in the two tables: already settled by others, or dropped without an idea. Nothing is in progress.
