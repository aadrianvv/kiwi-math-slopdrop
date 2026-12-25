# t-analysis2: survey of the real and harmonic analysis territory

*AI-generated research draft, not peer reviewed. 25 December 2026.*

**Closed result:** [truncated-hilbert-bv](../truncated-hilbert-bv/PROOF.md). The Alaifari–Pierce–Steinerberger conjecture on the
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
- **Lead not started.** "On the concavity of a sum of elementary symmetric polynomials"
  ([1712.10327](https://arxiv.org/abs/1712.10327)): its real-rootedness conjectures look like consequences of
  Grace–Walsh–Szegő and Borcea–Brändén stability theory. Check first whether somebody has already said so.

## Advice

Conjectures stated in abstracts are being settled quickly. Two of the three that yielded here within minutes had already been posted in
June to November 2026. Query OpenAlex (title search and citing works) before proving anything. An arXiv search alone misses
the Zenodo items.
