# t-prob: survey and status (probability territory)
*AI-generated research draft, not peer reviewed.*

## Solved (separate folder)
- **Zindy, Sinai's walk in random scenery** (case ε = 0 and the dichotomy limsup Z_n/n ∈ {−∞, a}): solved with an exact integral test, see `../sinaiscenery/PROOF.md`.
- **Evans–Pitman–Tang, Open Problems 3.8(2), 3.10(1)** (components of the Brownian span set): infinitely many, see `../spangaps/PROOF.md`.
- **Bañuelos–Kulczycki–Siudeja, Conjecture 5.7** (Dirichlet heat kernel diagonal in a ball): proved for all t and d, see `../balldiagonal/PROOF.md`.

## Survey
| Candidate | Idea |
|---|---|
| Bañuelos–Kulczycki–Siudeja 5.7 | done (mirror coupling of the ground-state diffusion) |
| Holroyd–Martin–Peres (i), asymmetric stable matching, d ≥ 2 | partial idea, see below; needs a decoupling-of-scales lemma |
| Evans–Pitman–Tang 3.8(2), 3.10(1) | done (first-moment count over cells, exponent 3/2, gaps at many scales) |
| Banerjee–Budhiraja (nonzero drift), Evans–Pitman–Tang 3.11, Zindy α = 1, Lyons–Pemantle–Peres, Burdzy general domains | not worked on, see second round |

## Holroyd–Martin–Peres (i): what I have (heuristic unless marked)
Reds may match reds or blues, blues only reds. Claim wanted: blues are never perfectly matched, in any dimension.
- *Easy exact fact.* Insert a point at 0. Pathwise, its matching distance as a red is ≤ its matching distance as a blue (the two runs agree until 0 meets the first
  living blue). So with S_R, S_B the survival functions, S_R(t)/S_B(t) = P(0 has met no living blue by t | blue 0 is alive at t), and
  perfect matching forces this to stay ≥ (blue intensity)/(red intensity) for all t.
- *Missing.* To show that this ratio tends to 0. Mean-field theory gives only a logarithmic effect (unmatched blue density ~ β₀exp(−ρ₀/β₀)), so a fixed-scale
  perturbation cannot work. One wants bounded-cost surgeries at each of log t scales. Token-free surgeries (insert or delete a mutually matched pair, recolour)
  keep 0 alive, but their cost is controlled by the volume of "free pockets" at that scale, and that volume could not be bounded conditionally on
  survival to much later times. This is a quasi-multiplicativity statement, as for arm events.

## Second round
- **Solved: Evans–Pitman–Tang, Open Problems 3.8(2) and 3.10(1).** See `../spangaps/PROOF.md`. Almost surely infinitely many components; gaps accumulate at H = max Span.
- Not worked on in this round, because the problem above had the live idea: Banerjee–Budhiraja with nonzero drift, Evans–Pitman–Tang 3.11 and 3.10(2),(3), Zindy α = 1,
  Lyons–Pemantle–Peres, Burdzy in general domains. For these only the repository notes (or their opening parts) were read. No obstruction is claimed.

## Third round
- **Solved: Zindy (SPA 2008), both statements left open after Theorem 1.1.** See `../sinaiscenery/PROOF.md`.
- Banerjee–Budhiraja with nonzero drift: already settled by a preprint of 22 December 2026, see `../atlas/STATUS.md`. Dropped.
- Evans–Pitman–Tang 3.9, 3.10(2),(3), 3.11 ask for explicit laws. No idea for a closed form. Single points of 3.9 are Slepian first-passage probabilities, and for h ≥ 1/2 the event max Span < h is a
  survival event for reflected Brownian motion in a quadrant (killed on one side, reflected at 45 degrees on the other); this is far from the full capacity functional.
- Lyons–Pemantle–Peres and Burdzy (general domains): not worked on in this round.

## Final state (campaign wound down, 25 December 2026)
No work is in progress and no unfinished proof is held back.

| Lead | Proved | Failed or missing, and why | Most promising next step |
|---|---|---|---|
| `../balldiagonal/` (Bañuelos–Kulczycki–Siudeja 5.7) | full proof written | referee outcome not known here | referee |
| `../spangaps/` (Evans–Pitman–Tang 3.8(2), 3.10(1)) | full proof; the coordinator reports it refereed correct, no repair | attribution to add: "H is not isolated in Span" is already Proposition 3.3 of the source | none needed |
| `../sinaiscenery/` (Zindy, ε = 0 and the dichotomy) | full proof written, re-read once by its author | not refereed when this was written | referee: (1.4), (3.1), (4.1), (4.2), (5.2)–(5.3) |
| Holroyd–Martin–Peres (i), d ≥ 2 | only the exact identity for S_R/S_B above | no decoupling of scales: volume of free pockets not controlled given late survival | a quasi-multiplicativity lemma for late survival |
| Evans–Pitman–Tang 3.9, 3.10(2),(3), 3.11 | nothing | explicit laws are asked for; no closed form in sight | law of max Span for h ≥ 1/2 via the quadrant process (not attempted) |
| Banerjee–Budhiraja, nonzero drift | nothing here | settled by a preprint of 22 December 2026, see `../atlas/STATUS.md` | none |
| Lyons–Pemantle–Peres; Burdzy, general domains | nothing | not worked on, so no obstruction is known | open to anyone |
