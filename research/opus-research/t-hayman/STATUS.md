# Territory: Hayman–Lingham problem book — survey and status

AI-generated working notes, not peer reviewed.

Read: all 257 entries of arXiv:1809.07200 marked "No progress on this problem has been reported to us".

## Shortlist (one line each)
- **8.19 (K. Stephenson): is a discrete singular inner function at positive distance from the continuous ones?** Concrete idea for a NEGATIVE answer:
  base pair e^{-w}B_U ≈ (two half-size atoms)·B_V on a half-plane, zeros in a thin set; lift to the universal cover of the
  disc minus the zeros (zeros become singular mass; isolated punctures give atoms, non-isolated ones give no atoms); iterate
  over epsilon -> 0 and pass to the limit of compositions. DONE (unrefereed): see ../stephenson-singular-inner/PROOF.md. Answer: no such delta in general.
- 6.19 (absolutely convergent univalent series whose boundary curve has positive area): plausible yes via slit maps with lacunary
  coherence; Cauchy–Schwarz on dyadic blocks just fails (critical), needs coherence. Second choice.
- 7.57 looks like polarisation of condensers (known theorem); remark only.
- 5.75 already answered by Bourgain (1993) (every bounded analytic function has a radius of finite variation).
- others: no idea recorded.

## Notes for a successor
- 8.19: the Frostman-shift route alone fails, since a singular inner function with an atom takes every small nonzero value; one needs
  approximants that are not Moebius images of S_mu. The key was a base pair with zeros in a thin set, V keeping atoms of half size.
  Open afterwards: characterise the discrete mu for which delta exists (it does if an atom is isolated in supp mu).
- 6.19 idea in detail: for univalent f, the block sums satisfy sum over 2^j<=n<2^(j+1) of |a_n| <= (area of f(1-2^-j<|z|<1-2^-j-1))^(1/2) up to a constant. For a tree of
  channels filling positive area each generation contributes O(1), so the sum just diverges. Slits at the N-th roots of unity (z^N symmetry)
  gain a factor; the plan is f_{n+1} = f_n o phi_n with phi_n a map onto the disc minus N_n thin radial slits of variable depth. Not carried out.

## Update 2026-12-25: Problem 6.19 has a written proof

- Answer yes for (a), hence for (b): see `research/opus-research/univalent-wiener-osgood/PROOF.md`. It does not use the slit-map
  scheme sketched above, which I could not close: with decoupled scales every level again costs O(1) or more in the l1 norm.
- What replaced it: an explicit sum of logarithms drawing an H-tree. Level n has the coefficient factor prod_{j<=n} 2 sin(k l_j),
  whose l1 mean is smaller than its l2 mean by a fixed factor per level, so the borderline series becomes geometric.
- 5.75 against Bourgain 1993: still not looked up.
