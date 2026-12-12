# Search notes, 12 December 2026

* [Dani, Hayes, Moore and Russell](https://arxiv.org/abs/1609.01582),
  especially §§3.2, 3.4 and 5, provide the binary construction,
  the quartic lower bound and the intermediate-deadline question.
  The upper bound in [our deadline argument](PROOF.md) is a short
  adaptation of that construction. The new lower-bound step is the
  control of multiplicities via the wait bias after conditioning.
* [Du](https://arxiv.org/abs/2612.11388), §§2 and 14, gives the
  uniform mixed-test formula and asks about existence and evaluation
  of the limiting mean. [Cembrano, Fischer and Klimm](https://arxiv.org/abs/2612.13935)
  likewise disprove asymptotic Anderson–Weber optimality.
* [Long's public repository](https://github.com/long-mathematics/mozart-cafe-rendezvous/tree/a0e205f99344a458f3e6456be67e368676d665d8)
  already supplies convergence for the mean and deadline values,
  a one-sided effective bound, an infimum over templates, and stronger
  deadline estimates than the original paper. We used the files
  `notes/asymptotic-limit.md`, `notes/finite-size-rate.md` and
  `notes/deadline-attempts.md`. [The compression note](../r158-rendezvous-strategy-compression/PROOF.md)
  adds the reverse effective estimate. Neither note improves a
  numerical endpoint for the limiting mean.
* Searches included DataCite (covering arXiv and Zenodo records),
  Zenodo, and GitHub README searches for “symmetric rendezvous” and
  “Anderson-Weber” together with “rendezvous”. In particular see
  [Zenodo 21922495](https://doi.org/10.5281/zenodo.21922495) and
  [Zenodo 25077430](https://doi.org/10.5281/zenodo.25077430).
  The initial arXiv probability search found Cembrano et al.,
  then direct arXiv API searches were rate-limited. We consulted the
  three linked arXiv PDFs directly. No matching claims were located
  for the two proposed estimates. This check is incomplete, especially
  for recent unindexed manuscripts and code repositories.
