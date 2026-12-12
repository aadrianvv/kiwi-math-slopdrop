# Methodology, Triage & Formalization Roadmap

This document explains honestly how the proofs in **`kiwi-math-slopdrop`** were produced, how the raw archive was carefully pruned before publication, and how we think about verification and Lean 4 formalization.

> **Note (December 2026):** the release originally separated a main shelf (3 projects and 134 standalone results) from a secondary shelf, `slop-corner/` (115 narrower entries). The secondary shelf has since been merged into the main folders and a single [ranking](RANKING.md). Where this document says "main shelf" it means the entries with `prerelease_screen` = `deep` in [`catalog.tsv`](catalog.tsv); the others had the lighter pre-release screen described below.

---

## 1. How the proofs were generated & audited

The account below describes the **original GPT-6.2 collection**. The later Astra 6.3 campaign added 188 proposals with separate [scope and priority notes](review/PRIOR-WORK.md). Its [source map](integration/README.md) records the import. The original screening and verification statements do not extend to those additions. Check the [ledger](review/LEDGER.md) for individual verdicts.

- **Proof development & internal refereeing:** Produced and internally audited using **GPT-6.2** agents, primarily through my personal **Dot** instance since its European release (early December 2026). Many proofs were accompanied by Python or C++ sanity/replay scripts (bundled in `checks/`) to test small cases, verify certificates, or cross-check recurrences and algebraic identities.
- **Pruning, literature triage & repository curation:** Carried out using **Gemini 4 Neon**, combined with dedicated pre-release literature, prior-art, and hold-resolution audits against published papers, arXiv, MathOverflow, Math StackExchange, OEIS, TheoremDB, and public AI-math repositories (`FlareZ123/sniper`, `lefttosolve2/open-math-agents`, `1337isnot1337/solved-conjectures`, `kolinhuang0427/open-math-results`).
- **Strict pre-release correctness & integrity scrutiny:** Before publication, the staged repository underwent strict independent multi-pass scrutiny by a **Dot (GPT-6.2)** agent (full mathematical correctness review across all 3 project packets and all 134 main-shelf results, closing missing proof/certificate dependencies, tightening edge cases, explicitly flagging unresolved Speyer steps as proposed, and verifying live replays). Separate checks covered repository boundaries, Q4 policy, SHA-256 commitments, citations, replay scripts, and GitHub rendering.

## 2. Why we pruned so aggressively
The raw local archive contained 60 problem-solving waves plus 3 extended pre-wave projects and a 36-target post-wave audit (~5,900 files including logs, drafts, and screens). Releasing a raw dump would create far more noise than signal for working mathematicians. Before staging `kiwi-math-slopdrop`, we applied five strict filters:

1. **Prior-art and public-repo overlap removal:** Every result already settled in the literature or published earlier in `FlareZ123/sniper`, `lefttosolve2/open-math-agents`, `1337isnot1337/solved-conjectures`, `kolinhuang0427/open-math-results`, Hexagon, Palomar, or MathOverflow answers/comments was **omitted** (see [`EXCLUSIONS.md`](EXCLUSIONS.md)).
2. **Parallel-work disclosure:** Three main-shelf entries (`Wave 22.7`, `Wave 27.8`, `Wave 38.1`) were privately drafted on Dec 7 while `FlareZ123/sniper` committed independent solutions on Dec 8. They are explicitly labeled **`[Parallel w/ Sniper Dec 8]`** with no claim of first public disclosure.
3. **Original collection’s Q4-2026 preprint courtesy cutoff.** Open problems originating from Oct–Dec 2026 arXiv preprints (`arXiv:2610.*`–`arXiv:2612.*`) were removed from the public release. Twelve clean non-parallel drafts are held privately and listed by SHA-256 hash only in [`WITHHELD-Q4-2026.md`](WITHHELD-Q4-2026.md).
4. **Scope narrowing, reclassifications & bibliography repair:** Pre-release review identified 8 mangled/wrong source arXiv IDs (all fixed), 3 reclassifications (`Audit C3` moved from External to Self-Posed Sharp Follow-up; `Wave 47.3` promoted from Self-Posed to External; `Wave 55.4` moved to Proofs/Methods), 5 heavily overlapped main-shelf items demoted to the then-separate secondary shelf, and ~50 baseline-credit / scope-narrowing notes added directly to each `PROOF.md` header and `catalog.tsv`.
5. **Dedicated hold resolution:** Nine entries flagged with unresolved proof or source questions during screening were individually refereed before release: 7 cleared (including an exposition-repaired proof for `Wave 36.4` and exact precision notes for `Wave 12.8` and `Wave 33.3`) and 2 omitted (`Wave 16.4`, `Wave 42.4`).

## 3. Epistemic standards (what this release does and does *not* claim)
- **Proposed proofs, not peer-reviewed theorems.** Pre-release screening included a deep literature/prior-art audit on the main shelf, a lighter duplicate check on the 115 entries then kept in a secondary shelf (`prerelease_screen` = `light` in [`catalog.tsv`](catalog.tsv)), and strict multi-pass pre-release scrutiny by a **Dot (GPT-6.2)** agent (mathematical correctness pass over all 3 projects and 134 main-shelf results: closing missing proof/script dependencies, tightening the 5-point lattice Helly $`h \le 2`$ case, repairing the Speyer submodular receiver-lifting inequality and `P1` power-diagram intercept compactness, completing the rank-six sole-join exclusion and threshold-gap calculation, and independently replaying key certificates including the full Linux/C++ `Wave 39.8` verification), alongside repository integrity, citation, and rendering checks. **Important caveat on `P2` (Speyer):** the full rank-six quartic proof and balanced local specialization steps are **not** independently cleared and remain proposed proofs pending specialist matroid-theory review. Subtle gaps or edge-case errors may still exist.
- **Negative prior-art search $`\neq`$ priority certificate.** Search indexes and repository snapshots are incomplete; if any entry duplicates prior work, please open an issue or email `adrian.vazquez.velasco@uvigo.alumnado.gal` and it will be promptly credited, narrowed, or removed.
- **No double-counting with `solved-conjectures`.** Earlier work I (`@aadrianvv`) contributed to Cinna Davis's [`1337isnot1337/solved-conjectures`](https://github.com/1337isnot1337/solved-conjectures) is intentionally omitted here.

## 4. Verification status, replay environment & Lean 4 tracker
Inspired by [`1337isnot1337/solved-conjectures`](https://github.com/1337isnot1337/solved-conjectures) (with `⚙️` and `🖥️` added for computation prior to Lean formalization), every table and `PROOF.md` header uses a single **Status** indicator:
- `⬜` — Pure proof (Lean 4 formalization not started)
- `⚙️` — Written proof with companion computational check(s) bundled in `checks/`; the proof does not depend on them (Lean 4 not started)
- `🖥️` — Computer-assisted: at least one proof step is established by a bundled computation or certificate (Lean 4 not started). Basis per entry: [`review/computation-roles.tsv`](review/computation-roles.tsv)
- `🟡` — Partial Lean 4 formalization completed (replaces `⚙️` / `🖥️` as soon as Lean formalization begins)
- `🟢` — Partial Lean 4 formalization + computer check(s) complete the argument
- `✅` — Fully verified in Lean 4 (zero `sorry`, standard axioms only)

### Replay environment & external dependencies
Most bundled `checks/*.py` scripts use only the Python 3 standard library and resolve sibling data/helper files relative to `Path(__file__)`. A small subset require additional environment packages or command-line flags:
- **Clean Python environment with `sympy` (`pip install sympy`):** `Audit 2.5`, `Wave 2.5`, `16.2`, `16.6`, `32.2`, `36.5`, `54.1`, `57.5`, `59.6`. (During the 2026-12-09 correctness pass, `Audit 2.5`, `Wave 16.2`, `57.5`, and `59.6` passed in Python 3.14 / SymPy 1.14; Windows hosts with partial SymPy installs should use a fresh virtualenv.)
- **`numpy` / `scipy` / `mpmath`:** `numpy` (`Audit 2.3`, `Wave 2.4`, `16.6`), `scipy` (`Audit 2.3` — exploratory MILP screen only, not a formal proof input), `mpmath` (`Wave 14.2`, `31.8`, `37.3`, `46.6`).
- **Node.js:** `projects/speyer-g-polynomial-and-panzer-n2/checks/panzer-n2.mjs` (`node checks/panzer-n2.mjs`).
- **Linux with Z3 shared library (`libz3.so.4` loaded via `ctypes`):** `Wave 52.2`, `52.3`, `52.4`, `52.5`.
- **C++17 compiler (`g++` / `clang++`):** standalone `.cpp` helpers bundled in `Wave 2.4`, `4.7`, `36.4`, `39.8` (`bash checks/replay_c4free70.sh` — fresh Linux/GCC 14.2.0 replay passed in 8.78 s, with `301`-edge positive control verified), `43.3`, `59.7`, and `projects/speyer-g-polynomial-and-panzer-n2/`. (`Audit C3` ships pure-Python `checks/verify.py`, `checks/data.json`, and `checks/REPLAY.txt` with no C/GMP dependency.)
- **Windows / CLI flag notes:** Run `Wave 41.2` (`checks/ferrers_two_width_construct.py`) with `python -X utf8` on Windows due to Unicode output; run `Wave 58.3` (`checks/icosahedron-pencil-lower-bound-replay.py`) with explicit argument `2` to exclude both extra lines.

*Note on local pre-release replay scope:* Pure-Python standard-library replays (including all newly restored main-shelf certificates and project replays) were executed directly from `public-release/` and passed. Scripts requiring `sympy` (such as `Wave 16.6` and `Wave 54.1`) or Linux `libz3.so.4` (`Wave 52.2`–`52.5`) were **not** re-run on this Windows host's default Python environment and are not claimed as locally executed here; run them in a clean Linux/Python environment with those packages installed.

The Lean campaign is tracked row-by-row in the unified `Status` column. See the [formalization guide](formalization/README.md) and [scope register](formalization/SCOPES.md) for what is checked, the remaining companion claims, and reproducible commands. A narrow formal theorem does not upgrade a broader ranking row to ✅. Community Lean PRs are warmly welcomed at any time!

← [Back to repository root](README.md)
