# Replay — Wave 41.8

Role: **SANITY-ONLY**. The theorem rests on the polynomial identity proved in `PROOF.md`;
neither script is used by the proof. Python 3.13, standard library only. Run from this
entry's directory.

## 1. Bundled: `binary-weight-enumerator-equality.py`

Checks the clause block identity `w(y=1) - w(y=0) = 2^k * [clause satisfied]` (at h = 1) for
every clause of width 1–4 with every sign pattern and every local assignment (340 cases),
then builds both codes for four formula pairs (#F - #G = 1, 0 with positive counts,
0 with both counts 0, and 6), enumerates all codewords, and compares `W_0 - W_1` with the
predicted polynomial coefficientwise.

```
python3 checks/binary-weight-enumerator-equality.py
```

Expected output (runtime < 1 s):

```
all 340 local assignments and four complete polynomial-gap examples pass
```

## 2. Added 2026-12: `independent_random_instances.py`

Independent re-implementation of the construction from the proof text (different data
structures and clause normalisation), run on 80 seeded random formula pairs (instances
with more than 16 message bits skipped); checks the full identity, equality of
polynomials, and equality at x = 2.

```
python3 -I checks/independent_random_instances.py
```

Expected output (about 45 s CPU):

```
independent random instances verified: 75 zero-gap/nonzero-gap: 17 58
```
