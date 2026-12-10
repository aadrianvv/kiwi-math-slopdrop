# Replay — Wave 41.4 (Stankova's Conjecture 1)

Environment: Python 3 (tested with 3.13), standard library only. Run from this `checks/` directory.

| Script | Role | What it establishes |
|---|---|---|
| `stankova-confluence.py`, first block ("full replay") | **THEOREM-CRITICAL** | every transversal of every proper Young diagram with n ≤ 6 columns has exactly one terminal form under (213)→(123) moves; by the six-dot reduction in `PROOF.md` this is local confluence on all diagrams |
| `stankova-confluence.py`, second block ("critical witnesses") | SANITY-ONLY | joins on minimal witness boards; join radius ≤ 2 |
| `independent-grid-check.py` | independent replay of the theorem-critical check (campaign, 2026-12) | same statement, re-implemented with Stankova's Definition 5 grid test instead of the corner shortcut; also all-shapes join radius and the 30-rule classification |
| `young-pattern-rewrite-classification.py` | SANITY-ONLY (companion classification, not part of the main theorem) | exactly five of the 30 directed length-3 rules are confluent on all Young diagrams |

## Commands and expected output

```
python3 stankova-confluence.py            # ~0.2 s
```
Expected output (sha256 of stdout `854e120ed0c5d9f7c19bd7f03292832cf70c5848dd1956944551dbc23d5bf512`):
```
full replay 1 shapes 1 transversals 1 peaks 0
full replay 2 shapes 2 transversals 3 peaks 0
full replay 3 shapes 5 transversals 15 peaks 0
full replay 4 shapes 14 transversals 105 peaks 5
full replay 5 shapes 42 transversals 945 peaks 250
full replay 6 shapes 132 transversals 10395 peaks 9107
critical witnesses 3 witness-pairs 0 peaks 0 max radius 0 histogram {}
critical witnesses 4 witness-pairs 7 peaks 5 max radius 2 histogram {1: 3, 2: 2}
critical witnesses 5 witness-pairs 57 peaks 57 max radius 2 histogram {1: 43, 2: 14}
critical witnesses 6 witness-pairs 200 peaks 200 max radius 1 histogram {1: 200}
```
The script asserts uniqueness of the terminal form (it would raise `AssertionError` otherwise).

```
python3 independent-grid-check.py 6 all   # ~15 s
```
Expected: first six lines
```
213->123 n=1 shapes=1 transversals=1 forks=0 maxradius=0 nonunique=None
213->123 n=2 shapes=2 transversals=3 forks=0 maxradius=0 nonunique=None
213->123 n=3 shapes=5 transversals=15 forks=0 maxradius=0 nonunique=None
213->123 n=4 shapes=14 transversals=105 forks=5 maxradius=2 nonunique=None
213->123 n=5 shapes=42 transversals=945 forks=250 maxradius=2 nonunique=None
213->123 n=6 shapes=132 transversals=10395 forks=9107 maxradius=2 nonunique=None
```
and last line
```
confluent rules: ['132->123', '213->123', '231->321', '321->231', '321->312']
```
(sha256 of full stdout `aa2de3586a50689a84510badde8dbcd6b98b1ad0c47197e0176391490c752369`; 24 rules fail at n = 4, `312 -> 321` fails at n = 5 on p = (3,1,5,2,4) with terminals 31542 and 32514.)

```
python3 young-pattern-rewrite-classification.py   # ~2 s
```
Expected: 30 lines, 25 containing `counterexample`, the five `confluent` rules above, and
`312 321 counterexample 5 (1, 1, 1, 1, 2) 31524 32514 31542 32514 31542`
(sha256 of stdout `74cb2dfb6ddb84e493d7f2f63f69b50d30cc6348f0fa12f87166a3ce56fdd24f`).

Coverage notes: proper Young diagrams with n columns are enumerated as all nondecreasing floor
vectors with f_i ≤ i (Catalan many: 1, 2, 5, 14, 42, 132), and every permutation lying on the
diagram is tested — no symmetry reduction, no truncation, exact integer arithmetic.
