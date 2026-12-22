# STATUS: DISPROVED (statement as reported) — see PROOF.md
AI-generated draft, not peer reviewed. For every d>=3 there is a reduced body of thickness 1 in R^d all of whose plane projections have diameter > sqrt2 (d=3: > 1.45). Proof in PROOF.md, checks in verify.py.

Open points
- The exact wording on p. 559 of Arch. Math. 80 (2003) has not been seen (paywall); compare before citing.
- Best constant unknown. Repository note claims the upper bound 1.618 (not rechecked here). Numerically the family gives 1.4735 in d=3.

Dead ends, for the record
- Penalty search over reduced polytopes: solutions with value 1.44-1.54 were artifacts (constraint violation proportional to the margin).
- Local maximisation over hulls of unit thickness chords from random starts stalls at exactly 1.41421, which wrongly suggests that sqrt2 is true. The 12-point body of PROOF.md section 3 lies in the same class and has a larger value.
- Greedy reduction of that body destroys the value; the locking lemma avoids this.
