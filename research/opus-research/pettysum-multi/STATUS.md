# STATUS (AI-generated, not peer reviewed)

22 December 2026. Main file: PROOF.md. Verdict: l_p sums with p >= 2 solved for any number of summands; l_1 sums of three or more summands PARTIAL.

| statement | status |
|---|---|
| A: p >= 2, any k, d+1 points | proved by hand (2 <= p <= 4 already in Chalmers, Zenodo 23565543) |
| B: p = 1, all a_i <= 2; all but one a_i = 1; equal a with ka+1 a prime power | proved by hand |
| C: p = 1, normed plane or line + E^a + E^b; all three-summand cases with min a_i <= 2; (1,1,a,b) | proved, with ball-arithmetic certificates |
| D: growth condition a_j >= 32*1000^(j-2) (a_1+...+a_{j-1})^2; two further summands >= C of arbitrary ratio | proved (C not explicit; uses the certified blocks) |
| E: two summands, 1 <= p <= p_0, all a, b | proved (p_0 not explicit) |
| F: three summands, 3 <= a <= b <= c, a+b+c <= 24 | certified case by case (174 cases) |
| p = 1, k >= 3 in general; p in (p_0,2) for all a, b | OPEN |

Next steps for a successor: (1) make C(3) explicit in Theorem D(ii) and certify the rest, which would settle a_1 = 3 except the range a_2 < C(3) with a_3 large;
(2) three-factor good blocks (y-radii prescribed in two factors) for ratios a_1:a_2:a_3 bounded: they exist numerically with 6 to 9 points;
(3) blocks uniform in p up to p = 2.
Dead ends are listed in PROOF.md, section 10.

Scripts: kraw.py, certify_blocks.py, check_triangles.py, certify_direct.py (log: certify_direct.log), float_assembly.py (evidence only).
