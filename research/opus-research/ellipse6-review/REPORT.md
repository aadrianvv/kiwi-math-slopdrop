# Referee report on `ellipse6`

*AI-generated referee report. It has not been peer reviewed. Two referees worked on it in turn. The second read the first one's tools critically and reran them.*

## Verdict: correct

The claim is that the smallest convex geometry not representable by ellipses in the plane has seven elements. I found no error in the written proof, and the six-point certificate passes two separate exact checks. No mathematical fix is needed. Four optional wording remarks are at the end.

The result settles only the cardinality half of Question 1 of Adaricheva et al. The half about the smallest convex dimension stays open, and `PROOF.md` says so.

Files reviewed (sha256):

```
4239d67e42660441d013e51e198701082f978f6c03241e89216d51e728ee8619  PROOF.md
7ecec9e24ac8f6b3bc55fcfbd530db8028ad523c034d06194581e6f68a4053e1  certificate.txt.xz
2efb30e7ca12a7fc8d85d7d633f413a2d497c40b0a240a0bf8acf4bffbba755c  certificate.txt (unpacked)
34a48047ec23b2ebd707f899e0c5a770469cc5abb3def220a8d5701d55a2c99b  verify.cpp
c31563a4776a73bf58162660709f27a0ffd65382bd70afc5f708183f2cf598ba  crosscheck.py
```

## 1. The written proof

Each step was rederived by hand.

- **Lemma 1 (sufficient condition).** Correct. The downward induction covers every closed set: ∅ and X by convention, sets with one closed extension by (b), and sets with two or more as intersections of larger closed sets. Taking only minimal sets A in (a) is enough because the maximum grows with A.
- **Lemma 2 (from trigonometric polynomials to ellipses).** Correct. The matrix Q gives uᵀQu = 1 + 2ε(c0 + c3 cos 2θ + c4 sin 2θ), and (h − 1)/ε converges uniformly to f. There are finitely many strict conditions: (a) on a compact circle, (b) at single points. So one small ε serves all of them. The ellipses are nondegenerate, and f_0 = 0 (the unit circle) is allowed.
- **Padding to six points.** Correct. F' satisfies all axioms, and φ' = φ on subsets of X.
- **Lemma 3 (every geometry is reached by deletions).** Correct. The set A = K \ {y} is not empty and not X, so the program's loop over 1,...,62 includes it. Minimality of K is used correctly for the intersections.
- **Section 5 (seven points).** Correct, including the degenerate cases.
  - A trigonometric polynomial of degree at most 2 has at most four zeros on the circle unless it vanishes. The vanishing case forces K_i = K_z.
  - If K_z is a segment, U_i is a union of at most two open arcs.
  - The count is sound: 20 arcs, at least two set changes in each, so at least 40 boundary points against at most 24. The directions u_R can be moved off the finitely many boundary points.
  - `seven.py` checks the axioms exactly. It also saw at most 4 boundary points in 30000 random pairs that included segments and points (floating point, a sanity test only).

## 2. The six-point certificate

**Exact check of all lines.** `exactcheck.py` accepted all 199572 lines of the delivered file. The first referee's long run had finished, and its input was byte-identical to the delivered certificate. I also repeated the whole run from a fresh unpacking of `certificate.txt.xz`; the outcome is recorded in Section 5.

The method differs from `verify.cpp`:

| | `verify.cpp` | `exactcheck.py` |
|---|---|---|
| Positivity on the circle | Bernstein coefficients and halving | factoring the quartics over Z, isolating all real roots, exact signs between and at the roots |
| Geometry | given by the enumeration, then conditions (a) and (b) tested | computed from the six functions, with no target given |
| Lemmas used | 1, 2, 3 | only the perturbation argument of Lemma 2 |

I read `exactcheck.py` line by line. Points tested:

- *No missed crossing.* Root brackets need a sign change, their number must equal a Sturm count written in plain integers, and all brackets must be disjoint. The point t = ∞ is handled separately.
- *Trust in the factoring library.* Multiplying the factors back gave the original quartic in all 22500 cases tried.
- *Ties.* If x is in the computed closure of A but not in A, the tool requires max_A f > f_x at every crossing too. This is what the perturbation in Lemma 2 needs. `selftest.py` confirms that tangencies and harmful triple points are rejected.

The two programs share no code. They share the file format, the basis (1, cos, sin, cos 2θ, sin 2θ), and the half-angle substitution, which `formulas.py` verifies symbolically.

**Enumeration and coverage.** `enumerate.cpp` builds convex geometries upward, by joining maximal chains. The author's program works downward, by deleting closed sets.

- It finds 199572 classes, all satisfying the axioms. The number of labelled geometries is 133059751.
- Both numbers agree with published values: [OEIS A224913](https://oeis.org/A224913) and [A119770](https://oeis.org/A119770).
- The geometry computed from line k equals the k-th canonical mask of this enumeration for every k. So each class is covered exactly once.

## 3. Review of `verify.cpp`

- **Formulas.** `formulas.py` proves symbolically that the parametrisation, the Bernstein coefficients (times 12), the values at t = a/64 and the halving step (times 16) are right, for both half circles. The two closed half circles cover the circle.
- **Integer size.** Under the program's input limit of 32767, initial Bernstein values are at most 9436896 < 2^24. One halving multiplies the bound by at most 16. After 14 halvings the values stay below 2^80, well inside 128 bits. The bounds stated in the proof (2^40 and 2^96) are true but loose. A run compiled with the undefined-behaviour sanitizer, which traps signed overflow, was clean.
- **Logic.** Minimal sets, the choice of closed sets in (b), the canonical form and the order of the lines are all correct. Missing, out-of-range and trailing input is refused.
- **Damaged input.** `mutate.py` damaged 3000 lines in six ways. `verify.cpp` rejected all 2619 lines that `exactcheck.py` found to be wrong, and none of the undamaged lines. It also rejected 18 lines that were still valid. That is the harmless direction: it is cautious because (b) is tried only in 258 directions.

The author's `verify.cpp` and `crosscheck.py` were rerun and printed exactly the output stated in `PROOF.md`.

## 4. Source question and literature

Question 1 of [arXiv 2206.05636](https://arxiv.org/abs/2206.05636) reads: "What is the smallest cardinality of the base set and the smallest convex dimension of a geometry that cannot be represented by ellipses on the plane?" `PROOF.md` quotes it correctly. The definitions match: φ(∅) = ∅, the same axioms, and closure by convex hull of the union. That paper lets circles have radius 0. The answer does not depend on whether degenerate ellipses are allowed, because part 1 uses nondegenerate ones and part 2 excludes degenerate ones as well.

I found no earlier published answer in web searches, arXiv listings, or the two citing papers listed by OpenAlex. The closest works are:

- J. Kincses, [arXiv 1701.03333](https://arxiv.org/abs/1701.03333): some convex geometry is not representable by ellipses, with no explicit size.
- Adaricheva, Agarwal and Nevo, [arXiv 2308.07384](https://arxiv.org/abs/2308.07384): about spheres. It does not settle the planar question.
- Y. Song, [arXiv 2512.14972](https://arxiv.org/abs/2512.14972): two ellipses in a pentagon satisfy the weak carousel rule. The pentagon's corners are points, so this gives no non-representable geometry for ellipses. The paper leaves such extensions open (its Question 14).

## 5. How to rerun

Python needs numpy, sympy and python-flint. Run from this folder, with a scratch folder `$T`.

```
xz -dc ../ellipse6/certificate.txt.xz > $T/cert.txt
g++ -O2 -std=c++17 enumerate.cpp -o $T/enumerate && $T/enumerate > $T/geoms6.txt
    classes 199572 labelled 133059751 non-geometries 0
python3 exactcheck.py $T/cert.txt $T/check.out                 # about 13 minutes
    lines 0..1000000000: good 199572, bad 0
python3 compare.py $T/geoms6.txt $T/check.out
    ... RESULT: every class certified
cut -d' ' -f2 $T/check.out | cmp - $T/geoms6.txt               # no output: equal line by line
python3 selftest.py                                            # degenerate inputs rejected, random inputs agree
python3 formulas.py                                            # formulas correct; bound 2^79.2
python3 seven.py                                               # 106 closed sets; at most 4 boundary points
python3 ellipse_sanity.py $T/cert.txt $T/check.out 200
    ellipse families equal to the exact family: 200 not equal: 0
sed 's/if (bad < 10) printf/printf/' ../ellipse6/verify.cpp > $T/va.cpp && g++ -O2 -o $T/verify_all $T/va.cpp
python3 mutate.py $T/cert.txt $T/geoms6.txt $T/verify_all
    ... WRONGLY ACCEPTED by verify: 0
```

Full rerun on the freshly unpacked delivered file: 199572 good, 0 bad, 13 minutes, output identical to the first run. `compare.py` then reported that every class is certified.

## 6. Not verified

- The compiler, the Python interpreter, the hardware and the python-flint library are trusted, apart from the tests above.
- The journal version of the source paper was behind a login. The wording was compared with the arXiv version only.
- The literature search cannot exclude an unpublished or unindexed answer.
- Section 6 of `PROOF.md` (how the certificate was found) was not checked. The proof does not use it.
- No human expert has reviewed the argument.

## 7. Optional remarks for the author

1. Say where the seven-point example comes from. The `README.md` credits an earlier note in this repository, but `PROOF.md` does not.
2. Cite Kincses, who first showed that ellipses do not suffice, and Song's recent paper.
3. In Section 1, say that φ(∅) = ∅ is part of the source's definition, not only a convention.
4. The integer bound can be sharpened to 2^80.
