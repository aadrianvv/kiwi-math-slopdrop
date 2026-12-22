# Deformed monotone Hurwitz numbers: real-rootedness and interlacing

AI-generated research draft. Not peer reviewed.

**Verdict: PARTIAL.** Conjectures 3.13 and 3.14 remain open in general. No counterexample was found.
The one new case proved here is Conjecture 3.14 for (g,n) = (0,3), and it relies on a formula from a
recent preprint.

## Credits: what is not ours

- **The conjectures and the polynomials** are due to Xavier Coulter, Norman Do and Ellena Moskovsky
  (arXiv:2308.04015). They also proved the cases (g,n) = (0,1) and (1,1).
- **Real-rootedness and simplicity of all the roots in genus 0** is a theorem of Bowen Zuo and Xiaojuan Luo,
  *Simple real zeros of genus-zero deformed monotone Hurwitz polynomials* (arXiv:2612.31266, 13 December 2026).
  In particular, Step 2 below is a special case of their Theorem 1. The two-part interlacing (0,2) is theirs too.
- **Formula (1), on which the proof below rests entirely,** is their Proposition 2, and the notation Q_m, Z is
  taken from their paper. They derive it from Theorem 2.7 of Valentin Bonzom, Guillaume Chapuy, Séverin
  Charbonnier and Elba Garcia-Failde, *Topological recursion for Orlov-Scherbin tau functions, and
  constellations with internal faces* (arXiv:2206.14768).
- **Turán's inequality** for Legendre polynomials and the Legendre recurrences are classical.
- **What is added here** is the comparison of arguments (Steps 1, 3 and 4), which gives the interlacing for
  (g,n) = (0,3). Zuo and Luo state that Conjecture 3.14 is outside the scope of their paper. This note is a
  direct follow-up to their work and would not exist without it.

## Source question

X. Coulter, N. Do, E. Moskovsky, *Integration on complex Grassmannians, deformed monotone Hurwitz
numbers, and interlacing phenomena*, https://arxiv.org/abs/2308.04015 (Canad. J. Math. 2025).
For a fixed permutation of cycle type mu, H_{g,n}(mu) is 1/(mu_1...mu_n) times the sum of
t^(number of distinct larger entries) over transitive monotone factorisations of length
|mu| + 2g - 2 + n.

- **Conjecture 3.13.** For all g >= 0, n >= 1, mu_1,...,mu_n >= 1, H_{g,n}(mu) is real-rooted in t.
- **Conjecture 3.14.** H_{g,n}(mu) interlaces each of the n polynomials obtained by increasing one
  part mu_i by 1 (same g). Interlacing is weak: roots alternate, equalities allowed.

## What is known

| Case | Status |
|---|---|
| (g,n) = (0,1), (1,1), both conjectures | proved in the source paper |
| g = 0, all mu, Conjecture 3.13 with simple roots | Zuo-Luo, https://arxiv.org/abs/2612.31266 (preprint, Dec 2026); read, not refereed. They exclude Conjecture 3.14 and g > 0 |
| (g,n) = (0,2), Conjecture 3.14 | contained in Zuo-Luo, "Separation of the zeros" |
| (g,n) = (0,3), Conjecture 3.14 | proved below; I did not find it in the literature searched |
| r >= 100 d log(10d), both | earlier draft in partials/wave-16-6-monotone-hurwitz-uniform-genus |
| One part, genus 3 and 4 | claimed in preprints by others, known to me only from search results and a bibliography; not read |

## Theorem ((g,n) = (0,3))

For all a, b, c >= 1, H_{0,3}(a,b,c) interlaces H_{0,3}(a+1,b,c). The two polynomials share the root
t = 0 and no other. By symmetry the same holds for increasing b or c.

**Notation.** P_k is the Legendre polynomial; x = cos(theta), h = sin(theta), 0 <= theta <= pi;
Q_m = P_{m-1}(x) + i h P'_{m-1}(x)/m; Z_{abc} = e^{2 i theta} Q_a Q_b Q_c.

**Input (cited).** With x = (1+t)/(1-t), d = a+b+c and G = (1-t)^{-d} H_{0,3}(a,b,c),

    G_{abc}(x) = -(h/2) Im Z_{abc}.                                        (1)

This is Proposition 2 of Zuo-Luo with no remaining cycles. Their proof uses Theorem 2.7 of
Bonzom-Chapuy-Charbonnier-Garcia-Failde, https://arxiv.org/abs/2206.14768. I did not reprove (1).
It was checked exactly against the cut-and-join recursion for all 314 triples with a+b+c <= 22.

**Step 1: arg Q_m increases from 0 to (m-1) pi.** For m = 1, Q_1 = 1. Let m >= 2. The zeros r of
P_{m-1} are simple and lie in (-1,1), and P_{m-1}(+-1) != 0, so Q_m never vanishes. Away from those
zeros, tan arg Q_m = (1/m) sum_r h/(x-r), and each term has theta-derivative (1-rx)/(x-r)^2 > 0. So
the continuous argument starting at 0 increases, and passes one odd multiple of pi/2 at each of the
m-1 zeros. At theta = pi, h = 0 and Q_m is real, so the argument there is (m-1) pi.

**Step 2: zeros of G.** Let Phi be the continuous argument of Z_{abc} with Phi(0) = 0. By Step 1 it is
strictly increasing from 0 to (d-1) pi. By (1) the zeros of G in (-1,1) are the points where
Phi = j pi, 1 <= j <= d-2. Together with x = +-1 these are d zeros. G has degree at most d, since it is
a combination of the (x-1)^j (x+1)^(d-j), and G is nonzero. So these are all its zeros, all simple.

**Step 3: comparison of arguments.** Claim: for 0 < theta < pi, 0 < arg Q_{a+1} - arg Q_a < pi.
Im(Q_{a+1} conj Q_a) = h [ P'_a P_{a-1}/(a+1) - P_a P'_{a-1}/a ].
Use (x^2-1) P'_a = a (x P_a - P_{a-1}), (x^2-1) P'_{a-1} = a (P_a - x P_{a-1}), and
(2a+1) x P_a = (a+1) P_{a+1} + a P_{a-1}. This gives

    h Im(Q_{a+1} conj Q_a) = P_a^2 - P_{a-1} P_{a+1},                      (2)

which is positive on (-1,1) by Turan's inequality. The difference of continuous arguments is 0 at
theta = 0 and by (2) is never a multiple of pi on (0,pi), and its sine is positive there. So it stays
in (0,pi).

**Step 4: interlacing.** Let Phi+ be the argument of Z_{a+1,b,c}. Step 3 gives Phi < Phi+ < Phi + pi on
(0,pi). Let theta_j (1 <= j <= d-2) and theta+_j (1 <= j <= d-1) solve Phi = j pi and Phi+ = j pi. At
theta_j we have j pi < Phi+ < (j+1) pi, so theta+_j < theta_j < theta+_{j+1}. So the zeros in
(-1,1) strictly interlace. The map t = (x-1)/(x+1) is increasing from (-1,1) to (-infinity,0), sends
x = 1 to t = 0, and x = -1 to infinity. So H(a,b,c) has d-2 negative roots strictly interlacing the
d-1 negative roots of H(a+1,b,c), and both have the simple root 0. This is interlacing in the source's
weak sense. QED

**Not claimed.** Conjecture 3.14 in genus 0 for n >= 4, and anything new in positive genus.

## Exact checks (finite ranges, evidence only)

G/(x^2-1) is tested by a Euclidean algorithm with sign checks in integer arithmetic. Passing it
certifies strict interlacing and real-rootedness of both polynomials.

1. Conjecture 3.14, larger profile up to |mu| = 26, g <= 8: 32094 pairs per genus, no failure.
   The source tested 1430 cases, up to |mu| = 15.
2. Conjecture 3.14, smaller profile of size 26 to 30, g <= 3: 77255 pairs per genus, no failure.
3. One part: d = 20, 40, 60, 80 (each against d+1), g <= 160, and every fourth d from 3 to 39, g <= 60:
   no failure. G_g(d) also interlaced G_{g-1}(d+1) in all of these.
4. The disconnected polynomials were real-rooted in every case tested (d <= 16, r <= 34; d <= 21,
   r <= 30). So were the sums over set partitions of the cycles weighted by kappa^(number of
   components), kappa = 1/5, 1/2, 1, 2, 5, 40, for d <= 9, r <= 12. Some negative kappa fail. This
   family joins the connected (kappa -> 0) and disconnected (kappa = 1) cases.

## A lemma that handles equal poles

**Lemma.** Let q(y,v) be a real polynomial, nonzero whenever Im y > 0 and Im v > 0, of degree at most m
in v. Let A >= 0, and let k, g >= 0 be integers with g+k-1 >= m. Then [v^g] q(y,v)/(1-Av)^k is
real-rooted in y or zero.

*Proof.* Substitute v = s/(1+As) in the residue of q v^{-g-1}(1-Av)^{-k}. Then dv = (1+As)^{-2} ds and
1-Av = 1/(1+As), so the coefficient equals [s^g] of (1+As)^m q(y, s/(1+As)) times (1+As)^{g+k-1-m}.
The substitution maps the upper half-plane to itself, so the first factor is stable, and so is the
second. The s-coefficients of a real stable polynomial are real-rooted or zero. QED

For one part the all-genus series is q_d(y,v)/prod_{j<d}(1 - j^2 v), v = 1/N^2, y = x^2, up to a factor
independent of v. In floating-point tests (d = 6..12, 13 values of v) q_d had only real y-roots.
Proving that would bring one-part profiles into reach, but the poles j^2 are distinct, so the lemma
does not apply as it stands.

## Obstructions and dead ends

- **Termwise induction on cut-and-join fails.** In genus 0, G(7) interlaces the whole product sum for
  (8) but not the single term G(4)^2. For g >= 1, G_g(mu-e_i) with i not the first part can fail to
  interlace even the total product sum, e.g. g = 1, first part 3, (3,3,2) against (3,3,1).
- **No common interlacer across a fixed degree.** In floating point it fails at d = 14 between (2^7),
  g = 8, and (14), g = 0. At fixed g = 0, 1, 2 the gap is positive for even d from 6 to 16 but shrinks.
- **One variable per letter is not stable.** The permutation (1 3)(2 4) in genus 0 has coefficients
  4, 1, 9, 4, and stability would need 1*9 >= 4*4. Averaging over the conjugacy class also fails, e.g.
  type (2,2,2) with r = 7 (both found by random numerical tests).
- **Distinct poles.** The lemma for arbitrary stable q with poles j^2 needs
  [v^g](1+wv)^m / prod_{j<d}(1-j^2 v) to be real-rooted in w. This fails from g = 4 or 5 on for most
  d >= 20 tested (symbol_test.py), so more information about q_d is needed.
- **Several parts.** The numerator in v can have nonreal y-roots, e.g. for (3,3) (floating point).
- **Arbitrary contents.** [z^r] prod_{c in X}(1+(t-1)cz)/(1-cz) is not real-rooted for every set X of
  positive integers, so the specific contents matter.
- **Genus 0, n >= 4.** Three ways of writing G(mu) in terms of G(mu+e_i) failed: positive combinations
  of single-label deletions, a single extra label at infinity, and the average over s in [0,1] from
  1/(d+u) = integral of s^(d+u-1). In the last, small s breaks interlacing (tau.py), although the true
  pair interlaced in all 300 random profiles.

## Next step

For genus 0 and n >= 4, find a replacement for (2) that survives the extra cycles. For one part, prove
that q_d is real-rooted in y for all real v, then use its values at v = 1/j^2, where it factors
through the grid x = 1 - 2i/j, to treat distinct poles.

## Reproducing the checks

Python with python-flint, run from checks/.

| Command | Expected |
|---|---|
| `python threepart.py 22` | formula for 314 triples, identity (2) for a <= 40, 715 interlacing pairs |
| `python comp.py 26 8` then `python test.py 26 8` | every line ends `bad 0` (a few minutes) |
| `python comp.py 31 3` then `python test.py 31 3 26` | as in item 2 |
| `python one.py 40 60 4`; `python one.py 81 160 20` | empty failure lists (the second takes about 15 min) |
| `python disc.py 16 34` | third number on each line is 0 |
| `python comp.py 14 6` then `python kappa.py 9` | zero failures for positive kappa |
| `python pole_lemma.py` | `cases 5040 violations 0` |
| `python symbol_test.py` | list of bad g for each d |
| `python tau.py` | counts by s; the rows marked `true` have no False |

comp.py writes a pickle file into the current directory, which the test scripts read.
