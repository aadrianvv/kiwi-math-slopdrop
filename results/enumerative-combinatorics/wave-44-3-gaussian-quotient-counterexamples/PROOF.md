> **ID:** `Wave 44.3` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2022
> **Target / Source:** [MathOverflow 430710](https://mathoverflow.net/q/430710)
> **Verification Status:** 🟢 Lean 4 checks the full symbolic family; Lean plus a separate exact integer-polynomial replay checks the strict-comparison witness. [Lean scope](../../../formalization/SCOPES.md).
> **Scope & Prior-Work Credit:** Infinite q^3 counterexample family to the exact normalized Gaussian quotient in MO 430710. Earlier small-case checks mentioned in prose were previously run and are not bundled as executables.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-44-3.md)

---

# Dividing a nonnegative difference of Gaussian products can create a negative coefficient

## Statement

For polynomials $`U,V\in\mathbb Z[q]`$ write $`U\ge V`$ if every coefficient of $`U-V`$ is
nonnegative; $`\binom{n}{k}_q=[n]_q!/([k]_q![n-k]_q!)`$. Amdeberhan's question
([MathOverflow 430710](https://mathoverflow.net/q/430710), 18 September 2022; no answers as of
December 2026): if $`F=\binom AB_q\ge f=\binom ab_q`$, $`G=\binom DE_q\ge g=\binom de_q`$, $`FG`$
and $`fg`$ have equal degree, and $`F/g`$ and $`f/G`$ are polynomials, is
$`(FG-fg)/(Gg)=F/g-f/G\ge0`$?

**Theorem.** No. (a) For every positive integer $`b`$ with $`b\bmod 3\in\{1,2\}`$,
$`b\bmod4\in\{2,3\}`$, $`b\bmod5\in\{3,4\}`$ (e.g. $`b\equiv14\pmod{60}`$; smallest $`b=14`$), the
choice $`F=f=\binom{b+2}{2}_q`$, $`G=\binom42_q`$, $`g=\binom51_q`$ satisfies all hypotheses and
$`[q^3]\,(FG-fg)/(Gg)=-1`$. (b) With the same $`G,g`$ and $`F=\binom{27}{13}_q`$, $`f=\binom{33}{7}_q`$,
all hypotheses hold with $`F\ne f`$, $`G\ne g`$ (both comparisons strict somewhere), and again
$`[q^3]\,(FG-fg)/(Gg)=-1`$.

**Answer to [Amdeberhan's 2022 question](https://mathoverflow.net/questions/430710/inequality-on-polynomials): no.** Use Gaussian binomials

```math
F = f = \binom{16}{2}_q,\qquad G = \binom{4}{2}_q,\qquad g = \binom{5}{1}_q.
```

Then F≥f and G≥g coefficientwise, the two products FG and fg have the same degree, and both F/g and f/G are polynomials. Nonetheless the q³ coefficient of (FG−fg)/(Gg) is −1. In fact F=f=[b+2 choose 2]_q for any positive b≡14 (mod 60) gives the same obstruction. There is also a counterexample with F≠f and G≠g, below.

## Entirely symbolic proof of the family

The polynomials G and g both have degree four:

```math
G=1+q+2q^2+q^3+q^4 = \Phi_3(q) \Phi_4(q), \\
g=1+q+q^2+q^3+q^4 \quad = \Phi_5(q).
```

Thus G−g=q² and G≥g. The degrees of FG and fg are both 2b+4.

For the Gaussian binomial with two rows and b columns, the multiplicity of Φ_j is

```math
\lfloor (b+2)/j \rfloor - \lfloor b/j \rfloor - \lfloor 2/j \rfloor.
```

For b≡14 mod 60, it is one for each of j=3,4,5: b has residues 2,2,4 respectively. Therefore both required quotients are polynomials with integer coefficients (and so is F/(Gg)). The normalized difference is q²F/(Gg). Every nontrivial Gaussian binomial has coefficient 1 at q and constant term 1, so F=1+q+O(q²) as a formal series. But Gg=1+2q+O(q²). Hence the normalized difference begins q²−q³+O(q⁴), proving the negative coefficient without any search or machine certificate.

A slightly broader exact description of this particular family: any positive b with b mod 3 in {1,2}, b mod 4 in {2,3}, and b mod 5 in {3,4} has the same proof. The first such b is 14.

## Even both comparisons can be strict

Keep G,g the same, but take F=[27 choose 13]_q and f=[33 choose 7]_q. Both have degree 182 and F−f is coefficientwise nonnegative and nonzero. An independent coefficient certificate from the elementary partition recurrence is included in the replay; equal coefficients occur at 0,…,7 and their reciprocal positions, and positive differences at every index 8,…,174. This optional strengthening uses a finite exact computation only for this comparison.

The cyclotomic multiplicity formula above, now replacing 2,b by 13,14 or 7,26, gives Φ_5 dividing F and Φ_3 Φ_4 dividing f, as required. Both F and f have identical first four coefficients 1,1,2,3, because neither rectangle restricts any partition of size at most three. Hence the q³ coefficient in F/g−f/G is again −1, by the same formal quotient difference computation through degree three.

## Reproducing the Lean and exact arithmetic checks

- In `formalization/`, run `lake env lean -j1 -DwarningAsError=true KiwiLean/Wave44_3.lean`. The symbolic family is kernel-checked for all the listed residue classes.
- From this packet, run `python3 checks/verify_strict_certificate.py` (Python 3.10+, standard library; about 0.05 s; expected output `Wave 44.3: all strict-certificate premises passed (183 coefficients).`). This computation is theorem-critical for part (b) only; part (a) uses no computation outside Lean. It checks the finite premises of `StrictCertificate` by exact integer arithmetic: two factorial product identities, both monic divisions, degree, and low and componentwise coefficient comparisons. Lean derives the cubic coefficient from those premises.

## Prior and scope

The published question permits equality in either coefficientwise hypothesis, so the symbolic family alone answers it. The source comments mentioned empirical positivity but no counterexample. No matching answer was located in exact-ID, concrete-parameter and public proof-registry searches. Gatzweiler–Krattenthaler and [arXiv:2611.38489](https://arxiv.org/abs/2611.38489) concern positivity of a **single** polynomial quotient in a different same-upper-index setting, not the normalized difference here. No claim is made to contradict those results, or to priority without further checking.

## Prior work and what is new

The question is T. Amdeberhan's (MathOverflow 430710, 2022); its comments (an
exhaustive search over rows below 50 by the commenter Wolfgang) report only numerical evidence
for positivity, and it has no answer. It is related to, but not a special case of, the
Gaussian-polynomial inequalities studied by T. Amdeberhan and D. Callan, *Gaussian inequality*,
[arXiv:2304.03395](https://arxiv.org/abs/2304.03395) (Vessenes/Bergeron/Zanello conjectures).
Positivity of a single quotient $`\binom nk_q/\binom n\ell_q`$ is the conjecture of
M. Gatzweiler and C. Krattenthaler, [arXiv:2502.06032](https://arxiv.org/abs/2502.06032), proved by
S. Yang and Y. Zhong, [arXiv:2611.38489](https://arxiv.org/abs/2611.38489); neither concerns the
normalized difference here. The cyclotomic multiplicity count for Gaussian binomials is standard.
No earlier counterexample or answer was found; the counterexamples and the residue-class family
are what this writeup adds.
