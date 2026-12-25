> **ID:** `Wave 44.5` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2016
> **Target / Source:** [MathOverflow 252088](https://mathoverflow.net/q/252088)
> **Verification Status:** ✅ Fully verified in Lean 4 · [exact scope and replay](../../../formalization/SCOPES.md)
> **Scope & Prior-Work Credit:** Nielsen recurrence (OEIS A003000) and Holub–Shallit (2016) establish the recurrence/limit; retained contribution is transcendence.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-44-5.md)

---

# Transcendence of the limiting probability of an unbordered word

## Statement

Fix an integer $`q\ge2`$ and a $`q`$-letter alphabet. A nonempty word $`w`$ is *bordered*
(has a *bifix*) if some nonempty proper prefix of $`w`$ equals the suffix of the same
length; otherwise it is *unbordered* (bifix-free). Let $`a_m=a_m^{(q)}`$ be the number of
unbordered words of length $`m\ge1`$ and

```math
f_q(z)=\sum_{m\ge1}a_m z^m ,\qquad f_q(z)=qz+qz f_q(z)-f_q(z^2)
```

(the empty word is not counted, so $`f_q(0)=0`$; the functional equation and the
probability statement below are those of the source). The source,
[MathOverflow 252088](https://mathoverflow.net/q/252088) (D. Ror, 2016, unanswered when
checked in December 2026), notes that the probability that a uniform word of length
$`n`$ is unbordered tends to $`1-f_q(q^{-2})`$ and asks in (Q2) whether these values are
rational or algebraic, and in (Q1) for a "nice" closed form of $`f_q`$.

**Theorem.** For every integer $`q\ge2`$:
1. $`f_q`$ continues meromorphically to the open unit disc; its poles are exactly the
   points $`z`$ with $`z^{2^j}=1/q`$ for some $`j\ge0`$, all simple, and the unit circle is
   a natural boundary. Hence $`f_q`$ is transcendental over $`\mathbb C(z)`$ and not D-finite.
2. For every algebraic $`\alpha`$ with $`0<|\alpha|<1`$ that is not a pole,
   $`f_q(\alpha)`$ is transcendental. In particular $`f_q(q^{-2})`$ and the limiting
   unbordered probability $`1-f_q(q^{-2})`$ are transcendental (for $`q=2`$ the latter is
   $`0.26778684021788911238\ldots`$).

This answers the rationality/algebraicity part of (Q2). It does not rule out every
informal "nice expression" in (Q1).

## Original formulation

**Theorem.** For every integer q≥2, the quantity f_q(q⁻²) and hence the limiting probability 1−f_q(q⁻²) that a uniform q-letter word is unbordered are transcendental. This answers the rationality/algebraicity clause of [D. Ror's 2016 question, MO252088](https://mathoverflow.net/questions/252088/the-functional-equation-fx-qx-qxfx-fx2). In addition, the generating function f_q is not D-finite: it extends meromorphically to the open unit disk with exactly the simple poles z^(2^j)=1/q, j≥0, and the unit circle is a natural boundary even for meromorphic continuation. At every nonzero algebraic point of the disk outside this pole set its value is transcendental.

No claim is made that every vaguely defined “nice expression” in the question's Q1 is impossible. Non-D-finiteness precisely rules out algebraic functions and functions satisfying a finite polynomial-coefficient linear differential equation.

## The pole at 1/q does not cancel

Normalize f_q(0)=0, as in the functional equation; the empty word is not counted in the series. Let a_m be the number of unbordered words of positive length m. The source equation is

```math
f_q(z) = [qz-f_q(z^2)]/(1-qz).
```

Because 0≤a_m≤q^m, the series is holomorphic on |z|<1/q. Its value at q⁻² is bounded by the geometric series Σ_(m≥1) q^(−m) minus q⁻³, since at length two precisely q words (equal pairs) must be excluded. Thus f_q(q⁻²)≤1/(q−1)−q⁻³<1. The numerator is analytic near z=1/q with nonzero value there, so z=1/q is a simple pole. Its residue is (f_q(q⁻²)−1)/q.

Applying the same equation repeatedly extends the function meromorphically from each disk of radius r<1 to its square-root-radius disk. Its only possible new poles are square roots of existing poles and z=1/q. Every square root a of an existing pole is a genuine simple pole, since a≠1/q and derivative 2a of the squaring map is nonzero; the analytic qz term cannot cancel it. This proves the complete pole list and orders. Their radii tend to one and their arguments are all dyadic multiples of 2π at the corresponding orders, so poles accumulate at every point of the unit circle. A meromorphic continuation across any such point would have nonisolated poles inside its domain, a contradiction. A D-finite function has only finitely many possible singular points in the finite plane, at zeros of the leading polynomial in its equation, so f_q is not D-finite. Separately, an algebraic function has only finitely many possible poles, since its values near poles can diverge only at roots of the leading coefficient of an algebraic equation for it. Thus f_q(z) is transcendental over the algebraic closure of Q(z), as needed next.

## Mahler specialization

The vector F=(1,f_q)ᵀ satisfies the 2-Mahler system

```math
F(z) = A(z)\,F(z^2),\qquad A(z) = \begin{pmatrix} 1 & 0 \\ \frac{qz}{1-qz} & -\frac{1}{1-qz} \end{pmatrix}.
```

Its inverse is the polynomial matrix [[1,0],[qz,qz−1]]. The only singular point relevant to orbital regularity is z=1/q, so every nonzero algebraic α with |α|<1 and α^(2^j)≠1/q for all j is regular. In particular α=q⁻² is regular. [Nishioka's specialization theorem, as stated and reproved by Adamczewski–Faverjon, Theorem 1](https://faverjon.perso.math.cnrs.fr/AdamczewskiFaverjon_Nishioka.pdf) identifies the transcendence degree of the values at such α with the transcendence degree of the functions over algebraic rational functions. Here it is one, since the first function is 1 and the other is transcendental. Thus f_q(α) is transcendental, and so is 1−f_q(q⁻²).

### Direct specialization used by the unconditional Lean proof

The Lean proof instead applies the classical auxiliary-polynomial argument to the polynomial inverse recurrence. If both $`\alpha`$ and $`f_q(\alpha)`$ are algebraic, put them in a common number field of degree $`D`$ and clear a common denominator. At depth $`n`$ in the squaring orbit, both values have integral numerators over the original denominator raised to $`2^n`$, and all their numerator conjugates are bounded by $`C^{2^n}`$ for a fixed $`C`$. Take a nonzero integer auxiliary polynomial of degree at most $`m`$ in each variable whose first $`m^2`$ coefficients vanish after substituting $`f_q`$. Such a polynomial exists by the linear constraints on its $`(m+1)^2`$ coefficients. The absence of a polynomial relation implies that its analytic specialization is nonzero at all sufficiently late orbit points. At those points the integer field norm gives a lower bound proportional to $`C^{-2mD\,2^n}`$, whereas the vanishing order gives an upper bound proportional to $`|\alpha|^{m^2 2^n}`$. Taking $`m`$ large makes the latter strictly smaller for large $`n`$, a contradiction. This checks all regular algebraic points, not just the special rational point.

*Hypotheses of the cited theorem, checked (verification campaign).* Adamczewski–Faverjon
(C. R. Math. 361 (2023) 1011–1028), Theorem 1, restating Ku. Nishioka (J. reine angew.
Math. 407 (1990)): if $`f_1,\dots,f_m\in\overline{\mathbb Q}\{z\}`$ (convergent power series
with algebraic coefficients) satisfy a system of their form (1),
$`(f_1(z),\dots,f_m(z))^{\top}=A(z)\,(f_1(z^{d}),\dots,f_m(z^{d}))^{\top}`$ with
$`A\in\mathrm{GL}_m(\overline{\mathbb Q}(z))`$ and an integer $`d\ge2`$ (their "$`q`$"; here
$`d=2`$, unrelated to the alphabet size), and $`\alpha\in\overline{\mathbb Q}`$,
$`0<|\alpha|<1`$, is *regular*, meaning $`A(\alpha^{d^k})`$ is defined and invertible for
every $`k\ge0`$, then $`\mathrm{tr.deg}_{\mathbb Q}(f_1(\alpha),\dots,f_m(\alpha))=\mathrm{tr.deg}_{\overline{\mathbb Q}(z)}(f_1(z),\dots,f_m(z))`$.
Here $`F=(1,f_q)^{\top}`$ has integer coefficients and positive radius of convergence
$`1/q`$; $`A(z)`$ above is exactly of the form (1), defined except at $`z=1/q`$, with
$`\det A(z)=-1/(1-qz)\neq0`$ wherever defined. So $`\alpha`$ is regular iff
$`\alpha^{2^k}\ne1/q`$ for all $`k\ge0`$, i.e. iff $`\alpha`$ is not a pole of $`f_q`$. For
$`\alpha=q^{-2}`$, $`\alpha^{2^k}=q^{-2^{k+1}}\neq q^{-1}`$, and $`\alpha`$ lies inside the
disc of convergence. The right-hand side equals $`1`$ because $`f_q`$ is transcendental
over $`\mathbb C(z)\supseteq\overline{\mathbb Q}(z)`$ (previous section).

For completeness, the probability interpretation is as stated by the source: the shortest nonempty border of a bordered word of length n has length m≤n/2 and is unbordered. If a shortest border were longer, the word's period d=n−m would imply period 2d<n and hence a shorter border. A strictly shorter border of the shortest border would itself prefix and suffix the full word. Conversely putting an unbordered m-word at both ends leaves it as the shortest border. Counting the free middle gives the finite identity a_n/q^n=1−Σ_(m=1)^(floor(n/2)) a_m/q^(2m), whose limit is the one above.

## Prior and scope

The recurrence, unbordered count interpretation, density's series and several finite coefficients are prior. [Genbox PR 87004](https://github.com/lefttosolve2/open-math-agents/pull/87004), per [exact statement and review](https://lefttosolve.com/p/mo-252088), checked finite coefficients for q=2,3 only. The general Mahler theorem and the general relation between nonrational Mahler functions and the unit-circle boundary are also prior; the explicit noncancelling pole proof establishes the hypotheses here and gives the exact regular points. No reference found in searches keyed by bifix-free/unbordered probability, Mahler, source ID and public proof repositories gave the requested transcendence statement. Provisional priority, not a peer-review claim.

## Prior work and what is new

- The recurrence $`a_{2n+1}=qa_{2n}`$, $`a_{2n}=qa_{2n-1}-a_n`$, the functional equation and
  the limiting probability $`1-f_q(q^{-2})`$: P. T. Nielsen, IEEE Trans. Inform. Theory
  IT-19 (1973) 704–706; OEIS [A003000](https://oeis.org/A003000) ($`q=2`$); Holub–Shallit,
  *Periods and borders of random words*, STACS 2016,
  [arXiv:1509.05240](https://arxiv.org/abs/1509.05240), §4.1 and the table in §5
  ($`\lambda_2(0)=0.26778684021788911238`$, reproduced in this review to 30 digits).
- Meromorphic continuation by iterating the functional equation is standard; Calegari,
  [arXiv:2106.00578](https://arxiv.org/abs/2106.00578), §2, writes the same functional
  equation for unbordered words and proves (Proposition 2.2) the analogous pole statement
  — a simple pole at every $`2^k`$-th root of $`1/q`$ — for the closely related
  "1-unbordered" words.
- That a non-rational Mahler function has the unit circle as natural boundary is
  Randé's theorem (thèse, 1992, Théorème 4.3, as cited in Adamczewski–Faverjon's
  introduction; not opened here). The explicit pole argument above makes this
  self-contained for $`f_q`$.
- The transcendence of values is a direct application of Nishioka's theorem
  (Ku. Nishioka, J. reine angew. Math. 407 (1990); restated and reproved as
  Theorem 1 of Adamczewski–Faverjon, C. R. Math. 361 (2023); see also Ku. Nishioka,
  *Mahler Functions and Transcendence*, LNM 1631, 1996, not opened in this review).

What this writeup adds: the verification that $`f_q`$ is not rational (the pole at $`1/q`$
does not cancel because $`f_q(q^{-2})<1`$, and the full pole set follows), which is the
only hypothesis needed to apply Nishioka's theorem, and hence the transcendence of the
limiting unbordered probability for every $`q\ge2`$. No earlier statement of this
transcendence was found (December 2026 searches: arXiv listing queries "unbordered"/
"bifix-free" with "transcendental"/"Mahler"; Holub–Shallit; OEIS A003000/A242430; web
search; MO 252088 has no answers).

## Reproducibility

Pure proof; no computation is used. (In the campaign review, the unbordered counts were
brute-forced for $`q=2`$, $`n\le12`$; $`q=3`$, $`n\le8`$; $`q=4`$, $`n\le6`$ and matched the
functional equation; this is recorded in the review report and not bundled.)

## Lean ranked closure

[`wave44_5_ranked_closure`](../../../formalization/KiwiLean/Wave44_5Closure.lean)
proves transcendence of the actual limiting unbordered probability for every `q≥2`,
transcendence at every regular nonzero algebraic point in the disk, meromorphic
continuation, the exact simple-pole iff, the unit-circle natural boundary, and
non-D-finiteness of the actual word series. The direct affine auxiliary-polynomial
argument does not assume Nishioka specialization as an external premise.

From `formalization/`, run `./replays/check-wave44-5-cold.sh`. The strict
18-module cold replay passed with source hashes, warnings as errors,
`--error=hasSorry`, and 49 axiom reports using only `propext`, `Classical.choice`,
and `Quot.sound`. See [the verification record](../../../formalization/WAVE44-5-SCOPE.md).
