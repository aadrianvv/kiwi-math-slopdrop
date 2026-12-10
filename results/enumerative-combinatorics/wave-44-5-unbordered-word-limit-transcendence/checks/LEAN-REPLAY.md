# Lean scope and replay: Wave 44.5

The formalization starts with **actual words** over `Fin q` and the
shortest proper positive border. The exact prefix/middle/prefix
bijection yields the count identity and the functional equation; the
normalized counts converge to the explicitly defined unbordered-word
probability limit.

Lean checks the uncancelled first pole, the square-root pullback
residue, and the compatibility of the increasing meromorphic domains.
It proves that the poles on the open unit disk are precisely the simple
roots `z^(2^j)=1/q`; the dyadic poles approach every point of the unit
circle, preventing even meromorphic continuation across it. It derives
failure of algebraic polynomial identities and of linear differential
equations independently: the leading polynomial would have to vanish
at all of the infinitely many positive radial poles. For a differential
equation, the i-th derivative has pole order i+1, so its leading term
cannot cancel against lower derivative orders.

The **sole external hypothesis** for the two transcendence-of-values
theorems is `NishiokaAffine`, the affine two-component case of
[Nishioka's specialization theorem, as re-proved by Adamczewski–Faverjon,
Theorem 1](https://arxiv.org/abs/2210.14528). For an equation
`f(z^2)=A(z)f(z)+B(z)` with rational polynomial `A,B`, write it as the
system for `(1,f)` with matrix `[[1,0],[B,A]]` from z to z², or with
its inverse in the opposite direction. Both are regular at a point in
the forward orbit exactly when A is nonzero there. Lean checks the
rational coefficients, analytic germ and meromorphic extension, the
affine equation, the nonalgebraicity of the germ, the avoidance of the
orbit singularity at the specific point q⁻², and the passage to the
actual probability limit. The `IsAlgebraic ℚ` assumption in the general
regular-point theorem is only on the argument, not the value.

This answers the rationality/algebraicity question of
[MathOverflow 252088](https://mathoverflow.net/q/252088) and formalizes
the exact pole and non-D-finite companion claims. It does not interpret
the source's informal request for a “nicer formula” as a theorem. The
word recurrence and density series were prior; the formalization does
not change that credit or claim a new proof of Nishioka.

With the pinned Mathlib environment, from the repository root:

```sh
bash formalization/replays/check-wave44-5.sh
```

The script builds the entry point, rechecks all 12 support modules and
the entry point with warnings-as-errors, and prints the headline axiom
dependencies.
