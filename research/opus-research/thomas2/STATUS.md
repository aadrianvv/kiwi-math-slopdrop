# Thomas's conjecture via permutation modules: STATUS

AI-generated research draft, not peer reviewed. Work in progress (22 Dec 2026).

**Source.** S. Thomas, *Reducts of the random graph*, JSL 56 (1991) 176-181.

**Verdict so far: full conjecture NOT SOLVED.** A general finiteness theorem is being written up in PROOF.md.

**Route (different from `../thomas/`, which works on structures interpretable in (Q;<)).** Linear version, asked as an open
question by Evans (arXiv:2603.29606, Question 1.2): does F[M^k] have finite length for M finitely homogeneous? A negative
answer over a finite field disproves Thomas. State of the art (Yang-Bojanczyk-Klin, arXiv:2605.21681, Thm 7.3): binary free
amalgamation classes with generic order; they list the generic partial order and higher arity as open.

**Result being written.** If H is extremely amenable, oligomorphic, and all one-point orbits over finite sets are infinite
and primitive (more generally: over a finite-depth partial order of coordinates), then every F[Omega] has finite length,
for every field. Proof idea:
 1. extreme amenability makes coinvariants V -> V_H exact, so V^H embeds in V_H and dim V_H is additive;
 2. a "multiple difference" argument plus primitivity shows every nonzero subquotient of F[Omega] has a nonzero vector
    fixed by the stabiliser of a set of size <= D 2^D;
 3. 1+2 bound the length by a finite count of orbits.
Then: finitely many closed H-invariant subgroups of T^Omega (T finite group), hence finitely many reducts of a finite
cover that keep the fibration and the group induced on the base.
