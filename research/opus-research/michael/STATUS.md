# Status: Michael's nowhere-zero selection problem (Question 3.2 / Problem 395)

*AI-generated research draft, not peer reviewed.* Proofs and exact source wording: `PROOF.md`.

**Verdict.** Finite-deficiency form: DISPROVED (Theorem A). Deficiency-one form: true for separable Y (Theorem B);
nonseparable Y OPEN here, except for Proposition C (Hilbert Y, separable metrizable base).

## Literature search (22 December 2026)

No earlier solution found by the author's search, **but see the priority question raised by the referee** (a sentence in Repovš–Semenov's 1998 book crediting Dranishnikov with a counterexample; discussed in the last section of `PROOF.md`). An empty result is weak evidence.

* Read: Michael's chapter; the passage around Question 32 in Gutev's survey.
* Text-searched for "deficien", "avoid", "finite codim": *Open Problems in Topology II* (Pearl, 2007). Nothing on Problem 395.
* topologybyexample.com still lists the deficiency-one form as an open problem ("Michael's 0-avoiding selection for codimension-1 subspaces").
* Titles of the 22 works that OpenAlex lists as citing Michael's *Continuous selections avoiding a set* (1988).
* Word searches: web, arXiv, Zenodo, OpenAlex, zbMATH Open, hexagonmath.org. The Zenodo results were mostly irrelevant, so that check is weak.
* Not read: Repovš–Semenov's book and surveys, Dobrowolski–van Mill, Dranishnikov, Toruńczyk–West. MathSciNet not accessible.

## Deficiency one, nonseparable Y: what was tried

* Reduction to a separable subspace Y_0 with φ(x) ∩ Y_0 l.s.c. For X separable metrizable and deficiency ≤ 1 this works (proof of Prop. C), but
  φ(x) ∩ Y_0 may equal Y_0 at some points, so its deficiency varies between 0 and 1, and by Theorem A such fields can fail. The room
  outside Y_0 must be used. For a Hilbert space two vectors suffice; for general Banach Y this is not done.
* For general paracompact X, closed charts are indexed by an uncountable family with no σ-discrete refinement
  (example: φ(x) = e_x^⊥ in l_2([0,1]), X = [0,1], where the charts have finite pieces).
* Turning Theorem A into a deficiency-one example: over the Hilbert cube X, set φ(y) = e_y^⊥ in l_2 ⊕ l_2(X) at the inactive y. This is l.s.c. of
  deficiency exactly one, but d(y,a)e_a + d(y,b)e_b (a, b inactive) is a nowhere-zero selection. Killing such selections needs test balls for all finite
  sets of coordinates of an uncountable index set, inside one compact space, with coordinate weights that dominate all but finitely
  many others. One common weight function on an uncountable set is impossible (the weights would tend to infinity off finite sets).
  Weights depending on the finite set (coherent families on ω_1, orderings, repeated blow-ups) were sketched without success.
* Useful reduction (compact X, constant deficiency one): a compact counterexample contains a minimal closed one, and in it every closed chart is
  nowhere dense. This was only sketched, not written out.
