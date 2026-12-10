module

public import KiwiLean.Wave44_5Support.Wave44_5NaturalBoundary
public import KiwiLean.Wave44_5Support.Wave44_5Nishioka
public import KiwiLean.Wave44_5Support.Wave44_5NonDfinite

@[expose] public section

/-!
The actual unbordered-word counts, limiting probabilities, functional
equation, simple poles, natural boundary, non-D-finiteness and failure of
algebraic germ relations are checked without external mathematical
premises. The two transcendence-of-values declarations take Nishioka's
general specialization theorem as an explicit input.
-/

#print axioms KiwiLean.Wave44_5.unbordered_limiting_probability_transcendental
#print axioms KiwiLean.Wave44_5.every_regular_point_transcendental
#print axioms KiwiLean.Wave44_5.fullExtension_exact_poles
#print axioms KiwiLean.Wave44_5.natural_boundary
#print axioms KiwiLean.Wave44_5.wordSeries_not_dfinite
