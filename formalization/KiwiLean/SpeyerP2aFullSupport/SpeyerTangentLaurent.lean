module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerLatticeEval
public import KiwiLean.SpeyerP2aFullSupport.SpeyerTangentCut

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped MonoidAlgebra
variable {G K V : Type*} [CommGroup G] [Field K] [AddCommGroup V] [Module ℝ V]

noncomputable def tangentLattice (embed : G → V) (S : Set V) (p : V) : G → ℚ :=
  fun x => indicator (tangentAt S p) (embed x)

theorem tangentLaurentCut (embed : G → V) (φ : ℚ[G] →+* K)
    (L : V →ₗ[ℝ] ℝ) (c : ℝ) (S : Set V) (hS : Convex ℝ S) (p : V)
    (W : EvalWitness etaLattice φ (tangentLattice embed S p))
    (Wl : EvalWitness etaLattice φ (tangentLattice embed (atMost L c S) p))
    (Wr : EvalWitness etaLattice φ (tangentLattice embed (atLeast L c S) p))
    (Wf : EvalWitness etaLattice φ (tangentLattice embed (onCut L c S) p)) :
    W.value = Wl.value + Wr.value - Wf.value := by
  apply evalW_cut_value etaLattice_injective
  funext x
  exact tangent_cut_indicator L c S hS p (embed x)

#print axioms tangentLaurentCut
end KiwiLean.Speyer.Structure
