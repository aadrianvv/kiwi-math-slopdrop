module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-!
# Turn a free homotopy of loops into a conjugating connector

The two ways around the square from its lower left to its upper
right corner are homotopic in the square. Mapping into the target
with the free homotopy gives the desired based conjugacy after
cancelling one vertical connector. This is a generic topological
lemma; the Goldberg marking is a downstream instance.
-/

namespace KiwiLean.R400.FreeLoopMarking

open Set unitInterval
open scoped Topology
noncomputable section

def squareLeft : Path ((0 : I), (0 : I)) ((0 : I), (1 : I)) where
  toFun u := (0, u)
  continuous_toFun := continuous_const.prodMk continuous_id
  source' := rfl
  target' := rfl

def squareRight : Path ((1 : I), (0 : I)) ((1 : I), (1 : I)) where
  toFun u := (1, u)
  continuous_toFun := continuous_const.prodMk continuous_id
  source' := rfl
  target' := rfl

def squareBottom : Path ((0 : I), (0 : I)) ((1 : I), (0 : I)) where
  toFun u := (u, 0)
  continuous_toFun := continuous_id.prodMk continuous_const
  source' := rfl
  target' := rfl

def squareTop : Path ((0 : I), (1 : I)) ((1 : I), (1 : I)) where
  toFun u := (u, 1)
  continuous_toFun := continuous_id.prodMk continuous_const
  source' := rfl
  target' := rfl

theorem squareRoutes_homotopic :
    (squareBottom.trans squareRight).Homotopic (squareLeft.trans squareTop) := by
  let _ : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  exact SimplyConnectedSpace.paths_homotopic _ _

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- A continuous family of closed loops joining δ to γ supplies
the connecting path witnessing based conjugacy. -/
theorem exists_connector_of_free_loop_homotopy
    (δ : Path x x) (γ : Path y y) (H : C(I × I, X))
    (atZero : ∀ u, H (0, u) = δ u) (atOne : ∀ u, H (1, u) = γ u)
    (closed : ∀ s, H (s, 0) = H (s, 1)) :
    ∃ β : Path x y, ((β.trans γ).trans β.symm).Homotopic δ := by
  have a : x = H (0, 0) := (δ.source.symm.trans (atZero 0).symm)
  have b : y = H (1, 0) := (γ.source.symm.trans (atOne 0).symm)
  have c : y = H (1, 1) := (γ.target.symm.trans (atOne 1).symm)
  let β := (squareBottom.map H.continuous).cast a b
  refine ⟨β, ?_⟩
  have mapped := (squareRoutes_homotopic.map H).pathCast a c
  have right : (squareRight.map H.continuous).cast b c = γ := by
    ext u
    exact atOne u
  have left : (squareLeft.map H.continuous).cast a (δ.target.symm.trans (atZero 1).symm) = δ := by
    ext u
    exact atZero u
  have top : (squareTop.map H.continuous).cast (δ.target.symm.trans (atZero 1).symm) c = β := by
    ext u
    exact (closed u).symm
  rw [Path.map_trans, Path.map_trans,
    Path.cast_trans _ _ a b c, Path.cast_trans _ _ a (δ.target.symm.trans (atZero 1).symm) c,
    right, left, top] at mapped
  exact ((mapped.hcomp (Path.Homotopic.refl β.symm)).trans
    (Path.Homotopic.trans_assoc δ β β.symm)).trans
      (((Path.Homotopic.refl δ).hcomp (Path.Homotopic.trans_symm β)).trans
        (Path.Homotopic.trans_refl δ))

end
end KiwiLean.R400.FreeLoopMarking
