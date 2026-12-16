import KiwiLean.R412.SelectiveInstall
import KiwiLean.R412.UsedFirstCut
import KiwiLean.R412.OptimumGuess

/-! The exact finite initial drawing for the deterministic search.
The underlying real approximation need not attain the optimum.
Only the resulting bounded shape and its literal host incidence
go into the catalog of possible discrete guesses. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Diagram
open Adaptive Markers

variable {V₀ E₀ X : Type} [Fintype V₀] [Fintype E₀] [Nonempty E₀] [Fintype X] [Nontrivial X]
    {H : Diagram V₀ E₀} {G : SimpleGraph X} {D : ℕ}

theorem Scaled.used (A : H.Scaled G D) (hc : G.Connected) (x : X) :
    ∃ (V E : Type) (vFin : Fintype V) (eFin : Fintype E),
      let _ := vFin
      let _ := eFin
      ∃ (Y : Type) (M : MetricSpace Y),
        let _ := M
        ∃ (K : Diagram V E) (O : Host Y E) (p : V → Y) (F : Interpolation G Y),
          K.Drawn H ∧ K.Whole ∧ 2 ≤ Fintype.card E ∧
          Fintype.card V+3*Fintype.card E ≤ 100*(1+Fintype.card V₀+Fintype.card E₀)^2 ∧
          K.Intrinsic O p ∧ (∀ x y, gd G x y ≤ (D:ℝ) * dist (F.send x) (F.send y)) := by
  obtain ⟨R,M,B,F,q,I,hW,_,hi,⟨a⟩,he,hb⟩ := A.S.firstCut_from_scaled
    A.intrinsic A.whole hc A.send A.send.injective x A.jump (Nat.cast_nonneg D) A.inv
  let _ := M
  let V' := {z // A.S.RunEnd R.edges z} ⊕ A.S.LiveRun R.edges
  let E' := A.S.LiveRun R.edges × Bool
  let K : Diagram V' E' := (A.S.runDiagram R.edges).bisect
  have drawn : K.Drawn H :=
    Drawn.of_embedding (A.S.cutSplit R.edges).doubled a
  exact ⟨V',E',inferInstance,inferInstance,R.Space x,M,K,B,q,F,drawn,hW,he,hb,I,hi⟩

#print axioms Scaled.used

end KiwiLean.R412.Routing.Diagram

