import KiwiLean.R412.ClockEdge
import KiwiLean.R412.JointLift

/-!
# R412: the coherent final pseudometric is dominated by graph distance

A local lift of each graph edge is enough. Its word computes
simultaneously the radial cost and all the two-net costs. One
and the same support check supplies the raw row bounds at each
level and thus all the profile and bump jumps.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet.Aligned
open Threshold Bump Bump.Parameters Markers

variable {X I B L E : Type*} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  [Fintype E] {N M m : ℕ} {aux : X → Prop} {b : ℝ} {S : Sheet X I B L E N}
  {J : S.Columns ↪ Fin m} {y : Point m} {C : Clock X I M N m}
  (O : S.Aligned J aux b y C) {Δ : ℝ} {V : StarPlan S.atlas E}
  {W : History X M} {D : PseudoMetricSpace X}

theorem graph_step (h : S.parts = V.parts) (H : V.Incidence) (F : S.Flats)
    (hb : (Fintype.card E:ℝ) ≤ b) (hΔ : 1 ≤ Δ) (hn : ∀ e, (S.ruler e).norm = 1000000*Δ)
    (hw : C.Complete W) (h0 : ∀ u v, pdist (W.previous 0) u v = 0)
    (hj : V.Joint O.vector b (C.delta W N) D)
    {x z : X} (ha : S.graph.Adj x z) (hp : V.together x z)
    (he : ∀ e, x ∈ S.support e → z ∈ S.support e →
      (S.ruler e).paired.Adj x z ∧ |(S.ruler e).ρ x-(S.ruler e).ρ z| ≤ S.D) :
    pdist D x z ≤ 1 := by
  obtain ⟨p,hp',U,hu,hc⟩ := H.common hp
  have hh (a) : (V.parts x z p).cost (O.vector a)/b ≤ 1 := by
    rw [hc _ (O.vector_tied F a)]
    apply (div_le_one O.pos).mpr
    calc
      _ ≤ ∑ _e ∈ U, (1:ℝ) := by
        refine sum_le_sum ?_
        intro e hmem
        obtain ⟨ha',hd⟩ := he e (hu e hmem).1 (hu e hmem).2
        exact O.vector_step hΔ e (hn e) ha' hd a
      _ = (U.card:ℝ) := by simp
      _ ≤ _ := (show (U.card:ℝ) ≤ Fintype.card E by exact_mod_cast card_le_univ U).trans hb
  have ht (j : ℕ) (hle : j ≤ N) : pdist (C.profile j) x z ≤ 1 := by
    let a : Fin (N+1) := ⟨j,Nat.lt_succ_of_le hle⟩
    exact ((O.pricing a).2 x z p hp').trans (by rw [h]; exact hh (some a))
  exact hj.upper _ _ p (mem_filter.mp hp').2 1 (O.delta_step hw h0 ha ht N le_rfl) hh

end KiwiLean.R412.Adaptive.Sheet.Aligned
