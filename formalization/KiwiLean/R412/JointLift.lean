import KiwiLean.R412.AlignedRadial
import KiwiLean.R412.SingleStar

/-!
# R412: the lifted-label test for a coherent final metric

The actual word calculation supplies the one finite set of
directions used by all levels simultaneously. No pointwise
metric domination via arbitrary choices of lifts is assumed.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet
open Threshold Bump Bump.Parameters

variable {X I E : Type*} {B L : Type} [Fintype L] [DecidableEq L] [Fintype X]
  {N M m : ℕ} {aux : X → Prop} {b : ℝ} (S : Sheet X I B L E N)

def Span (Δ : ℝ) :=
  ∀ e, ∀ i ∈ S.labels.labels, ∀ x ∈ S.labels.points i ∩ S.support e,
    ∀ z ∈ S.labels.points i ∩ S.support e, (S.ruler e).ρ z-(S.ruler e).ρ x ≤ 200*Δ*S.D

variable {S} {J : S.Columns ↪ Fin m} {y : Point m} {C : Clock X I M N m}
  {V : StarPlan S.atlas E} {Δ : ℝ}

omit [Fintype L] [DecidableEq L] [Fintype X] in
theorem Span.radial (H : S.Span Δ) (e : E) {i : I} (hi : i ∈ S.labels.labels)
    {x z : X} (hx : x ∈ S.labels.points i) (hz : z ∈ S.labels.points i)
    (hu : x ∈ S.support e ∧ z ∈ S.support e) : |S.radial e x-S.radial e z| ≤ 200*Δ := by
  apply S.radial_bound
  have ha := mem_inter.mpr ⟨hx,hu.1⟩
  have hb := mem_inter.mpr ⟨hz,hu.2⟩
  exact abs_sub_le_iff.mpr ⟨H e i hi z hb x ha,H e i hi x ha z hb⟩

namespace Aligned

variable (O : S.Aligned J aux b y C) [Fintype E] [DecidableEq X] {W : History X M}
  {D : PseudoMetricSpace X}

theorem coherent (h : S.parts = V.parts) (H : V.Incidence) (F : S.Flats)
    (hb : (Fintype.card E:ℝ) ≤ b) (hΔ : 1 ≤ Δ) (ht : S.Span Δ)
    (hp : ∀ i ∈ S.labels.labels, ∀ x ∈ S.labels.points i, ∀ z ∈ S.labels.points i,
      V.together x z) (hj : V.Joint O.vector b (C.delta W N) D) :
    (O.bundle hΔ S.radial).Coherent C W D := by
  refine ⟨hj.dominates,?_⟩
  rw [O.labels]
  intro i hi x hx z hz
  obtain ⟨p,hp',U,hu,hc⟩ := H.common (hp i hi x hx z hz)
  let Q := O.bundle hΔ S.radial
  have he (j : Fin (N+1)) :
      (V.parts x z p).cost (O.metric j)/b = Q.cost C U x z j := by
    rw [hc _ (O.tied j),Charts.cost,O.b_eq]
    exact congrArg (· /b) (sum_congr rfl fun e _ => by rw [O.bundle_metric hΔ S.radial j e])
  refine ⟨U,⟨?_,fun _ _ _ he' _ => hu _ he',fun e hmem => ht.radial e hi hx hz (hu _ hmem),
    ?_⟩,?_⟩
  · rw [O.b_eq]
    exact (show (U.card:ℝ) ≤ Fintype.card E by exact_mod_cast card_le_univ U).trans hb
  · intro j hle
    let a : Fin (N+1) := ⟨j,Nat.lt_succ_of_le hle⟩
    exact ((O.pricing a).2 x z p hp').trans_eq (by rw [h]; exact he a)
  · apply hj.upper x z p (mem_filter.mp hp').2 _ (le_max_left ..)
    intro a
    refine le_trans ?_ (le_max_right ..)
    cases a with
    | none =>
      refine le_trans ?_ (le_max_right ..)
      rw [vector,hc _ F.tied,Charts.radial_cost,O.b_eq]
      exact le_rfl
    | some j =>
      refine le_trans ?_ (le_max_left ..)
      rw [vector,he]
      exact le_peak _ (mem_range.mpr j.isLt)

end Aligned
end KiwiLean.R412.Adaptive.Sheet
