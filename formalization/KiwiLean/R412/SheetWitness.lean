import KiwiLean.R412.SheetLift

/-!
# R412: the complete geometric witness for the sparse matrix

Extend the ruler values first, then complete the disjoint base
coordinates and auxiliary gauges. All scalar, metric, payment,
volume and coupling constraints are satisfied at once. The result
uses exactly the columns of the adaptive path witness.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet

variable {X I B L E Y : Type*} {N m : ℕ} {S : Sheet X I B L E N} [MetricSpace Y]
  {F : Interpolation S.graph Y} {T : Host Y E} {b : ℝ} (U : S.Lift F T)

namespace Lift

def array (p : S.Columns) : ℝ := match p with
  | .inl _ => 0
  | .inr (j,⟨e,i⟩) => U.values j e i

variable [Fintype X] [Fintype E] (H : S.Data F b) (J : S.Columns ↪ Fin m)

include U H

theorem bounded (p : S.Columns) : |U.array p| ≤ 2 := by
  rcases p with _|⟨j,e,i⟩
  · simp [array]
  · exact (U.legal H j e).bounded i

theorem extension :
    ∃ v : Fin m → ℝ, (∀ i, |v i| ≤ 2) ∧ ∀ j e i, v (S.axes J j e i) = U.values j e i := by
  let v := Function.extend J U.array (fun _ => 0)
  have he : ∀ i, v (J i) = U.array i := J.injective.extend_apply _ _
  refine ⟨v,fun i => ?_,fun j e i => he (.inr (j,⟨e,i⟩))⟩
  by_cases hi : i ∈ Set.range J
  · obtain ⟨p,rfl⟩ := hi
    rw [he]
    exact U.bounded H p
  · have hh : v i = 0 := Function.extend_apply' _ _ _ hi
    simp [hh]

theorem witness [MeasurableSpace Y] [BorelSpace Y] :
    ∃ w : Fin m → ℝ, (S.coor J).Witness w (fun j => (S.scale j:ℝ)) F.send N ∧
      (∀ i, evaluate ((S.matrix J).row i) w ≤ (S.matrix J).rhs i) ∧
      ∀ x, (∑ i ∈ S.labels.labels with S.z i = x, S.labels.mass i) ≤ (S.K:ℝ) := by
  obtain ⟨v,hv,he⟩ := U.extension H J
  obtain ⟨w,hw,hc,hm,ht⟩ := F.host_pack T H.count H.hb H.hk S.uniform H.window H.scales
    H.decreasing H.anchor H.connected H.large (S.base J) v hv
  have hh (j : Fin (N+1)) (e : E) (i : RulerIndex X I (S.steps e)) :
      w (S.axes J j e i) = U.values j e i := by
    refine (hw _ ?_).trans (he j e i)
    rintro ⟨p,hp⟩
    have ha : (Sum.inl p : S.Columns) = .inr (j,⟨e,i⟩) := J.injective hp
    contradiction
  refine ⟨w,hc,((S.tests J).real_matrix _).mp ?_,ht⟩
  rw [tests,Tests.holds_merge,Tests.holds_each]
  refine ⟨hm,fun j => ?_⟩
  rw [Tests.holds_merge]
  constructor
  · rintro ⟨e,i⟩
    exact (U.legal H j e).fill (S.support_uniform e) (hw := hh j e) i
  · rw [linkTests,Tests.holds_links]
    have hσ : (fun x y => w ((S.coor J).base j x y)) = F.sigma (S.scale j) :=
      funext fun _ => funext fun _ => hc.base_eq j (Nat.le_of_lt_succ j.isLt) _ _
    have hd : (fun e x y => w (Ruler.dis (S.axes J j e) x y)) = U.directional j :=
      funext fun _ => funext fun _ => funext fun _ => hh j _ (.inl (_,_))
    rw [hσ,hd]
    exact U.links H j

end Lift
end KiwiLean.R412.Adaptive.Sheet
