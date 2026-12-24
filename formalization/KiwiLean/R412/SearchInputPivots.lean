import KiwiLean.R412.SearchPhysicalComparison
import KiwiLean.R412.SearchSheetTransport
import KiwiLean.R412.SearchSheetData

/-! Transfer real chart routes and all occurrence-wise subarc constraints
before specializing them to a dependent raw graph row. -/
set_option autoImplicit false
set_option maxHeartbeats 55000
noncomputable section
namespace KiwiLean.R412.Routing
open Adaptive
namespace Scheme.LocalComparison
variable {X J K I E B C L M : Type} {R : Scheme X J I B L E} {A : Scheme X K I C M E}
  {i : C ≃ B} {j : L ≃ M} (G : LocalComparison R A i j)

theorem local_rename (u : Option L) : Route.rename j (localRoute u)=localRoute (u.map j) := by cases u <;> rfl

include G in
theorem path_local (x y : X) (u : Option L) : R.atlas.path x y (localRoute u) →
    A.atlas.path x y (localRoute (u.map j)) := by
  rw [←local_rename u]
  exact (G.chart.path x y _).mp

variable [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]
include G in
theorem parts_local {Y : Type} [MetricSpace Y] {D : ℝ} (T : Host Y E)
    (Q : E → ProjectionAxis X D) (x y : X) (v w : Y) (u : Option L) :
    (A.plan.parts x y (localRoute (u.map j))).Carries T Q v w →
    (R.plan.parts x y (localRoute u)).Carries T Q v w := by
  rw [←local_rename u]
  exact (ChartWord.potential_of_perm (G.chart.words x y (localRoute u)) T Q v w).mpr

variable [Fintype J] [Fintype K] [Fintype I] [Nonempty I] [Fintype X]

include G in
theorem sheet_labels (p : J ≃ K) (anchors : ∀ z,R.anchor z=A.anchor (p z))
    (trees : R.trees=A.trees) (radius : R.radius=A.radius) :
    Interpolation.LabelMatch R.sheet.labels A.sheet.labels (p.prodCongr (Equiv.refl (I×X))) :=
  forest_label_reindex (G := R.graph) (H := A.graph) (o := R.anchor) (p := A.anchor)
    (u := R.trees) (v := A.trees) (r := R.radius) (q := A.radius) p G.graph anchors trees radius

end Scheme.LocalComparison

theorem ruler_from_index {X : Type} {d : ℝ} {a b : ℕ} (q : Ruler X a d) (r : Ruler X b d)
    (u : a=b) (hr : q=Ruler.fromIndex u r) : q=ProjectionAxis.readRuler rfl u r := by
  cases u; exact hr

/-- Actual feasible points and their transport witnesses move together. All
arguments except the final data and point are read from the two fixed arrays. -/
theorem match_inputs {X B C L M E I J Y : Type} [MetricSpace Y] [Fintype E] [Fintype X] {n : ℕ}
    (S : Sheet X I B L E n) (U : Sheet X J C M E n) (i : I ≃ J) (j : L ≃ M)
    (labels : Interpolation.LabelMatch S.labels U.labels i) (z : ∀ a,S.z a=U.z (i a))
    (hg : S.graph=U.graph) (sc : S.scale=U.scale) (K : S.K=U.K)
    (hd : S.D=U.D) (hs : ∀ e,S.steps e=U.steps e)
    (hr : ∀ e,S.ruler e=ProjectionAxis.readRuler hd (hs e) (U.ruler e))
    (support : ∀ e,S.support e=U.support e)
    (route : ∀ x y o,S.atlas.path x y (localRoute o) → U.atlas.path x y (localRoute (o.map j)))
    (legs : ∀ (T : Host Y E) (Q : E → ProjectionAxis X U.D) x y v w o,
      (U.parts x y (localRoute (o.map j))).Carries T Q v w → (S.parts x y (localRoute o)).Carries T Q v w)
    (b : ℝ) (data : ∃ (F : Interpolation U.graph Y) (T : Host Y E),U.Data F b ∧ Nonempty (U.Transport F T)) :
    ∃ (F : Interpolation S.graph Y) (T : Host Y E),S.Data F b ∧ Nonempty (S.Transport F T) := by
  obtain ⟨F,T,d,⟨t⟩⟩ := data
  exact ⟨F.readOn hg,T,Sheet.data_on_input (S := S) (U := U) labels z hg sc K d,
    ⟨Sheet.transport_on_input (S := S) (U := U) labels hg hd hs hr support t route
      (fun x y o => legs T t.axis x y (F.send x) (F.send y) o)⟩⟩

#print axioms match_inputs
#print axioms Scheme.LocalComparison.sheet_labels
#print axioms Scheme.LocalComparison.parts_local
end KiwiLean.R412.Routing
