import KiwiLean.R412.SearchInputPivots

/-! Ruler, clock and forest coordinate changes for a pair of arbitrary
schemes, with possibly different *types* of printed columns. Scheme
parameters are not reduced to expanded geometry in the actual caller. -/
set_option autoImplicit false
set_option maxHeartbeats 55000
noncomputable section
namespace KiwiLean.R412.Routing
open Adaptive
namespace Scheme
variable {X J K I E B C L M Y : Type} [MetricSpace Y]
    [Fintype X] [Fintype E] [Fintype I] [Nonempty I]
    [Fintype J] [Fintype K] [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    (R : Scheme X J I B L E) (A : Scheme X K I C M E)

def HasInputs (Y : Type) [MetricSpace Y] :=
  ∃ (F : Interpolation R.graph Y) (T : Host Y E),R.sheet.Data F R.b ∧ Nonempty (R.sheet.Transport F T)

private theorem match_depth {Z E I J B C L M Y : Type} [MetricSpace Y]
    [Fintype E] [Fintype Z] {n m : ℕ} (h : n=m)
    (S : Sheet Z I B L E n) (A : Sheet Z J C M E m) (i : I ≃ J) (j : L ≃ M)
    (labels : Interpolation.LabelMatch S.labels A.labels i) (z : ∀ a,S.z a=A.z (i a))
    (hg : S.graph=A.graph) (sc : S.scale=A.scale) (K : S.K=A.K)
    (hd : S.D=A.D) (hs : ∀ e,S.steps e=A.steps e)
    (hr : ∀ e,S.ruler e=ProjectionAxis.readRuler hd (hs e) (A.ruler e))
    (support : ∀ e,S.support e=A.support e)
    (route : ∀ x y o,S.atlas.path x y (localRoute o) → A.atlas.path x y (localRoute (o.map j)))
    (legs : ∀ (T : Host Y E) (Q : E → ProjectionAxis Z A.D) x y v w o,
      (A.parts x y (localRoute (o.map j))).Carries T Q v w → (S.parts x y (localRoute o)).Carries T Q v w)
    (b : ℝ) (data : ∃ (F : Interpolation A.graph Y) (T : Host Y E),A.Data F b ∧ Nonempty (A.Transport F T)) :
    ∃ (F : Interpolation S.graph Y) (T : Host Y E),S.Data F b ∧ Nonempty (S.Transport F T) := by
  cases h
  exact match_inputs S A i j labels z hg sc K hd hs hr support route legs b data

variable {R A} {i : C ≃ B} {j : L ≃ M} (G : LocalComparison R A i j)
include G
theorem LocalComparison.read_inputs (p : J ≃ K) (anchors : ∀ z,R.anchor z=A.anchor (p z))
    (trees : R.trees=A.trees) (W : R.W=A.W) (steps : ∀e,R.steps e=A.steps e)
    (read : ∀e,R.ruler e=ProjectionAxis.readRuler (congrArg (fun t : ℕ => (t:ℝ)) G.unit)
      (steps e) (A.ruler e)) (data : A.HasInputs Y) : R.HasInputs Y := by
  let k := p.prodCongr (Equiv.refl (I×X))
  have radius : R.radius=A.radius := by simp only [radius,G.depth,G.unit]
  have budget' : R.budget=A.budget := by simp only [budget,G.depth,G.dirs,G.unit,W]
  have depth : R.N=A.N := congrArg (ScaleTable.last (Fintype.card X)) G.dirs
  have K : R.sheet.K=A.sheet.K := congrArg (fun t : ℕ => (t:ℚ)) budget'
  have scale : R.sheet.scale=A.sheet.scale := congrArg (ScaleTable.entry (Fintype.card X)) G.dirs
  have H : ∃ (F : Interpolation A.graph Y) (T : Host Y E),A.sheet.Data F R.b ∧ Nonempty (A.sheet.Transport F T) := by
    rw [G.dirs]
    exact data
  exact match_depth depth R.sheet A.sheet k j (G.sheet_labels p anchors trees radius) (fun _ => rfl)
    G.graph scale K (congrArg (fun t : ℕ => (t:ℝ)) G.unit) steps read G.support G.path_local
    (fun T Q x y v w o => G.parts_local T Q x y v w o) R.b H

#print axioms LocalComparison.read_inputs
end Scheme
end KiwiLean.R412.Routing
