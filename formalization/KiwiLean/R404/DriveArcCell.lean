import KiwiLean.R404.DriveArcHit

/-! Finite partition into cells of the auxiliary stopping stage.
The unseen interior of the chart still has the fresh law. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

namespace TrackArc
open ChartPlan
variable {U : Set Site} {ε K A M b p : ℝ} {P : ChartPlan U ε K A M b}
    (T : TrackArc P p) (d : ℝ)


local notation "crit" => siteLaw critical
local notation "Idx" => Fin (U.ncard+1) × Fin P.width

def cell (i : Idx) := {ω : Config | T.hit ω d = i.1.val ∧ P.stage i.1 ω = P.decode i.2}

theorem cell_of_history (i : Idx) {ω ν : Config}
    (mem : ω ∈ T.cell d i) (eq : ∀ k ≤ i.1.val, P.stage k ω = P.stage k ν) :
    ν ∈ T.cell d i :=
  ⟨T.same_hit ω d eq mem.1,(eq _ le_rfl).symm.trans mem.2⟩

theorem cell_measurable (fin : U.Finite) (i : Idx) : MeasurableSet (T.cell d i) :=
  past_measurable P.toPlan fin (j:=i.1.val) fun _ _ he =>
    ⟨fun mem => T.cell_of_history d i mem he,
      fun mem => T.cell_of_history d i mem fun _ hk => (he _ hk).symm⟩

theorem disjoint_cells : Pairwise (Function.onFun Disjoint (T.cell d)) := by
  rintro ⟨j,i⟩ ⟨k,l⟩ ne
  apply Set.disjoint_left.mpr
  intro ω h g
  have eq : j = k := Fin.ext (h.1.symm.trans g.1)
  subst k
  have lab := P.toPlan.label_iff (Nat.le_of_lt_succ j.isLt) ω
  exact ne (Prod.ext rfl (((lab i).mpr h.2).symm.trans ((lab l).mpr g.2)))

theorem cell_union : (⋃ i, T.cell d i) = univ := by
  apply eq_univ_of_forall
  intro ω
  have le := T.hit_bound ω d
  exact mem_iUnion.mpr ⟨(⟨_,Nat.lt_succ_of_le le⟩,P.toPlan.label (T.hit ω d) ω),
    rfl,(P.toPlan.decode_label le ω).symm⟩

theorem cell_fresh (i : Idx) : Fresh (T.cell d i) (P.view (P.decode i.2)).sites := by
  have transfer {ω ν : Config} (mem : ω ∈ T.cell d i)
      (he : ∀ x ∉ (P.view (P.decode i.2)).sites, ω x = ν x) : ν ∈ T.cell d i := by
    apply T.cell_of_history d i mem
    intro k hk
    apply P.toPlan.untouched
    intro x _ out
    apply he
    rw [← mem.2]
    exact fun hx => out (nested P ω hk hx)
  intro ω ν he
  exact ⟨fun mem => transfer mem he,fun mem => transfer mem fun x hx => (he x hx).symm⟩

#print axioms cell_fresh

end TrackArc

end Shadow

end
end KiwiLean.R404.Triangular.Drive
