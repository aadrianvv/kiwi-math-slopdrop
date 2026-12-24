import KiwiLean.R418.FiniteCoverRate
/-! The exact ordinary rate for a structurally cellular action is the degree-one
case of the more general finite-cover theorem. Neither conclusion assumes oligomorphy. -/
namespace KiwiLean.R418.DecorationGraph
open Filter OccupiedSetPattern
open scoped NNReal ENNReal Topology
variable {α : Type*}

private def single (c : α) : cells id c ↪ Fin 1 :=
  ⟨fun _=>0,fun x y _=>Subtype.ext (x.property.trans y.property.symm)⟩

private theorem close {G : Subgroup (Equiv.Perm α)} (C : CellularGenerated G) :
    CellularGenerated (finiteAgreementClosure G.subtype.range) :=
  .supergroup (fun g hg=>le_finiteAgreementClosure _ ⟨(⟨g,hg⟩ : G),rfl⟩) C

theorem cellular_finite_set_orbits [DecidableEq α] {G : Subgroup (Equiv.Perm α)} (C : CellularGenerated G) (n : ℕ) :
    Finite (SetOrbits G α n) := finite_cover_finite_sets G id G.subtype (fun _ _=>rfl) 1 single (close C) n

theorem cellular_set_series [DecidableEq α] {G : Subgroup (Equiv.Perm α)} (C : CellularGenerated G)
    (z : ℝ≥0) (hz : z<1) : Summable (fun n : ℕ=>setOrbitSeq G α n*z^n) :=
  finite_cover_set_series G id G.subtype (fun _ _=>rfl) 1 single (close C) z hz

theorem cellular_set_root_limit [Infinite α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (C : CellularGenerated G) : Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) :=
  finite_cover_exact_set_rate G id G.subtype (fun _ _=>rfl) 1 single (close C)

#print axioms cellular_finite_set_orbits
#print axioms cellular_set_series
#print axioms cellular_set_root_limit
end KiwiLean.R418.DecorationGraph
