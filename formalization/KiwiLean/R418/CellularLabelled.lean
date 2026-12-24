import KiwiLean.R418.ColourAmplification

/-! Labelled analytic conclusion of BBH on the concrete cellular hierarchy. It follows
from genuine finite-colour amplification, not an assumed enumeration or classification. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal Topology
variable {α : Type*}

def EntireTupleAction (G : Subgroup (Equiv.Perm α)) : Prop :=
  (∀n,Finite (TupleOrbits G α n)) ∧ ∀ z : ℝ≥0, Summable (fun n : ℕ=>tupleOrbitSeq G α n*z^n)

theorem cellular_labelled_entire {G : Subgroup (Equiv.Perm α)} (C : CellularGenerated G) : EntireTupleAction G :=
  ColourAmplification.cellular_entire_by_colours C

/-- The factorial-normalized tuple limit is zero on every actual cellular group. -/
theorem cellular_tuple_root_limit {G : Subgroup (Equiv.Perm α)} (C : CellularGenerated G) :
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) := by
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  apply (limsup_le_iff).mpr
  intro b hb
  obtain ⟨r,hr,hb'⟩ := exists_between hb
  have rt : r≠⊤ := (hb'.trans_le le_top).ne
  have pos : 0<r.toNNReal := by rw [←ENNReal.coe_pos,ENNReal.coe_toNNReal rt]; exact hr
  have sum := (cellular_labelled_entire C).2 r.toNNReal⁻¹
  have s : Summable (fun n : ℕ=>tupleOrbitSeq G α n/r.toNNReal^n) := by simpa only [div_eq_mul_inv,inv_pow] using sum
  filter_upwards [eventually_root_le_of_summable pos s] with n hn
  exact hn.trans_lt (by rwa [ENNReal.coe_toNNReal rt])

#print axioms cellular_labelled_entire
#print axioms cellular_tuple_root_limit
end KiwiLean.R418
