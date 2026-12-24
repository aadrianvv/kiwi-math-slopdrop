import KiwiLean.R398.PeelStages

/-!
# Encoding all reachable physical positions

A finite set of labels is produced from the local binary trees,
not postulated. The same label can be used at different times,
without a Markov assumption or conditional disintegration.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

theorem Decision.finite {ι : Type} {U : Set Site} {X : ι → Frame} {i : ι} {ε K A M b : ℝ}
    (d : Decision U X i ε K A M b) : (range d.dest).Finite := by
  cases d with
  | halt => exact (finite_singleton i).subset (by rintro _ ⟨ω,rfl⟩;rfl)
  | go _ r =>
    apply (r.tree.finite.image Prod.fst).subset
    rintro _ ⟨ω,rfl⟩
    exact ⟨r.tree.result ω,⟨ω,rfl⟩,rfl⟩

namespace Plan

variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b)

theorem finite_stage (j : ℕ) : (range (P.stage j)).Finite := by
  induction j with
  | zero => exact (finite_singleton P.first).subset (by rintro _ ⟨ω,rfl⟩;rfl)
  | succ j ih =>
    apply (ih.biUnion (t := fun i => range (P.rule i).dest) (fun i _ => (P.rule i).finite)).subset
    rintro _ ⟨ω,rfl⟩
    exact mem_biUnion ⟨ω,rfl⟩ ⟨ω,rfl⟩

def pool := ⋃ j : Fin (U.ncard+1), range (P.stage j)

theorem finite_pool : P.pool.Finite := finite_iUnion fun j => P.finite_stage j

def width := P.finite_pool.toFinset.card

def encode : P.pool ≃ Fin P.width :=
  let _ := P.finite_pool.fintype
  Fintype.equivFinOfCardEq (α := P.pool) (by classical simp [width])

def decode (i : Fin P.width) := (P.encode.symm i).val

def label (j : ℕ) (ω : Config) : Fin P.width :=
  P.encode ⟨P.stage (min j U.ncard) ω,mem_iUnion.mpr
    ⟨⟨min j U.ncard,Nat.lt_succ_of_le (min_le_right _ _)⟩,ω,rfl⟩⟩

theorem decode_label {j : ℕ} (hj : j ≤ U.ncard) (ω : Config) :
    P.decode (P.label j ω) = P.stage j ω := by
  simp [decode,label,min_eq_left hj]

theorem label_iff {j : ℕ} (hj : j ≤ U.ncard) (ω : Config) (i : Fin P.width) :
    P.label j ω = i ↔ P.stage j ω = P.decode i := by
  rw [← P.decode_label hj ω]
  exact ⟨fun h => congrArg P.decode h,fun h => P.encode.symm.injective (Subtype.ext h)⟩

def trace : Trace U where
  height := U.ncard
  width := P.width
  label := P.label
  state _ i := (P.view (P.decode i)).state
  locality _ ω ν he := congrArg P.encode (Subtype.ext (P.locality _ ω ν he))
  starts ω := by rw [P.decode_label (Nat.zero_le _),stage,P.starts]

theorem time {j : ℕ} (hj : j ≤ U.ncard) (ω : Config) :
    P.trace.atTime j ω = (P.view (P.stage j ω)).state := by
  change (P.view (P.decode (P.label j ω))).state = _
  rw [P.decode_label hj]

theorem fresh_label {j : ℕ} (hj : j ≤ U.ncard) (i : Fin P.width) :
    Fresh {ω | P.label j ω = i} (P.view (P.decode i)).sites := by
  simp_rw [P.label_iff hj]
  exact P.fresh _ _

end Plan
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
