import KiwiLean.R404.RingRoughGateClear

/-! The ordinary single-colour observations use exactly the same bank
labels for every choice of deterministic colours. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set RimRead GPSLocal
open scoped Classical

def bareGate {k l : ℕ} (f : Fin k → Site) (r s t : ℕ) (j : Fin k) (idx : GateIndex l)
    (pair : Bank k × Bank k) : Set Config :=
  let D := window s t (f j)
  let C := patch f s D
  let B := bank C (translated (f j) (firstBank r idx)) (translated (f j) (nextBank r s t idx))
  {ω | pair.1 ≠ pair.2 ∧ across (exterior f s D idx.1 ω) (B pair.1) (B pair.2)}

def bareAnswer {k : ℕ} (σ : Fin k → Bool) (b : Bool) (bits : Bank k × Bank k → Bool) : Prop :=
  bareFormula Sum.inr (fun a c => bits (a,c)) (chosenIndices σ b) (.inl false) (.inl true)

theorem read_bare {k l r h s t L : ℕ} {f : Fin k → Site} (clear : Clear f l r h s t L)
    (j : Fin k) (idx : GateIndex l) (σ : Fin k → Bool) (ω : Config) :
    gateQuery l r s t (shiftConfig (f j) (taggedPaint f s σ ω)) idx ↔
      bareAnswer σ idx.1 (fun pair => decide (ω ∈ bareGate f r s t j idx pair)) := by
  let D := window s t (f j)
  let C := patch f s D
  let B := bank C (translated (f j) (firstBank r idx)) (translated (f j) (nextBank r s t idx))
  have nodup : (chosenIndices σ idx.1).Nodup := (Finset.nodup_toList _).filter _
  rw [gate_query_link,lifted_link,tagged_filled clear.apart]
  simp only [bareAnswer,decide_eq_true_eq]
  exact bare_exact C B Sum.inr Sum.inr_injective _ (clear.connected j) (fun _ => rfl)
    (patch_apart clear.apart D) _ nodup (j:=.inl false) (k:=.inl true) (by simp)
    (fun i _ => clear.off idx j i) (fun _ _ => by simp)

#print axioms read_bare
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
