import KiwiLean.S0007.NearOptimalPath
import KiwiLean.S0007.StabilitySufficiency

/-! Full arbitrary-sequence asymptotic stability, with the original
distance condition, not merely edit closeness or a maximizer-only result. -/
namespace KiwiLean.S0007
noncomputable section
open Filter Electrical
open scoped Topology
universe u

theorem kemeny_barbell_stability_iff {V : ℕ → Type u}
    [∀ i,Fintype (V i)] [∀ i,DecidableEq (V i)] [∀ i,Nontrivial (V i)]
    (G : (i : ℕ) → SimpleGraph (V i)) [∀ i,DecidableRel (G i).Adj]
    (hc : ∀ i,(G i).Connected) (start : ∀ i,V i)
    (orderInf : Tendsto (fun i => Fintype.card (V i)) atTop atTop) :
    (Tendsto (fun i => randomTarget (ofGraph (G i) (hc i)) (start i) /
      (Fintype.card (V i):ℝ)^3) atTop (𝓝 (1/54:ℝ))) ↔
      Nonempty (NearCliquePair G) := by
  constructor
  · intro h
    exact stability_necessity G hc start orderInf h
  · rintro ⟨shape⟩
    exact stability_sufficiency G hc start orderInf shape

#print axioms kemeny_barbell_stability_iff
end
end KiwiLean.S0007
