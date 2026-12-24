import KiwiLean.S0012.SpineCharge
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Count large backwards-spine states by the total logarithmic charges of
independent inputs. -/
namespace KiwiLean.S0012
open scoped Classical BigOperators
noncomputable section

/-- A deterministic covering by charge intervals. -/
theorem charged_count (W : ℕ→ℝ) (J : ℕ→ℕ) (R : ℝ) (n : ℕ)
    (h : ∀ i<n, R<W i → ∃ j≤i, i-j<J j) :
    ((Finset.range n).filter fun i => R<W i).card ≤ ∑ j∈Finset.range n, J j := by
  let C (j : ℕ) := (Finset.range n).filter fun i => j≤i ∧ i-j<J j
  have sub : (Finset.range n).filter (fun i => R<W i) ⊆ (Finset.range n).biUnion C := by
    intro i hi
    obtain ⟨hn,hW⟩:=Finset.mem_filter.mp hi
    have hin := Finset.mem_range.mp hn
    obtain ⟨j,hji,hJ⟩ := h i hin hW
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (hji.trans_lt hin),Finset.mem_filter.mpr ⟨hn,hji,hJ⟩⟩
  have cardC (j : ℕ) : (C j).card≤J j := by
    rw [← Finset.card_range (J j)]
    apply Finset.card_le_card_of_injOn (fun i : ℕ => i-j)
    · intro i hi
      have H := (Finset.mem_filter.mp hi).2.2
      exact Finset.mem_range.mpr H
    · intro a ha b hb he
      have ha' := (Finset.mem_filter.mp ha).2.1
      have hb' := (Finset.mem_filter.mp hb).2.1
      omega
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => cardC j))

/-- Explicit count bound for the actual autoregressive expansion. -/
theorem spine_charge_total (x W : ℕ→ℝ) (m b R : ℝ) (hm : 1<m) (hb : 1<b)
    (hbm : b<m) (hR : 0<R) (hx : ∀ j,0≤x j)
    (hW : ∀ i, W i=∑ j∈Finset.range (i+1), x j/m^(i-j)) (n : ℕ) :
    ((Finset.range n).filter fun i => R<W i).card ≤ ∑ j∈Finset.range n, charge b ((1-b/m)*R) (x j) := by
  apply charged_count
  intro i _ hi
  exact spine_large_charge x W m b R hm hb hbm hR hx hW i hi

#print axioms charged_count
#print axioms spine_charge_total
end
end KiwiLean.S0012
