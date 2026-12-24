import DiskDivisorEval
import DivisorEvalTransport
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots

namespace KiwiLean.P3a
open KiwiP3a
open scoped BigOperators

/-- Extend a chosen radical section across an embedding into an
algebraically closed field, preserving each already chosen radical. -/
theorem extend_radical_section {K L : Type*} [Field K] [Field L] [IsAlgClosed L]
    (e : K →+* L) {k : ℕ} (hk : 0 < k)
    (r : K → K) (hr : ∀ x, (r x)^k = x) :
    ∃ s : L → L, (∀ y, (s y)^k = y) ∧ ∀ x, s (e x) = e (r x) := by
  classical
  let s : L → L := fun y => if h : ∃ x, e x = y then
    e (r (Classical.choose h)) else
      Classical.choose (IsAlgClosed.exists_pow_nat_eq y hk)
  refine ⟨s, ?_, ?_⟩
  · intro y
    by_cases h : ∃ x, e x = y
    · simp only [s, dite_eq_left h, ← map_pow, hr]
      exact Classical.choose_spec h
    · simp only [s, dite_eq_right h]
      exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq y hk)
  · intro x
    have h : ∃ z, e z = e x := ⟨x, rfl⟩
    simp only [s, dite_eq_left h]
    rw [e.injective (Classical.choose_spec h)]

/-- A disk embedding computes the same root order from any chosen radicals
in its source field. Visible root orders are therefore independent of
which embedding into the disk was used. -/
theorem embedded_disk_order_eq_divisorEval {K J : Type*} [Field K] [Fintype J]
    {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (w : J → ℕ) (hw : ∀ i, k < w i)
    (F : ℂ → ℂ) (Q : Polynomial K) (hQ : Q ≠ 0)
    (e : K →+* ℂ) {a : K} (ha : ‖e a‖ < 1) (ha0 : a ≠ 0)
    (hfinite : ∀ z, ‖z‖ < 1 → analyticOrderAt F z ≠ ⊤)
    (hrec : ∀ y, ‖y‖ < 1 → y ≠ 0 →
      ((Q.map e).rootMultiplicity y : ℕ∞) = (∑ _ : Fin m, analyticOrderAt F (y ^ k)) +
        ∑ i, analyticOrderAt F (y ^ w i)) :
    ∃ B : ℕ, ∀ (r : K → K), (∀ x, (r x)^k = x) → ∀ j ≥ B,
      divisorEval r w (fun z => Q.rootMultiplicity z) m j a =
        (analyticOrderAt F (e a)).toNat := by
  have hn : Q.map e ≠ 0 := (Polynomial.map_ne_zero_iff e.injective).mpr hQ
  have hea : e a ≠ 0 := fun h => ha0 (e.injective (by simpa using h))
  obtain ⟨B,hB⟩ := disk_order_eq_divisorEval hk hm w hw F (Q.map e) hn hfinite hrec (a:=e a) ha hea
  refine ⟨B, ?_⟩
  intro r hr j hj
  obtain ⟨s,hs,hmaps⟩ := extend_radical_section e hk r hr
  rw [← divisorEval_map e.toMonoidHom r s w _ (fun z => (Q.map e).rootMultiplicity z) m
    hmaps (by intro x; simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      ← Polynomial.eq_rootMultiplicity_map e.injective]) j a]
  exact hB s hs j hj

#print axioms embedded_disk_order_eq_divisorEval
end KiwiLean.P3a
