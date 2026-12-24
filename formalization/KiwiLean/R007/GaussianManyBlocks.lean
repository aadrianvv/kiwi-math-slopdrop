import KiwiLean.R007.GaussianBlockPrice
/-! Global comparison for grouped tests. Tests in different groups need not be
independent or separated. The charge is the sum of *capped* local displacements
so removing an entire block has constant price even for unbounded wall height. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal

theorem finite_block_comparison {Ω ι T : Type} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → ℝ} (H : IsGaussianProcess X P)
    (hm : ∀ t, Measurable (X t)) (cen : ∀ t, ∫ w,X t w ∂P=0) (pos : ∀ t u, 0 ≤ cov[X t,X u;P])
    (t : ι → T) (k : ι → ℝ) (zone : ι → ℕ) (e : ℕ → ℝ) (n : ℕ)
    (hk : ∀ i, zone i<n → 0≤k i) (he : ∀ j<n, 0≤e j)
    {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1)
    (mass : ∀ j<n, p ≤ P.real {w | ∀ i : {i // zone i=j}, X (t i) w ≤ -1}) :
    P.real {w | ∀ i, X (t i) w ≤ k i + if zone i < n then e (zone i) else 0} ≤
      exp ((-log p)*∑ j ∈ Finset.range n, min (e j) 1) * P.real {w | ∀ i, X (t i) w ≤ k i} := by
  classical
  let d (m : ℕ) (i : ι) : ℝ := if zone i < m then e (zone i) else 0
  let E (m : ℕ) := {w | ∀ i, X (t i) w ≤ k i+d m i}
  have step (m : ℕ) (h : m<n) : P.real (E (m+1)) ≤ exp (-log p*min (e m) 1)*P.real (E m) := by
    let A := {w | ∀ i : {i // zone i≠m}, X (t i) w ≤ k i+d m i}
    let B (z : ℝ) := {w | ∀ i : {i // zone i=m}, X (t i) w ≤ k i+z}
    have split (r : ℕ) (z : ℝ) (out : ∀ i, zone i≠m → d r i=d m i)
        (inn : ∀ i, zone i=m → d r i=z) : E r=A∩ B z := by
      ext w
      constructor
      · intro wE
        exact ⟨fun i => (out i i.property) ▸ wE i,fun i => (inn i i.property) ▸ wE i⟩
      · rintro ⟨wa,wb⟩ i
        by_cases hi : zone i=m
        · rw [inn i hi];exact wb ⟨i,hi⟩
        · rw [out i hi];exact wa ⟨i,hi⟩
    have old := split m 0 (fun _ _ => rfl) (fun i hi => by simp [d,hi])
    have new := split (m+1) (e m) (fun i hi => by
      simp only [d,show zone i<m+1 ↔ zone i<m by omega]) (fun i hi => by simp [d,hi])
    rw [new,old]
    exact gaussian_block_price H hm cen pos
      (fun i : {i // zone i≠m} => t i) (fun i : {i // zone i=m} => t i)
      (fun i => k i+d m i) (fun i => k i) (fun i => hk i (by simpa only [i.property] using h)) hp h1 (he m h) (mass m h)
  have S (m : ℕ) (h : m≤n) : P.real (E m) ≤ exp ((-log p)*∑ j ∈ Finset.range m, min (e j) 1)*P.real (E 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m<n := by omega
      refine (step m hm').trans ((mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos _).le).trans_eq ?_)
      rw [← mul_assoc,←exp_add,Finset.sum_range_succ,mul_add,add_comm]
  simpa only [E,d,Nat.not_lt_zero,ite_false,add_zero] using S n le_rfl

#print axioms finite_block_comparison
end KiwiLean.R007.Gaussian
