import KiwiLean.R007.GaussianBlockPrice
/-! Simultaneous downward price for any finite partition of countably many
Gaussian tests. Already tightened blocks may have negative thresholds:
the one-block inequality allows arbitrary outside events. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal

theorem finite_block_lower_band {Ω ι T : Type} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → ℝ} (H : IsGaussianProcess X P)
    (hm : ∀ t, Measurable (X t)) (cen : ∀ t, ∫ w,X t w ∂P=0) (pos : ∀ t u, 0 ≤ cov[X t,X u;P])
    (t : ι → T) (k : ι → ℝ) (zone : ι → ℕ) (e : ℕ → ℝ) (n : ℕ)
    (hk : ∀ i, zone i<n → 0≤k i) (he : ∀ j<n, e j∈Icc 0 1)
    {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1)
    (mass : ∀ j<n, p ≤ P.real {w | ∀ i : {i // zone i=j}, X (t i) w ≤ -1}) :
    let A := {w | ∀ i, X (t i) w ≤ k i}
    P.real A - P.real {w | ∀ i, X (t i) w ≤ k i + if zone i < n then -(e (zone i)) else 0} ≤
      ((-log p)*∑ j ∈ Finset.range n,e j)*P.real A := by
  classical
  let d (m : ℕ) (i : ι) : ℝ := if zone i < m then -(e (zone i)) else 0
  let E (m : ℕ) := {w | ∀ i, X (t i) w ≤ k i+d m i}
  have cn : 0 ≤ -log p := neg_nonneg.mpr (log_nonpos hp.le h1)
  have mono {m : ℕ} (hmn : m≤n) : P.real (E m) ≤ P.real (E 0) := by
    apply measureReal_mono _ (measure_ne_top P _)
    intro w hw i
    have dn : d m i ≤ 0 := by
      dsimp [d];split_ifs with h
      · exact neg_nonpos.mpr (he _ (lt_of_lt_of_le h hmn)).1
      · exact le_rfl
    simpa only [d,Nat.not_lt_zero,ite_false,add_zero] using ((hw i).trans (add_le_of_nonpos_right dn))
  have step (m : ℕ) (h : m<n) : P.real (E m)-P.real (E (m+1)) ≤ (-log p)*e m*P.real (E m) := by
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
    have new := split (m+1) (-(e m)) (fun i hi => by
      simp only [d,show zone i<m+1 ↔ zone i<m by omega]) (fun i hi => by simp [d,hi])
    rw [new,old]
    exact gaussian_block_band H hm cen pos
      (fun i : {i // zone i≠m} => t i) (fun i : {i // zone i=m} => t i)
      (fun i => k i+d m i) (fun i => k i) (fun i => hk i (by simpa only [i.property] using h))
      hp (he m h).1 (he m h).2 (mass m h)
  have S (m : ℕ) (h : m≤n) : P.real (E 0)-P.real (E m) ≤
      ((-log p)*∑ j ∈ Finset.range m,e j)*P.real (E 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have mh : m<n := by omega
      have inc := (step m mh).trans (mul_le_mul_of_nonneg_left (mono mh.le) (mul_nonneg cn (he m mh).1))
      have previous := ih mh.le
      rw [Finset.sum_range_succ,mul_add,add_mul]
      linarith only [inc,previous]
  simpa only [E,d,Nat.not_lt_zero,ite_false,add_zero] using S n le_rfl

#print axioms finite_block_lower_band
end KiwiLean.R007.Gaussian
