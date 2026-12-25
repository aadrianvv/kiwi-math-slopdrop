import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! # A good relative collar for nested conditioning events

A long sequence of nested rings has a shoulder across which the
conditional price of *every* subsequent event changes little. The
cost is relative to the small ring probability; no independence or
bounded density assumption is made. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set MeasureTheory

theorem relative_collar {k : ℕ} (kp : 0 < k) {h : ℝ} (hp : 0 ≤ h)
    (f : ℕ → ℝ) (cap : f k ≤ h^k*f 0) : ∃ i < k, f (i+1) ≤ h*f i := by
  by_contra! bad
  have low (n : ℕ) (hn : n ≤ k) : h^n*f 0 ≤ f n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) hp).trans (bad n (by omega)).le
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
  rw [pow_succ',mul_assoc] at cap
  exact ((mul_le_mul_of_nonneg_left (low m (by omega)) hp).trans_lt (bad m (by omega))).not_ge cap

theorem price_near {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {G H : Set Ω} (sub : G ⊆ H) (gm : MeasurableSet G) (gp : 0 < μ.real G)
    {ε : ℝ} (en : 0 ≤ ε) (cap : μ.real H ≤ (1+ε)*μ.real G) (E : Set Ω) :
    |μ.real (G ∩ E) / μ.real G - μ.real (H ∩ E) / μ.real H| ≤ ε := by
  have gh := measureReal_mono (μ:=μ) sub
  have pos := gp.trans_le gh
  have ngnh := measureReal_mono (μ:=μ) (inter_subset_inter sub (Subset.rfl : E ⊆ E))
  have inter : H ∩ E ∩ G = G ∩ E := by
    ext x;exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩
  have v := measureReal_inter_add_sdiff (μ:=μ) (s:=H ∩ E) gm
  rw [inter] at v
  have w := measureReal_inter_add_sdiff (μ:=μ) (s:=H) gm
  rw [inter_eq_right.mpr sub] at w
  have cd := measureReal_mono (μ:=μ) (show (H ∩ E) \ G ⊆ H \ G from
    fun _ h => ⟨h.1.1,h.2⟩)
  let p := μ.real (G ∩ E) / μ.real G
  let q := μ.real (H ∩ E) / μ.real H
  have p0 : 0 ≤ p := div_nonneg measureReal_nonneg gp.le
  have p1 : p ≤ 1 := div_le_one_of_le₀ (measureReal_mono inter_subset_left) gp.le
  have pG : p*μ.real G = μ.real (G ∩ E) := div_mul_cancel₀ _ gp.ne'
  have qH : q*μ.real H = μ.real (H ∩ E) := div_mul_cancel₀ _ pos.ne'
  have d0 := sub_nonneg.mpr gh
  have bound := mul_le_mul_of_nonneg_right p1 d0
  have floor := mul_nonneg p0 d0
  have eh := mul_le_mul_of_nonneg_left gh en
  change |p-q| ≤ ε
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ pos <;>
    nlinarith only [v,w,cd,cap,pG,qH,bound,floor,eh,ngnh]

theorem conditioning_collar {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (G : ℕ → Set Ω) (step : ∀ i, G i ⊆ G (i+1)) (gm : ∀ i, MeasurableSet (G i))
    (gp : 0 < μ.real (G 0)) {k : ℕ} (kp : 0 < k) {ε : ℝ} (en : 0 ≤ ε)
    (cap : μ.real (G k) ≤ (1+ε)^k*μ.real (G 0)) :
    ∃ i < k, ∀ E : Set Ω,
      |μ.real (G i ∩ E)/μ.real (G i) - μ.real (G (i+1) ∩ E)/μ.real (G (i+1))| ≤ ε := by
  obtain ⟨i,ik,small⟩ := relative_collar kp (show 0 ≤ 1+ε by linarith) (fun n => μ.real (G n)) cap
  refine ⟨i,ik,?_⟩
  have mono := monotone_nat_of_le_succ step
  exact price_near μ (step i) (gm i) (gp.trans_le (measureReal_mono (mono (Nat.zero_le i)))) en small

#print axioms price_near
#print axioms conditioning_collar
end KiwiLean.R404.RingTransfer
