import KiwiLean.P5a.SpreadPGF

/-! Average the greedy first-level split under the actual forest
law. The potential uses only the existing exact generation PGF. -/
namespace KiwiLean.P5a.Forest.Spread
open MeasureTheory
open scoped ENNReal
noncomputable section

private theorem avg_const {α : Type*} (p : PMF α) (c : ℝ≥0∞) :
    massSum p (fun _ ↦ c) = c := by
  rw [massSum,ENNReal.tsum_mul_right,p.tsum_coe,one_mul]

private theorem avg_mono {α : Type*} (p : PMF α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ p.support, f x ≤ g x) : massSum p f ≤ massSum p g := by
  refine ENNReal.tsum_le_tsum fun x ↦ ?_
  by_cases hx : p x = 0
  · simp [hx]
  exact mul_le_mul_right (h x hx) _

private theorem avg_add {α : Type*} (p : PMF α) (f g : α → ℝ≥0∞) :
    massSum p (fun x ↦ f x + g x) = massSum p f + massSum p g := by
  simp only [massSum,mul_add,ENNReal.tsum_add]

private theorem avg_bound {α : Type*} (p : PMF α) (c d : ℝ≥0∞)
    {f g : α → ℝ≥0∞} (h : ∀ x ∈ p.support, c ≤ f x + g x) (hg : massSum p g ≤ d) :
    c ≤ massSum p f + d := by
  have hh := avg_mono p (f := fun _ ↦ c) (g := fun x ↦ f x + g x) h
  rw [avg_const,avg_add] at hh
  exact hh.trans (add_le_add le_rfl hg)

def meanBest (B a m : ℕ) : ℝ≥0∞ :=
  massSum (forestLaw (treeLaw a) m) (fun f ↦ best B a f)

theorem mean_step (B a k : ℕ) :
    (B : ℝ≥0∞) + massSum (forestLaw (treeLaw 1) k)
      (fun f ↦ meanBest B a (generation 1 f).length) ≤ meanBest B (a+1) (B+k) := by
  let p := forestLaw (treeLaw (a+1)) B
  let c := (B:ℝ≥0∞) + massSum (forestLaw (treeLaw 1) k)
    (fun f ↦ meanBest B a (generation 1 f).length)
  rw [meanBest,← forestLaw_append,massSum_bind]
  refine (avg_const p c).symm.le.trans (avg_mono p fun f hf ↦ ?_)
  rw [massSum_map,show a+1 = 1+a by omega,← forestLaw_graft,massSum_bind]
  have hl : f.length = B := forestLaw_length hf
  unfold c
  rw [← avg_const (forestLaw (treeLaw 1) k) (B:ℝ≥0∞),← avg_add]
  refine avg_mono _ fun g _ ↦ ?_
  rw [meanBest,massSum_map,← avg_const (forestLaw (treeLaw a) (generation 1 g).length)
    (B:ℝ≥0∞),← avg_add]
  refine avg_mono _ fun r hr ↦ ?_
  have hh := best_concat B 1 a f (graft 1 g r)
  rw [generation_graft (forestLaw_length hr)] at hh
  have hroot := best_roots B f hl.le
  rw [hl] at hroot
  exact_mod_cast (Nat.add_le_add_right hroot _).trans hh

theorem mean_roots {B m : ℕ} (hm : m ≤ B) (a : ℕ) :
    (m:ℝ≥0∞) ≤ meanBest B (a+1) m := by
  refine (avg_const (forestLaw (treeLaw (a+1)) m) (m:ℝ≥0∞)).symm.le.trans
    (avg_mono _ fun f hf ↦ ?_)
  have hl := forestLaw_length hf
  have hh := best_step B a f
  rw [hl,min_eq_right hm] at hh
  exact_mod_cast (Nat.le_add_right _ _).trans hh

theorem risk_initial {B a m : ℕ} (hB : 2 ≤ B) :
    (B:ℝ≥0∞)*(a+1) ≤ m + (B:ℝ≥0∞)*(a+1)*(ENNReal.ofReal (base B (a+1)))^m := by
  have hb : 0 < B := by omega
  have hp := (base_bounds hB (Nat.succ_pos a)).1.le
  have hh := ENNReal.ofReal_le_ofReal (shortfall ((B:ℝ)*(a+1)) (by positivity)
    hp (by rw [base,Nat.cast_succ]) m)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (show 0 ≤ (B:ℝ)*(a+1) by positivity),ENNReal.ofReal_pow hp,
    ENNReal.ofReal_mul (Nat.cast_nonneg B),ENNReal.ofReal_add (Nat.cast_nonneg a)
      zero_le_one] at hh
  simpa only [ENNReal.ofReal_natCast,ENNReal.ofReal_one] using hh

theorem risk_next {B a : ℕ} (hB : 2 ≤ B) (ha : 0 < a) (k : ℕ) :
    massSum (forestLaw (treeLaw 1) k) (fun f ↦
      (B:ℝ≥0∞)*a*(ENNReal.ofReal (base B a))^(generation 1 f).length) ≤
      (B:ℝ≥0∞)*(a+1)*(ENNReal.ofReal (base B (a+1)))^(B+k) := by
  obtain ⟨hp,hp'⟩ := base_bounds hB ha
  have he := treeLaw_pgf 1 0 hp hp'
  rw [massSum_mul_left,forestLaw_pgf,he]
  have hh := ENNReal.ofReal_le_ofReal (risk_step hB ha k)
  have hg := (generation_base hB ha).1
  have hb := (base_bounds hB (Nat.succ_pos a)).1.le
  rw [ENNReal.ofReal_mul (show 0 ≤ (B:ℝ)*a by positivity),
    ENNReal.ofReal_mul (show 0 ≤ (B:ℝ)*(a+1) by positivity),
    ENNReal.ofReal_pow hg,ENNReal.ofReal_pow hb,
    ENNReal.ofReal_mul (Nat.cast_nonneg B),ENNReal.ofReal_mul (Nat.cast_nonneg B),
    ENNReal.ofReal_add (Nat.cast_nonneg a) zero_le_one] at hh
  simpa only [ENNReal.ofReal_natCast,ENNReal.ofReal_one] using hh

theorem baseline {B : ℕ} (hB : 2 ≤ B) (a m : ℕ) :
    (B:ℝ≥0∞)*a ≤ meanBest B a m + (B:ℝ≥0∞)*a*(ENNReal.ofReal (base B a))^m := by
  induction a generalizing m with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_succ]
    rcases le_or_gt m B with hm | hm
    · exact (risk_initial hB).trans (add_le_add (mean_roots hm a) le_rfl)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm.le
    have hh := mean_step B a k
    have ht : (B:ℝ≥0∞)*a ≤
        massSum (forestLaw (treeLaw 1) k) (fun f ↦ meanBest B a (generation 1 f).length) +
          (B:ℝ≥0∞)*(a+1)*(ENNReal.ofReal (base B (a+1)))^(B+k) := by
      by_cases ha : a = 0
      · simp [ha]
      exact avg_bound _ _ _ (fun f _ ↦ ih (generation 1 f).length)
        (risk_next hB (Nat.pos_of_ne_zero ha) k)
    conv_lhs => rw [mul_add,mul_one,add_comm]
    exact (add_le_add le_rfl ht).trans (by rw [← add_assoc]; exact add_le_add hh le_rfl)

#print axioms baseline
end
end KiwiLean.P5a.Forest.Spread