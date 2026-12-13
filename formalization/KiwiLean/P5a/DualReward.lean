import KiwiLean.P5a.DualRegister

/-! A bounded cylinder test. At a live observation interpolate between
the two proposed payments; future factors are priced at their fresh
launch means. No regular conditional distributions are needed. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter Finset
noncomputable section

def quote (f : ℝ → ℝ) (c a : Proposal) : ℝ :=
  (a.2 * f (-c.1) + a.1 * f c.2) / (a.1 + a.2)

variable {a b p : Proposal}

theorem quote_bounds {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (c : Proposal) (ha : live a) :
    0 ≤ quote f c a ∧ quote f c a ≤ 1 := by
  have hh := add_pos ha.1 ha.2
  exact ⟨div_nonneg (add_nonneg (mul_nonneg ha.2.le (hf _).1)
    (mul_nonneg ha.1.le (hf _).1)) hh.le,(div_le_one hh).mpr (by
      rw [add_comm a.1 a.2]
      exact add_le_add (mul_le_of_le_one_right ha.2.le (hf _).2)
        (mul_le_of_le_one_right ha.1.le (hf _).2))⟩

theorem quote_meas {Ξ : Type*} [MeasurableSpace Ξ] {f : ℝ → ℝ} (hf : Measurable f)
    {c a : Ξ → Proposal} (hc : Measurable c) (ha : Measurable a) :
    Measurable (fun ω ↦ quote f (c ω) (a ω)) :=
  ((ha.snd.mul (hf.comp hc.fst.neg)).add (ha.fst.mul (hf.comp hc.snd))).div
    (ha.fst.add ha.snd)

theorem quote_paid (f : ℝ → ℝ) (c a : Proposal) (ha : feasible a) (hh : 0 < a.1+a.2)
    (hn : ¬ live a) : quote f c a = f (payment c a) := by
  by_cases h : a.1 = 0
  · rw [h,zero_add] at hh
    simp [quote,payment,h,hh.ne']
  · have hl := lt_of_le_of_ne ha.1 (Ne.symm h)
    have hu := (ha.2.eq_or_lt.resolve_right (fun k ↦ hn ⟨hl,k⟩)).symm
    simp [quote,payment,h,hu]

theorem quote_average (f : ℝ → ℝ) (c : Proposal) (u v : ℝ) (ha : live a) (hb : live b) :
    (∫ t, u * (quote f c (move a (roll a b t)) * v) ∂unitLaw) = u * (quote f c a * v) := by
  let A : Gap := ⟨a.1,a.2,ha.1,ha.2⟩
  let B : Gap := ⟨b.1,b.2,hb.1,hb.2⟩
  let g (y : ℝ) := u * (quote f c (move a y) * v)
  have hm : Measurable g := by unfold g quote move; dsimp; fun_prop
  change (∫ t, g (A.step B t) ∂unitLaw) = _
  rw [A.step_average B hm]
  have h₁ := (add_pos (A.meet B).left (A.meet B).right).ne'
  have h₂ := (add_pos ha.1 ha.2).ne'
  simp [Gap.average,g,quote,move]
  field_simp
  ring

structure Coupon (π : Measure Proposal) where
  f : ℕ → ℝ → ℝ
  meas : ∀ j, Measurable (f j)
  bounds : ∀ j z, 0 ≤ f j z ∧ f j z ≤ 1
  tail : ℕ → ℝ
  tailBounds : ∀ j, 0 ≤ tail j ∧ tail j ≤ 1
  recursion : ∀ j, tail j = (∫ p, quote (f j) p p ∂π) * tail (j+1)

namespace Coupon
variable {π : Measure Proposal} (C : Coupon π)

def past (k : ℕ) (d : ℕ → ℝ) : ℝ := ∏ j ∈ range k, C.f j (d j)

open Classical in
def value (x : Reg) : ℝ :=
  C.past x.2.2.1 x.2.2.2 *
    if live x.1 then quote (C.f x.2.2.1) x.2.1 x.1 * C.tail (x.2.2.1+1)
    else C.tail x.2.2.1

theorem measurable_value : Measurable C.value := by
  have h : Measurable (id : Reg → Reg) := measurable_id
  have hp : Measurable (fun z : ℕ × (ℕ → ℝ) ↦ C.past z.1 z.2) := by
    refine measurable_from_prod_countable_right (fun k ↦ ?_)
    exact Finset.measurable_prod (f := fun j (d : ℕ → ℝ) ↦ C.f j (d j)) (range k) (fun j _ ↦ (C.meas j).comp (measurable_pi_apply j))
  have hq : Measurable (fun z : ℕ × Reg ↦ quote (C.f z.1) z.2.2.1 z.2.1) :=
    measurable_from_prod_countable_right fun k ↦ quote_meas (C.meas k) h.snd.fst h.fst
  have hk := h.snd.snd.fst
  exact (hp.comp h.snd.snd).mul (Measurable.ite (measurable_live h.fst)
    ((hq.comp (hk.prodMk h)).mul ((measurable_of_countable (fun n ↦ C.tail (n+1))).comp hk))
    ((measurable_of_countable C.tail).comp hk))

theorem value_bound (x : Reg) : ‖C.value x‖ ≤ 1 := by
  have hp : 0 ≤ C.past x.2.2.1 x.2.2.2 := prod_nonneg (fun j _ ↦ (C.bounds j _).1)
  have hp' : C.past x.2.2.1 x.2.2.2 ≤ 1 :=
    prod_le_one₀ (fun j _ ↦ (C.bounds j _).1) (fun j _ ↦ (C.bounds j _).2)
  have ht := C.tailBounds x.2.2.1
  have ht' := C.tailBounds (x.2.2.1+1)
  unfold value
  split
  next h =>
    have hq := quote_bounds (C.bounds x.2.2.1) x.2.1 h
    rw [Real.norm_of_nonneg (mul_nonneg hp (mul_nonneg hq.1 ht'.1))]
    exact (mul_le_of_le_one_right hp ((mul_le_of_le_one_right hq.1 ht'.2).trans hq.2)).trans hp'
  next =>
    rw [Real.norm_of_nonneg (mul_nonneg hp ht.1)]
    exact (mul_le_of_le_one_right hp ht.2).trans hp'

theorem value_record (c : Proposal) (k : ℕ) (d : ℕ → ℝ) (r : Proposal)
    (hr : feasible r) (hh : 0 < r.1+r.2) :
    C.value (record c k d r) = C.past k d * (quote (C.f k) c r * C.tail (k+1)) := by
  unfold record
  split
  next h => simp [value,h]
  next h =>
    have he : C.past (k+1) (Function.update d k (payment c r)) = C.past k d * C.f k (payment c r) := by
      unfold past
      rw [prod_range_succ,Function.update_self]
      congr 1
      exact prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_range.mp hj).ne]
    simp [value,h,he,quote_paid _ _ _ hr hh h,mul_assoc]

end Coupon
#print axioms Coupon.value_record
end
end KiwiLean.P5a.Crossing.Dual
