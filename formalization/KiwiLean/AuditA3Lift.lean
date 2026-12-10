module
public import KiwiLean.AuditA3Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-! Repetition of a modular root condition at a higher precision. -/
public section
namespace KiwiLean.AuditA3
open Finset Polynomial

theorem eval_dvd_iff_of_dvd_sub (f : ℤ[X]) {a b m : ℤ} (h : m ∣ a-b) :
    m ∣ f.eval a ↔ m ∣ f.eval b := by
  have hs := h.trans (Polynomial.sub_dvd_eval_sub a b f)
  exact ⟨fun ha => by simpa using dvd_sub ha hs, fun hb => by simpa using dvd_add hs hb⟩

/-- Count copies of a periodic predicate by quotient and remainder. -/
theorem count_periodic (a b : ℕ) (ha : 0 < a) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ i j, P (i*a+j) ↔ P j) :
    ((range (b*a)).filter P).card = b * ((range a).filter P).card := by
  conv_rhs => rw [← card_range b, ← card_product]
  symm
  apply card_bij' (fun w _ => w.1*a+w.2) (fun z _ => (z/a,z%a))
  · intro w hw
    obtain ⟨hi,hj⟩ := mem_product.mp hw
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, (h _ _).mpr hp⟩
    exact (Nat.add_lt_add_left (mem_range.mp hj) _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right a (mem_range.mp hi))
  · intro z hz
    obtain ⟨hz,hp⟩ := mem_filter.mp hz
    apply mem_product.mpr
    refine ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul ha).mpr (mem_range.mp hz)),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ ha),?_⟩⟩
    apply (h (z/a) (z%a)).mp
    rwa [Nat.div_add_mod']
  · intro w hw
    have hj := mem_range.mp (mem_filter.mp (mem_product.mp hw).2).1
    apply Prod.ext
    · change (w.1*a+w.2)/a = w.1
      rw [Nat.mul_comm w.1 a,Nat.mul_add_div ha,Nat.div_eq_of_lt hj,Nat.add_zero]
    · simp [Nat.mod_eq_of_lt hj]
  · intro z _
    exact Nat.div_add_mod' z a

theorem count_lift (p s t : ℕ) (hs : s ≤ t) (hp : 0 < p) (f : ℤ[X]) :
    ((range (p^t)).filter fun x : ℕ => (p:ℤ)^s ∣ f.eval (x:ℤ)).card =
      p^(t-s) * rootCount p s f := by
  have hpow : p^t = p^(t-s)*p^s := by rw [← pow_add, Nat.sub_add_cancel hs]
  rw [hpow]
  apply count_periodic (p^s) (p^(t-s)) (pow_pos hp _)
  intro i j
  apply eval_dvd_iff_of_dvd_sub
  push_cast
  simp

#print axioms count_lift
end KiwiLean.AuditA3
