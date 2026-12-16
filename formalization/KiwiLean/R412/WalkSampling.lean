import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import KiwiLean.R412.RulerWitness

/-!
# R412: actual site lists by subsampling a calibrated walk

Take the largest multiple of 32D spacing that fits, placing any
remainder in the last gap. A track shorter than the spacing uses
just its two endpoints. The distance ruler may repeat values on
unrelated graph vertices; calibration on the walk is sufficient.
-/

set_option autoImplicit false
open SimpleGraph

namespace KiwiLean.R412.Adaptive.ProjectionAxis

variable {X : Type*} {G : SimpleGraph X} {D : ℕ} (A : ProjectionAxis X D)
  (p : G.Walk A.left A.right)

theorem calibrated (hm : (p.length:ℝ) = A.ρ A.right)
    (h : ∀ i < p.length, |A.ρ (p.getVert (i+1)) - A.ρ (p.getVert i)| ≤ 1)
    (i : ℕ) (hi : i ≤ p.length) : A.ρ (p.getVert i) = i := by
  let f (i : ℕ) := A.ρ (p.getVert i) - i
  have ha (a b : ℕ) (hab : a ≤ b) (hb : b ≤ p.length) : f b ≤ f a := by
    induction b,hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih =>
      have h' := (abs_le.mp (h b hb)).2
      have hh := ih (Nat.le_of_succ_le hb)
      unfold f at hh ⊢
      rw [Nat.cast_succ]; linarith
  have hl := ha 0 i (Nat.zero_le _) hi
  have hr := ha i p.length hi le_rfl
  unfold f at hl hr
  rw [p.getVert_zero,A.start,Nat.cast_zero] at hl
  rw [p.getVert_length,hm] at hr
  linarith

def intervals (D m : ℕ) := max 1 (m/(32*D))

def checkpoint (D m : ℕ) (i : Fin (intervals D m+1)) : ℕ :=
  if i.val = intervals D m then m else i.val*(32*D)

variable {m : ℕ}

theorem checkpoint_le (i : Fin (intervals D m+1)) : checkpoint D m i ≤ m := by
  unfold checkpoint
  split
  · exact le_rfl
  rename_i h
  have ht : i.val < intervals D m := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) h
  have hh : i.val ≤ m/(32*D) := by
    rcases lt_max_iff.mp ht with h|h
    · exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)) ▸ Nat.zero_le _
    exact h.le
  exact (Nat.mul_le_mul_right (32*D) hh).trans (Nat.div_mul_le_self _ _)

theorem checkpoint_gap (hd : 0 < D) (i : Fin (intervals D m)) :
    checkpoint D m i.castSucc ≤ checkpoint D m i.succ ∧
    checkpoint D m i.succ ≤ checkpoint D m i.castSucc + 64*D ∧
    (1 < intervals D m → checkpoint D m i.castSucc + 32*D ≤ checkpoint D m i.succ) := by
  have h₀ : i.castSucc.val ≠ intervals D m := i.isLt.ne
  rw [checkpoint,ite_eq_right h₀,checkpoint]
  simp only [Fin.val_castSucc,Fin.val_succ]
  split
  · rename_i h
    have hu := Nat.mod_add_div m (32*D)
    rw [mul_comm (32*D)] at hu
    have hl := Nat.mod_lt m (show 0 < 32*D by positivity)
    rcases le_or_gt 1 (m/(32*D)) with hh|hh
    · have he : m/(32*D) = i.val+1 := by unfold intervals at *; omega
      rw [he,Nat.succ_mul i.val] at hu
      omega
    have he : m/(32*D) = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hh)
    have hi : i.val = 0 := by unfold intervals at *; omega
    rw [he,zero_mul] at hu
    rw [hi,zero_mul]
    unfold intervals
    omega
  rw [Nat.succ_mul i.val]
  omega

noncomputable def sitesOfWalk (hm : (p.length:ℝ) = A.ρ A.right)
    (h : ∀ i < p.length, |A.ρ (p.getVert (i+1)) - A.ρ (p.getVert i)| ≤ 1) :
    A.Sites (intervals D p.length) where
  atSite i := p.getVert (checkpoint D p.length i)
  first := by
    have hh : 0 ≠ intervals D p.length := (lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)).ne
    simp [checkpoint,hh]
  last := by simp [checkpoint]
  steps i := by
    rw [A.calibrated p hm h _ (checkpoint_le _),A.calibrated p hm h _ (checkpoint_le _)]
    have hg := checkpoint_gap (show 0 < D by exact_mod_cast A.hd) i
    exact ⟨sub_nonneg.mpr (by exact_mod_cast hg.1),
      sub_le_iff_le_add'.mpr (by exact_mod_cast hg.2.1)⟩
  gaps := by
    rcases le_or_gt (intervals D p.length) 1 with hh|hh
    · exact .inl hh
    right
    intro i
    rw [A.calibrated p hm h _ (checkpoint_le _),A.calibrated p hm h _ (checkpoint_le _)]
    apply le_sub_iff_add_le'.mpr
    exact_mod_cast (checkpoint_gap (show 0 < D by exact_mod_cast A.hd) i).2.2 hh

theorem sitesOfWalk_mem (hm : (p.length:ℝ) = A.ρ A.right)
    (h : ∀ i < p.length, |A.ρ (p.getVert (i+1)) - A.ρ (p.getVert i)| ≤ 1)
    (i : Fin (intervals D p.length+1)) :
    (A.sitesOfWalk p hm h).atSite i ∈ p.support := p.getVert_mem_support _

end KiwiLean.R412.Adaptive.ProjectionAxis
