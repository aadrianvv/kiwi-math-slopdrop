import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! The integer log-mesh, with an explicit alternative for a last partial
block containing no observation. All endpoint coincidences count. -/
namespace KiwiLean.P4a.Moving
open Real Set
noncomputable section

def logGrid (m s : ℝ) : Set ℝ :=
  {t | t ∈ Icc m (m+s) ∧ ∃ n : ℕ, 0 < n ∧ t = log n}

private lemma log_gap {m x y : ℝ} (hm : m ≤ x) (h : exp y ≤ exp x + 1) :
    y-x ≤ exp (-m) := by
  have he := log_le_sub_one_of_pos (show 0 < exp y / exp x by positivity)
  rw [log_div (exp_pos y).ne' (exp_pos x).ne',log_exp,log_exp] at he
  refine he.trans (le_trans ?_ (exp_le_exp.mpr (neg_le_neg hm)))
  rw [exp_neg,sub_le_iff_le_add,div_le_iff₀ (exp_pos x),add_mul,one_mul,
    inv_mul_cancel₀ (exp_pos x).ne',add_comm]
  exact h

theorem log_mesh {m s x : ℝ} (hx : x ∈ Icc m (m+s)) :
    (∃ t ∈ logGrid m s, |x-t| ≤ exp (-m)) ∨
      (logGrid m s = ∅ ∧ s < exp (-m)) := by
  let k := ⌊exp x⌋₊
  have hk : (k : ℝ) ≤ exp x := Nat.floor_le (exp_pos _).le
  by_cases hh : exp m ≤ k
  · have hp := (exp_pos m).trans_le hh
    have hl := (le_log_iff_exp_le hp).mpr hh
    have hu := (log_le_iff_le_exp hp).mpr hk
    refine Or.inl ⟨log k,⟨⟨hl,hu.trans hx.2⟩,k,by exact_mod_cast hp,rfl⟩,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    apply log_gap hl
    rw [exp_log hp]
    exact (Nat.lt_floor_add_one _).le
  let n := ⌈exp m⌉₊
  have hn : exp m ≤ n := Nat.le_ceil _
  have hp := (exp_pos m).trans_le hn
  have hl := (le_log_iff_exp_le hp).mpr hn
  have hu : log n - m ≤ exp (-m) := log_gap le_rfl (by
    rw [exp_log hp]
    exact (Nat.ceil_lt_add_one (exp_pos m).le).le)
  have he : x ≤ log n := (le_log_iff_exp_le hp).mpr (le_of_not_ge (fun h ↦
    hh (hn.trans (by exact_mod_cast (show n ≤ k from Nat.le_floor h)))))
  by_cases hb : log n ≤ m+s
  · refine Or.inl ⟨log n,⟨⟨hl,hb⟩,n,by exact_mod_cast hp,rfl⟩,?_⟩
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)]
    exact (sub_le_sub_left hx.1 _).trans hu
  refine Or.inr ⟨Set.eq_empty_iff_forall_notMem.mpr ?_,by linarith⟩
  rintro t ⟨ht,i,hi,rfl⟩
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  have hni : n ≤ i := Nat.ceil_le.mpr ((le_log_iff_exp_le hi').mp ht.1)
  exact hb ((Real.log_le_log hp (by exact_mod_cast hni)).trans ht.2)

lemma unit_grid {m : ℝ} (hm : 0 ≤ m) {x : ℝ} (hx : x ∈ Icc m (m+1)) :
    ∃ t ∈ logGrid m 1, |x-t| ≤ exp (-m) :=
  (log_mesh hx).resolve_right (fun hs ↦ hs.2.not_ge
    (exp_le_one_iff.mpr (neg_nonpos.mpr hm)))

#print axioms log_mesh
#print axioms unit_grid
end
end KiwiLean.P4a.Moving
