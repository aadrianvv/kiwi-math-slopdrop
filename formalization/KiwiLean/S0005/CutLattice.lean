import KiwiLean.S0005.CutPairs

/-! S0005. A deterministic lattice of trial cut times. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

namespace Plan
variable (P : Plan)
variable {n k : ℕ}

def center (i : Fin (P.B^n)) : ℝ := 1/4 + i.val * P.R n

theorem R_scale (h : k ≤ n) : (P.B:ℝ)^(n-k) * P.R n = P.R k := by
  have := P.Bpos
  unfold R
  rw [show (P.B:ℝ)^n = (P.B:ℝ)^k * (P.B:ℝ)^(n-k) by rw [←pow_add,Nat.add_sub_of_le h]]
  field_simp

theorem center_mem (i : Fin (P.B^n)) : P.center i ∈ central := by
  have e := P.R_scale (Nat.zero_le n)
  rw [Nat.sub_zero,R_zero] at e
  have v : (i.val:ℝ) ≤ (P.B:ℝ)^n := by exact_mod_cast i.isLt.le
  unfold center
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (P.R_pos _).le),
    by linarith [mul_le_mul_of_nonneg_right v (P.R_pos n).le]⟩

def near (i : Fin (P.B^n)) (k : ℕ) :=
  Finset.univ.filter (fun j : Fin (P.B^n) => |P.center i - P.center j| ≤ P.R k)

theorem near_card (i : Fin (P.B^n)) (hk : k ≤ n) :
    ((P.near i k).card : ℝ) ≤ 3 * (P.B:ℝ)^(n-k) := by
  let m := P.B^(n-k)
  have he : (m:ℝ) * P.R n = P.R k := by simpa [m] using P.R_scale hk
  have H : Set.MapsTo Fin.val (P.near i k : Set (Fin (P.B^n)))
      (Finset.Icc (i.val-m) (i.val+m)) := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    rw [abs_le,←he] at h
    unfold center at h
    have l : i.val ≤ j.val + m := by
      have l' : (i.val:ℝ) ≤ j.val + (m:ℝ) := le_of_mul_le_mul_right (by linarith) (P.R_pos n)
      exact_mod_cast l'
    have r : j.val ≤ i.val + m := by
      have r' : (j.val:ℝ) ≤ i.val + (m:ℝ) := le_of_mul_le_mul_right (by linarith) (P.R_pos n)
      exact_mod_cast r'
    exact Finset.mem_Icc.mpr ⟨by omega,r⟩
  have K := Finset.card_le_card_of_injOn _ H Fin.val_injective.injOn
  rw [Nat.card_Icc] at K
  have b : 0 < P.B := by exact_mod_cast P.Bpos
  have b' : 0 < m := pow_pos b _
  have bound : (P.near i k).card ≤ 3*m := by omega
  unfold m at bound
  exact_mod_cast bound

theorem index (i j : Fin (P.B^n)) :
    ∃ k ∈ Finset.range (n+1), j ∈ P.near i k ∧
      (k = n ∨ P.R (k+1) < |P.center i - P.center j|) := by
  have hi := P.center_mem i
  have hj := P.center_mem j
  let S := (Finset.range (n+1)).filter (fun k => j ∈ P.near i k)
  have hS : S.Nonempty := by
    refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [abs_le,P.R_zero]
    constructor <;> linarith [hi.1,hi.2,hj.1,hj.2]
  let k := S.max' hS
  have h := Finset.mem_filter.mp (S.max'_mem hS)
  refine ⟨k,h.1,h.2,?_⟩
  have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp h.1)
  rcases hk.eq_or_lt with e|e
  · exact Or.inl e
  right
  by_contra! h'
  have k' : k+1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩⟩
  exact (Nat.not_succ_le_self k) (Finset.le_max' S _ k')

end Plan
#print axioms Plan.near_card
end KiwiLean.S0005.Cut
