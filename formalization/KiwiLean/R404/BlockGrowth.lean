import KiwiLean.R404.BlockMesh

/-! Localize the enlargement inequality. The sum over all centres
has at most quadratic growth, so an enlargement by a fixed number of
block widths must have bounded cost at some intermediate margin. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory KiwiLean.R398.Arm RectPivotal
open scoped Classical

theorem zone_mono (p : Icc (0:ℝ) 1) (r t : ℕ) {d e : ℕ} (le : d ≤ e) :
    blockSum p r t d ≤ blockSum p r t e := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => measureReal_nonneg)
  intro x hx
  simp only [zone,Finset.mem_product,Finset.mem_Icc] at hx ⊢
  omega

theorem zone_cap (p : Icc (0:ℝ) 1) (r t d : ℕ) (safe : d < r) :
    blockSum p r t d ≤ (4*(r:ℝ))^2 := by
  let X := Finset.Icc ((r:ℤ)-d) (3*(r:ℤ)+d)
  have size : X.card ≤ 4*r := by unfold X; rw [Int.card_Icc]; omega
  calc
    _ ≤ ∑ _ ∈ zone r d, (1:ℝ) := Finset.sum_le_sum fun _ _ => measureReal_le_one
    _ = ((X.card:ℝ))^2 := by simp [zone,X,pow_two]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast size) _

private theorem cubic (n : ℕ) : ((n:ℝ)+1)^3 ≤ (8:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ (8:ℝ) n]
    calc
      _ ≤ ((n:ℝ)+1 + ((n:ℝ)+1))^3 := by gcongr; linarith [Nat.cast_nonneg (α:=ℝ) n]
      _ = ((n:ℝ)+1)^3*8 := by ring
      _ ≤ _ := by gcongr

theorem doubling_margin {a : ℝ} (ap : 0 < a) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ (p : Icc (0:ℝ) 1) (r t : ℕ), 0 < t → L*t ≤ r →
      a*(t:ℝ)^2 ≤ blockSum p r t t →
      ∃ d : ℕ, t ≤ d ∧ d+104*t < r ∧ blockSum p r t (d+104*t) ≤ 8*blockSum p r t d := by
  obtain ⟨N,hn⟩ := exists_nat_gt ((840:ℝ)^2/a)
  refine ⟨210*(N+1),by omega,?_⟩
  intro p r t tp large low
  let m := r/(210*t)
  let d := fun j : ℕ => t+j*(104*t)
  have pos : 0 < 210*t := by omega
  have nm : N+1 ≤ m := (Nat.le_div_iff_mul_le pos).mpr (by rw [← mul_assoc,mul_comm (N+1)]; exact large)
  have far : d m < r := by
    have cap : m * (210*t) ≤ r := Nat.div_mul_le_self r _
    have mt := Nat.le_mul_of_pos_left t (by omega : 0 < m)
    dsimp [d]
    rw [mul_left_comm m] at cap ⊢
    omega
  by_contra! no
  have grow (j : ℕ) (jm : j ≤ m) : (8:ℝ)^j * (a*(t:ℝ)^2) ≤ blockSum p r t (d j) := by
    induction j with
    | zero => simpa [d] using low
    | succ j ih =>
      have within : d j + 104*t < r := by
        have h := Nat.mul_le_mul_right (104*t) jm
        rw [Nat.succ_mul] at h
        dsimp [d] at *
        omega
      rw [pow_succ',mul_assoc,show d (j+1) = d j + 104*t by simp [d,add_mul,add_assoc]]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)).trans
        (no _ (by unfold d; omega) within).le
  have big : (840:ℝ)^2 < ((m:ℝ)+1)*a :=
    ((div_lt_iff₀ ap).mp hn).trans_le (mul_le_mul_of_nonneg_right
      (by have : (N:ℝ) ≤ m := by exact_mod_cast (show N ≤ m by omega)
          linarith) ap.le)
  have top : 4*(r:ℝ) ≤ 840*((m:ℝ)+1)*t := by
    have h : r < (m+1)*(210*t) := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self m)
    exact_mod_cast (show 4*r ≤ 840*(m+1)*t by nlinarith only [h])
  have pay := (grow m le_rfl).trans (zone_cap p r t _ far)
  have tpos : 0 < (t:ℝ) := by exact_mod_cast tp
  apply pay.not_gt
  calc
    _ ≤ (840*((m:ℝ)+1)*t)^2 := by gcongr
    _ = 840^2 * (((m:ℝ)+1)^2 * t^2) := by ring
    _ < ((m:ℝ)+1)*a * (((m:ℝ)+1)^2 * t^2) := mul_lt_mul_of_pos_right big (by positivity)
    _ = ((m:ℝ)+1)^3 * (a*(t:ℝ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (cubic m) (by positivity)

#print axioms doubling_margin
end KiwiLean.R404.Triangular.Nolin.Gates
