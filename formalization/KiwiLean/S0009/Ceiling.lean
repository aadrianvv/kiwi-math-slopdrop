import KiwiLean.S0009.Cell
import KiwiLean.S0009.Density

/-! No macroscopic lattice occupation can exceed the continuous
maximum by more than the prescribed tolerance. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

lemma segment_size (a : ℤ) (d : ℕ) :
    (Finset.Icc a (a+d)).card = d+1 := by rw [Int.card_Icc];omega

lemma block_spent {w : Path} {n : ℕ} (p : 0 < n) {A δ : ℝ}
    {k : ℕ} {a : ℤ}
    (h : ∀ y ∈ segment a ⌊δ*√n⌋₊, (k:ℝ)*√n ≤ A*gridCount w n y) :
    δ*k ≤ A*volume.real (spent w n (Finset.Icc a (a+↑⌊δ*√n⌋₊))) := by
  let d := ⌊δ*√n⌋₊
  let Z := Finset.Icc a (a+↑d)
  have E := Finset.sum_le_sum (s := Z) (fun y hy => h y (Finset.mem_Icc.mp hy))
  rw [Finset.sum_const,←Finset.mul_sum,nsmul_eq_mul,show Z.card = d+1 from segment_size a d,
    Nat.cast_add,Nat.cast_one] at E
  rw [spent_cost w p,←mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_trans _ E
  have H : δ*√n ≤ (d:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have J := mul_le_mul_of_nonneg_right H (show 0 ≤ (k:ℝ)*√n by positivity)
  have S := sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  linarith [congrArg (fun z => δ*k*z) S]

namespace Tracked
variable {w : Path} {n : ℕ} {f L : ℝ → ℝ} {ε : ℝ} (h : Tracked w n f ε)
include h

lemma visited {R : ℝ} (b : ∀ t ∈ Ico (0:ℝ) 1, |f t| ≤ R-1)
    (u : ε ≤ 1) {z : ℤ} (q : 0 < gridCount w n z) : |(z:ℝ)| ≤ R*√n := by
  obtain ⟨i,hi,c⟩ := Finset.exists_ne_zero_of_sum_ne_zero q.ne'
  have E : position w i = z := by split at c <;> simp_all
  have P := Finset.mem_range.mp hi
  have N : 0 < n := by omega
  have T : (i:ℝ)/n ∈ cell n i := ⟨le_rfl,
    (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)⟩
  have Q := h i P _ T
  rw [E,abs_le] at Q
  have H := abs_le.mp (b _ (cell_unit N P T))
  rw [←div_le_iff₀ (by positivity : 0 < √n),←abs_of_nonneg (sqrt_nonneg (n:ℝ)),←abs_div,
    abs_le]
  constructor <;> linarith

lemma block_cover (p : 0 < n) (a : ℤ) {δ : ℝ} (dp : 0 < δ) :
    spent w n (Finset.Icc a (a+↑⌊δ*√n⌋₊)) ⊆
      occupation f (a/√n-ε) (a/√n+δ+ε) := by
  intro t ht
  obtain ⟨i,l,g,T⟩ := in_spent.mp ht
  obtain ⟨u,v⟩ := Finset.mem_Icc.mp g
  have Q := abs_le.mp (h i l t T)
  have P : 0 < √n := by positivity
  have E : (a:ℝ) ≤ position w i := by exact_mod_cast u
  have D : (position w i:ℝ) ≤ a + (↑⌊δ*√n⌋₊:ℝ) := by exact_mod_cast v
  have G : (position w i:ℝ)/√n ≤ a/√n+δ := by
    rw [div_le_iff₀ P,add_mul,div_mul_cancel₀ _ P.ne']
    linarith [Nat.floor_le (show 0 ≤ δ*√n by positivity)]
  exact ⟨cell_unit p l T,by linarith [div_le_div_of_nonneg_right E P.le],by linarith⟩

lemma ceiling (p : 0 < n) {R A δ m : ℝ} {M : ℕ}
    (b : ∀ t ∈ Ico (0:ℝ) 1, |f t| ≤ R-1) (D : Density f L)
    (fave : ∀ y, L y ≤ m) (ap : 0 < A) (dp : 0 < δ)
    (u : 0 < ε) (v : ε ≤ 1) (q : A*m+2 ≤ M)
    (small : 2*ε*M < δ) (stable : Stable n R A δ M w) (z : ℤ) :
    A*gridCount w n z < (A*m+6)*√n := by
  have S : 0 < √n := by positivity
  have P := D.positive fave
  let k := ⌊A*m⌋₊+2
  have E : (k:ℝ) ≤ A*m+2 := by
    unfold k
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith [Nat.floor_le (show 0 ≤ A*m by positivity)]
  have F : A*m+1 ≤ k := by
    unfold k
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith [Nat.lt_floor_add_one (A*m)]
  by_contra! r
  have Z : 0 < gridCount w n z := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at r
    exact (not_le_of_gt (by positivity : 0 < (A*m+6)*√n)) r
  obtain ⟨a,_,H⟩ := stable z (h.visited b v Z) k (Nat.cast_le.mp (E.trans q))
    ((mul_le_mul_of_nonneg_right (by linarith : (k+4:ℝ) ≤ A*m+6) S.le).trans r)
  have W := (block_spent p H).trans (mul_le_mul_of_nonneg_left
    ((measureReal_mono (h.block_cover p a dp) (occupation_finite _ _ _)).trans
      (D.upper (by linarith) fave)) ap.le)
  linarith [mul_le_mul_of_nonneg_left F dp.le,mul_le_mul_of_nonneg_left q u.le]

end Tracked
end KiwiLean.S0009
