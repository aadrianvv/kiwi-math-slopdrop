import KiwiLean.R411.ThirdData
import KiwiLean.R411.CollarTerms

/-! # Real bounds from the third-order certificate -/
noncomputable section
namespace KiwiLean.R411.Third
open Set Finset

def breadth (n : ℕ) := (width n : ℝ)/1000
def cutoff (n : ℕ) := (reach n : ℝ)/1000
def testPoint (n : ℕ) := (knot n : ℝ)/1000
def target (n : ℕ) (v : ℝ) :=
  let x := (n : ℝ)
  1/(8*x*(x-1)*(x-2)) + (1/(2*x)+0.173+1/3)/(4*(x-2)) +
    v*(1/(4*x*(x-1))+1/(4*(x-1)))/2 + v^3/12

variable {n : ℕ}

theorem certificate (hl : 17 ≤ n) (hu : n < 100) :
    let b := breadth n
    let d := cutoff n
    let u := testPoint n
    let x := (n : ℝ)
    0 < d ∧ d < b ∧ b ≤ 7/15 ∧ x*(2*b)^(n-1) < 1 ∧
    (0.3+d/2)*(total n n/1000:ℝ) < x-3 ∧
    8*(2*b)^(n-3) < 1-(1-d/b)^3 ∧
    0 < u ∧ 0.73/x*(2*u)^n ≤ 4 ∧
    target n (1-d) ≤ (2-(1+0.73/x)^3)*u^3/6 := by
  have hh := all_valid ⟨n-17,by omega⟩
  dsimp only at hh
  rw [Nat.add_sub_of_le hl] at hh
  unfold valid interior at hh
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := hh
  unfold breadth cutoff testPoint target
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using (Rat.cast_lt (K := ℝ)).mpr a
  · simpa using (Rat.cast_lt (K := ℝ)).mpr b
  · simpa using (Rat.cast_le (K := ℝ)).mpr c
  · simpa using (Rat.cast_lt (K := ℝ)).mpr d
  · simpa using (Rat.cast_lt (K := ℝ)).mpr e
  · simpa using (Rat.cast_lt (K := ℝ)).mpr f
  · simpa using (Rat.cast_lt (K := ℝ)).mpr g
  · simpa using (Rat.cast_le (K := ℝ)).mpr h
  · simpa using (Rat.cast_le (K := ℝ)).mpr i

theorem single_cost (hl : 17 ≤ n) (hu : n < 100) (i : ℕ) (hi : i < n) :
    1/(0.3 + min (breadth n) (Collar.grid ((i:ℝ)/n))) ≤ (cost n i:ℝ)/1000 := by
  have hn : 0 < n := by omega
  have hb := (certificate hl hu).2.2.1
  have hd : (0:ℝ) < 0.3 + min (breadth n) (4.4*((i:ℝ)/n)^2) := by
    unfold breadth
    positivity
  have hi' : (i:ℝ)/n ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hi.le)⟩
  refine (one_div_le_one_div_of_le hd (add_le_add le_rfl (Collar.grid_lower hi' hb))).trans ?_
  have h : 1000000*n^2 ≤ cost n i * (300*n^2 + min (width n*n^2) (4400*i^2)) := by
    unfold cost
    rw [mul_comm (_+1)]
    exact (Nat.lt_mul_div_succ _ (by positivity : 0 < 300*n^2 + min (width n*n^2) (4400*i^2))).le
  have hr : 1000000*(n:ℝ)^2 ≤ cost n i * (300*n^2 + min (width n*n^2) (4400*i^2)) := by
    exact_mod_cast h
  rw [div_le_div_iff₀ hd (by norm_num)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n^2 by positivity)
  rw [mul_assoc (cost n i:ℝ),add_mul,min_mul_of_nonneg _ _ (by positivity),div_pow,
    mul_assoc (4.4:ℝ),div_mul_cancel₀ _ (by positivity)]
  unfold breadth
  rw [show (width n:ℝ)/1000*n^2 = (width n*n^2:ℝ)/1000 by ring,
    show (4.4:ℝ)*i^2 = 4400*i^2/1000 by ring,min_div_div_right (by norm_num : (0:ℝ) ≤ 1000)]
  push_cast at hr
  linarith only [hr]

theorem barrier_bound (hl : 17 ≤ n) (hu : n < 100) :
    (0.3+cutoff n/2)*Collar.barrier n 0.3 (breadth n) < (n:ℝ)-3 := by
  have h (m : ℕ) (hm : m ≤ n) :
      ∑ i ∈ range m, 1/(0.3 + min (breadth n) (Collar.grid ((i:ℝ)/n))) ≤
        (total n m:ℝ)/1000 := by
    induction m with
    | zero => simp [total]
    | succ m ih =>
      rw [sum_range_succ,total,Nat.cast_add,add_div]
      exact add_le_add (ih (by omega)) (single_cost hl hu _ hm)
  have hc := (certificate hl hu).1
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h n le_rfl) (by positivity))
    (certificate hl hu).2.2.2.2.1

#print axioms barrier_bound
end KiwiLean.R411.Third
