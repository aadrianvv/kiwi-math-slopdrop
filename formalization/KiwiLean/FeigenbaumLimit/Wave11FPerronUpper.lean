import KiwiLean.FeigenbaumLimit.Wave11FPerronTrack
import Mathlib.Algebra.Order.Field.Rat

namespace KiwiLean.Wave11F
open KiwiLean.Feigenbaum
noncomputable section

theorem pivot_mono_in_initial {s x : ℝ} {n : ℕ} (h : s≤x)
    (hs : ∀ i<n,0<py s i) (hx : ∀ i<n,0<py x i) :
    ∀ j≤n,py s j≤py x j ∧ pd x j≤pd s j := by
  intro j hj
  induction j with
  | zero => exact ⟨h,le_rfl⟩
  | succ j ih =>
    obtain ⟨hy,hd⟩ := ih (by omega)
    have hD₁ := pd_at_least_one x hx (show j≤n by omega)
    have hD₂ := pd_at_least_one s hs (show j≤n by omega)
    have H₀ : (pd x j)^2≤(pd s j)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0≤pd s j+pd x j by linarith)]
    have H₁ : (pd x j)^2/py x j≤(pd s j)^2/py s j := by
      exact (div_le_div_of_nonneg_right H₀ (hx j (by omega)).le).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (hs j (by omega)) hy)
    rw [py_succ,py_succ,pd_succ,pd_succ]
    have H₂ := mul_le_mul_of_nonneg_left H₁ (show (0:ℝ)≤2 by norm_num)
    have E₀ : 2*pd x j^2/py x j=2*(pd x j^2/py x j) := by ring
    have E₁ : 2*pd s j^2/py s j=2*(pd s j^2/py s j) := by ring
    rw [E₀,E₁]
    constructor <;> linarith

theorem test_point_above (n : ℕ) (s : ℝ) (hs : ∀ i<n,0<py s i)
    (hend : (py s n+s)/2>pd s n) : topEigen n<s := by
  by_contra! h
  have H := topEigen_positive_pivots n
  obtain ⟨hY,hD⟩ := pivot_mono_in_initial h hs H.1 n le_rfl
  have E := H.2.2
  change (py (topEigen n) n+topEigen n)/2=pd (topEigen n) n at E
  linarith

theorem upper_pivots_large (n : ℕ) (hn : 10≤n) :
    ∀ j≤n,5≤py ((n:ℝ)+1) j ∧ 1≤pd ((n:ℝ)+1) j ∧ pd ((n:ℝ)+1) j≤3/2 ∧
      ((n:ℝ)+1)^2-9*(j:ℝ)≤(py ((n:ℝ)+1) j)^2 := by
  let s := (n:ℝ)+1
  have Hn : (10:ℝ)≤n := by exact_mod_cast hn
  have HS : 25≤s^2-9*(n:ℝ) := by
    dsimp [s]
    nlinarith [mul_nonneg (show 0≤(n:ℝ)-10 by linarith) (show 0≤(n:ℝ)+3 by linarith)]
  intro j hj
  induction j with
  | zero => norm_num [py,pd,state]; linarith
  | succ j ih =>
    obtain ⟨hy,hd,hd',hSq⟩ := ih (by omega)
    let y := py s j
    let d := pd s j
    let q := d^2/y
    have hY : 0<y := by dsimp [y]; linarith
    have Hsq : d^2≤9/4 := by
      have h := mul_nonneg (show 0≤3/2-d by exact sub_nonneg.mpr hd') (show 0≤3/2+d by dsimp [d]; linarith)
      nlinarith
    have hQ : 0≤q := div_nonneg (sq_nonneg _) hY.le
    have hQ' : q≤(1:ℝ)/2 := by dsimp [q]; exact (div_le_iff₀ hY).mpr (by dsimp [y] at *; linarith)
    have HD : pd s (j+1)=1+q := pd_succ s j
    have HY : py s (j+1)=y-2*q := by rw [py_succ]; dsimp [q,y,d]; ring
    have Hnext0 : 0<py s (j+1) := by rw [HY]; change 5≤y at hy; linarith
    have Hdelta : y^2-(py s (j+1))^2≤9 := by
      rw [HY]
      have HE : y*q=d^2 := by dsimp [q]; field_simp
      nlinarith [sq_nonneg q]
    have HP : s^2-9*((j+1:ℕ):ℝ)≤(py s (j+1))^2 := by
      push_cast
      change s^2-9*(j:ℝ)≤y^2 at hSq
      linarith
    have Hcast : (((j+1:ℕ):ℝ))≤n := by exact_mod_cast hj
    have hY' : 5≤py s (j+1) := by
      by_contra! h
      nlinarith [mul_pos (show 0<5-py s (j+1) by linarith) (show 0<5+py s (j+1) by linarith)]
    exact ⟨hY',by linarith,by linarith,HP⟩

-- This exact rational check covers only eight small levels. The recursion is
-- symbolic for all larger levels, and no finite adjacency matrix is searched.
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem upper_small_rat : ∀ n : Fin 10, 2≤n.val →
    (∀ i : Fin 10, i.val<n.val → 0<(state ((n.val:ℚ)+1) i.val).1) ∧
    ((state ((n.val:ℚ)+1) n.val).1+((n.val:ℚ)+1))/2>(state ((n.val:ℚ)+1) n.val).2 := by decide +kernel

theorem topEigen_le_linear (n : ℕ) (hn : 2≤n) : topEigen n<(n:ℝ)+1 := by
  apply test_point_above
  by_cases hn' : 10≤n
  · intro j hj
    exact lt_of_lt_of_le (by norm_num) (upper_pivots_large n hn' j hj.le).1
  · intro j hj
    have H := (upper_small_rat ⟨n,by omega⟩ hn).1 ⟨j,by omega⟩ hj
    have E := congrArg Prod.fst (state_map (Rat.castHom ℝ) ((n:ℚ)+1) j)
    have E' : ((state ((n:ℚ)+1) j).1:ℝ)=py ((n:ℝ)+1) j := by simpa [py] using E
    rw [←E']
    exact_mod_cast H
  · by_cases hn' : 10≤n
    · have h := upper_pivots_large n hn' n le_rfl
      linarith [h.1,h.2.2,show (10:ℝ)≤n by exact_mod_cast hn']
    · have H := (upper_small_rat ⟨n,by omega⟩ hn).2
      have E := state_map (Rat.castHom ℝ) ((n:ℚ)+1) n
      have E₁ := congrArg Prod.fst E
      have E₂ := congrArg Prod.snd E
      have HE₁ : ((state ((n:ℚ)+1) n).1:ℝ)=py ((n:ℝ)+1) n := by simpa [py] using E₁
      have HE₂ : ((state ((n:ℚ)+1) n).2:ℝ)=pd ((n:ℝ)+1) n := by simpa [pd] using E₂
      rw [←HE₁,←HE₂]
      exact_mod_cast H

#print axioms upper_small_rat
#print axioms topEigen_le_linear
end
end KiwiLean.Wave11F
