import KiwiLean.S0009.Sampled

/-! Explicit candidate grids for the two lower bounds. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
variable (V : Tilt) {x : ℝ} (p : 128 ≤ x) (q : V.speed*x ≤ 1/8)
include p q

lemma spacing : ∃ d : ℕ, 0 < d ∧ 12 ≤ x*d*V.speed ∧ x*d*V.speed ≤ 13 := by
  let d := ⌈12/(x*V.speed)⌉₊
  have P := V.speed_pos
  have xp : 0 < x := by linarith
  refine ⟨d,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · have H : 12/(x*V.speed) ≤ d := Nat.le_ceil _
    linarith [(div_le_iff₀ (by positivity : 0 < x*V.speed)).mp H]
  have H : (d:ℝ) < 12/(x*V.speed)+1 := Nat.ceil_lt_add_one (by positivity)
  have U := (lt_div_iff₀ (by positivity : 0 < x*V.speed)).mp
    (show (d:ℝ)-1 < 12/(x*V.speed) by linarith)
  linarith

lemma grid {d : ℕ} (dp : 0 < d) (l : 12 ≤ x*d*V.speed) (u : x*d*V.speed ≤ 13)
    {N : ℕ} (b : (N:ℝ) ≤ x^2/1024) (a : ℕ) :
    V.Sites x N (fun i => ↑(a+i*d:ℕ)) := by
  have xp : 0 < x := by linarith
  refine ⟨by linarith,q,by linarith [sq_nonneg x],?_⟩
  intro i j ij jN
  have G : a + i*d < a + j*d := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right ij dp) _
  have E : ((↑(a+j*d:ℕ):ℤ)-↑(a+i*d:ℕ)).natAbs = (j-i)*d := by
    rw [Nat.sub_mul];omega
  have T : (↑(j-i:ℕ):ℝ) ≤ N := by exact_mod_cast (show j-i ≤ N by omega)
  simp only [dist,E,Nat.cast_mul]
  refine ⟨by omega,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) (j-i))]
  apply le_of_mul_le_mul_left _ xp
  linarith [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) (j-i)),sq_nonneg x]

lemma short_candidates :
    ∃ (N : ℕ) (g : ℕ → ℤ), x/32 ≤ N ∧ V.Sites x N g ∧
      ∀ i < N, 3 ≤ g i*V.speed ∧ g i*V.speed ≤ 4 := by
  obtain ⟨d,dp,l,u⟩ := V.spacing p q
  let a := ⌈3/V.speed⌉₊
  let N := ⌊x/16⌋₊
  have s := V.speed_pos
  have xp : 0 < x := by linarith
  have L : (N:ℝ) ≤ x/16 := Nat.floor_le (by positivity)
  have H : x/16 < (N:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨N,_,by linarith,V.grid p q dp l u (by nlinarith) a,?_⟩
  intro i hi
  have U : (i:ℝ) ≤ N := by exact_mod_cast hi.le
  have F : 3/V.speed ≤ a := Nat.le_ceil _
  have E : (a:ℝ) < 3/V.speed+1 := Nat.ceil_lt_add_one (by positivity)
  have C := (lt_div_iff₀ s).mp (show (a:ℝ)-1 < 3/V.speed by linarith)
  have D := (div_le_iff₀ s).mp F
  push_cast
  constructor
  · linarith [show 0 ≤ (i:ℝ)*d*V.speed by positivity]
  apply le_of_mul_le_mul_left _ xp
  linarith [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) i),
    mul_le_mul_of_nonneg_right C.le xp.le]

lemma drift_candidates {h : ℕ} (b : x ≤ h*V.speed) :
    ∃ (N : ℕ) (g : ℕ → ℤ), x^2/2048 ≤ N ∧ V.Sites x N g ∧
      ∀ i < N, 0 < g i ∧ g i < h ∧ V.corr (h-g i)^2*x ≤ 1/8 := by
  obtain ⟨d,dp,l,u⟩ := V.spacing p q
  let N := ⌊x^2/1024⌋₊
  have s := V.speed_pos
  have xp : 0 < x := by linarith
  have L : (N:ℝ) ≤ x^2/1024 := Nat.floor_le (by positivity)
  have H : x^2/1024 < (N:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨N,_,by nlinarith,V.grid p q dp l u L d,?_⟩
  intro i hi
  have U : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
  have C : (↑(d+i*d:ℕ):ℝ)*V.speed ≤ x/2 := by
    apply le_of_mul_le_mul_left _ xp
    push_cast
    linarith [mul_le_mul_of_nonneg_right u (show 0 ≤ (i:ℝ)+1 by positivity),sq_nonneg x]
  have D : d+i*d < h := by
    exact_mod_cast lt_of_mul_lt_mul_right (show (↑(d+i*d:ℕ):ℝ)*V.speed < h*V.speed
      by linarith) s.le
  refine ⟨by omega,by omega,V.clearance xp.le ?_⟩
  have E : x/2 ≤ V.dist (↑h-↑(d+i*d:ℕ)) := by
    unfold dist
    rw [show ((h:ℤ)-↑(d+i*d:ℕ)).natAbs = h-(d+i*d) by omega,Nat.cast_sub D.le]
    linarith
  apply le_trans _ (exp_le_exp.mpr E)
  rw [show x/2 = x/4+x/4 by ring,exp_add]
  nlinarith [add_one_le_exp (x/4)]

end Tilt
end KiwiLean.S0009
