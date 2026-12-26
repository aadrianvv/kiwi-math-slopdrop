import KiwiLean.R033.ProfileConvolution
/-! Width-independent summable baseline at both ends of a finite Kac
window. It prices the own-order convolution as well as the opposite-order
terminal tail by one power of the nearest-end distance. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Filter Real Finset

def baselineLevel (p η:ℝ)(n i:ℕ):ℝ:=1/((i:ℝ)+1)^p+η^(n-1-i)
theorem reflected_gap {i j n:ℕ}(hi:i<n)(hj:j<n):
    shellGap (n-1-i) (n-1-j)=shellGap i j:=by unfold shellGap;omega

theorem dyadic_baseline_convolution {p ρ η:ℝ}(p0:0≤p)(h0:0<ρ)(h1:ρ<1)(e0:0<η)(e1:η<1):
    ∃A:ℝ,0≤A ∧ ∀n j:ℕ,j<n→
      ∑i∈range n,ρ^(shellGap i j)*baselineLevel p η n i≤A/(((min j (n-1-j):ℕ):ℝ)+1)^p:=by
  obtain ⟨C,c0,S⟩:=mesh_poly_convolution p0 h0 h1
  obtain ⟨B,b0,T⟩:=weighted_geometric_le_poly p0 e0 e1
  refine ⟨(1+B)*C,by positivity,?_⟩
  intro n j jn
  let den:=fun k:ℕ=>((k:ℝ)+1)^p
  have pos(k:ℕ):0<den k:=rpow_pos_of_pos (by positivity) _
  have small(d k:ℕ)(dk:d≤k):C/den k≤C/den d:=by
    apply div_le_div_of_nonneg_left c0 (pos d)
    exact rpow_le_rpow (by positivity) (add_le_add_left (Nat.cast_le.mpr dk) 1) p0
  let g:=fun i:ℕ=>ρ^(shellGap i (n-1-j))/den i
  have R:(∑i∈range n,ρ^(shellGap i j)*η^(n-1-i))≤B*(C/den (n-1-j)):=by
    calc _ ≤ ∑i∈range n,B*g (n-1-i):=by
              apply Finset.sum_le_sum
              intro i hi
              have le:=mul_le_mul_of_nonneg_left (T (n-1-i)) (pow_nonneg h0.le (shellGap i j))
              dsimp only [g,den]
              rw [reflected_gap (mem_range.mp hi) jn]
              exact le.trans_eq (by ring)
         _ = B*∑i∈range n,g i:=by rw [←Finset.mul_sum,Finset.sum_range_reflect]
         _ ≤ _:=mul_le_mul_of_nonneg_left (S n (n-1-j)) b0
  have P:(∑i∈range n,ρ^(shellGap i j)*baselineLevel p η n i)=
    (∑i∈range n,ρ^(shellGap i j)/den i)+(∑i∈range n,ρ^(shellGap i j)*η^(n-1-i)):=by
    simp only [baselineLevel,den,mul_add,Finset.sum_add_distrib,mul_one_div]
  rw [P]
  calc _ ≤ C/den j+B*(C/den (n-1-j)):=add_le_add (S n j) R
       _ ≤ C/den (min j (n-1-j))+B*(C/den (min j (n-1-j))):=
         add_le_add (small _ _ (min_le_left ..)) (mul_le_mul_of_nonneg_left (small _ _ (min_le_right ..)) b0)
       _ = _:=by dsimp only [den];ring

theorem dyadic_baseline_opposite {p η ρ:ℝ}(hp:1<p)(h0:0<ρ)(h1:ρ<1)(e0:0<η)(e1:η<1):
    ∃A:ℝ,0≤A ∧ ∀n j:ℕ,
       ρ^(n-1-j)*(∑i∈range n,baselineLevel p η n i)≤A/(((min j (n-1-j):ℕ):ℝ)+1)^p:=by
  obtain ⟨C,c⟩:=uniform_level_moments (a:=-p) (k:=1) (by norm_num) (by linarith) e0 e1
  obtain ⟨B,b0,T⟩:=weighted_geometric_le_poly (by linarith:0≤p) h0 h1
  have base(n:ℕ):(∑i∈range n,baselineLevel p η n i)≤C:=by
    simpa only [Real.rpow_one,baselineLevel,Real.rpow_neg (by positivity : 0≤((_ : ℕ):ℝ)+1),one_div] using c n
  have c0:0≤C:=by simpa using base 0
  refine ⟨B*C,mul_nonneg b0 c0,?_⟩
  intro n j
  have g:B/(((n-1-j:ℕ):ℝ)+1)^p≤B/(((min j (n-1-j):ℕ):ℝ)+1)^p:=by
    apply div_le_div_of_nonneg_left b0 (rpow_pos_of_pos (by positivity) _)
    exact rpow_le_rpow (by positivity) (add_le_add_left (Nat.cast_le.mpr (min_le_right ..)) 1) (by linarith)
  apply (mul_le_mul_of_nonneg_left (base n) (pow_nonneg h0.le _)).trans
  exact ((mul_le_mul_of_nonneg_right ((T (n-1-j)).trans g) c0).trans_eq (by ring))
#print axioms dyadic_baseline_convolution
#print axioms dyadic_baseline_opposite
end KiwiLean.R033
