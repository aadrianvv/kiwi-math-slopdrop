import KiwiLean.R033.TransferScales
import Mathlib.Analysis.SpecificLimits.Normed
/-! A genuinely uniform polynomial wall for the entire dyadic
configuration. Convolution on the discrete logarithmic mesh is uniform
in the truncation and the center, including either boundary. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Filter Real Finset

def shellGap (i j:ℕ):ℕ:=i-j+(j-i)
theorem kernel_summable {p ρ:ℝ}(_p0:0≤p)(h0:0<ρ)(h1:ρ<1):
    Summable (fun k:ℕ=>ρ^k*((k:ℝ)+1)^p):=by
  obtain ⟨m,hm⟩:=exists_nat_ge p
  let f:=fun k:ℕ=>(k:ℝ)^m*ρ^k
  have H:Summable f:=summable_pow_mul_geometric_of_norm_lt_one m (by simpa only [Real.norm_eq_abs,abs_of_nonneg h0.le] using h1)
  have S:Summable (fun k:ℕ=>ρ⁻¹*f (k+1)):=((_root_.summable_nat_add_iff (f:=f) 1).2 H).mul_left _
  apply Summable.of_nonneg_of_le (fun i=>by positivity) _ S
  intro i
  have bi:1≤(i:ℝ)+1:=by linarith only [Nat.cast_nonneg (α:=ℝ) i]
  have D:((i:ℝ)+1)^p≤((i:ℝ)+1)^m:=by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le bi hm
  have E:ρ^i*((i:ℝ)+1)^m=ρ⁻¹*f (i+1):=by
    dsimp only [f]
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
  exact (mul_le_mul_of_nonneg_left D (pow_nonneg h0.le _)).trans_eq E

theorem finite_gap_sum {f:ℕ→ℝ}(f0:∀k,0≤f k)(S:Summable f)(n j:ℕ):
    (∑i∈range n,f (shellGap i j))≤2*∑'k:ℕ,f k:=by
  classical
  let A:=(range n).filter (fun i=>i≤j)
  let B:=(range n).filter (fun i=>¬i≤j)
  have D(s:Finset ℕ)(inj:Set.InjOn (fun i=>shellGap i j) (s:Set ℕ)):
      (∑i∈s,f (shellGap i j))≤∑'k:ℕ,f k:=by
    rw [←Finset.sum_image (f:=f) inj]
    exact S.sum_le_tsum _ (fun k _=>f0 k)
  have L:Set.InjOn (fun i=>shellGap i j) (A:Set ℕ):=by
    intro x hx y hy g
    have X:x≤j:=(mem_filter.mp hx).2
    have Y:y≤j:=(mem_filter.mp hy).2
    dsimp only [shellGap] at g;omega
  have R:Set.InjOn (fun i=>shellGap i j) (B:Set ℕ):=by
    intro x hx y hy g
    have X:¬x≤j:=(mem_filter.mp hx).2
    have Y:¬y≤j:=(mem_filter.mp hy).2
    dsimp only [shellGap] at g;omega
  rw [←Finset.sum_filter_add_sum_filter_not (range n) (fun i=>i≤j) (fun i=>f (shellGap i j))]
  linarith only [D A L,D B R]

theorem mesh_poly_convolution {p ρ:ℝ}(p0:0≤p)(h0:0<ρ)(h1:ρ<1):
    ∃C:ℝ,0≤C ∧ ∀n j:ℕ,
    (∑i∈range n,ρ^(shellGap i j)/((i:ℝ)+1)^p)≤C/((j:ℝ)+1)^p:=by
  let f:=fun k:ℕ=>ρ^k*((k:ℝ)+1)^p
  have f0(k:ℕ):0≤f k:=by dsimp only [f];positivity
  have S:Summable f:=kernel_summable p0 h0 h1
  refine ⟨2*∑'k:ℕ,f k,mul_nonneg (by norm_num) (tsum_nonneg f0),?_⟩
  intro n j
  have B(i:ℕ):ρ^(shellGap i j)/((i:ℝ)+1)^p≤f (shellGap i j)/((j:ℝ)+1)^p:=by
    have d : j ≤ i+shellGap i j:=by dsimp only [shellGap];omega
    have m:(j:ℝ)≤(i:ℝ)+(shellGap i j:ℝ):=by exact_mod_cast d
    have P:(j:ℝ)+1≤((i:ℝ)+1)*((shellGap i j:ℝ)+1):=by
      nlinarith only [m,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (Nat.cast_nonneg (α:=ℝ) (shellGap i j))]
    have Q:=Real.rpow_le_rpow (by positivity:0≤(j:ℝ)+1) P p0
    rw [Real.mul_rpow (by positivity) (by positivity)] at Q
    apply (div_le_div_iff₀ (rpow_pos_of_pos (by positivity) _) (rpow_pos_of_pos (by positivity) _)).mpr
    calc _ ≤ ρ^(shellGap i j)*(((i:ℝ)+1)^p*((shellGap i j:ℝ)+1)^p):=
               mul_le_mul_of_nonneg_left Q (pow_nonneg h0.le _)
         _ = _:=by dsimp only [f];ring
  apply (Finset.sum_le_sum (fun i _=>B i)).trans
  rw [←Finset.sum_div]
  exact div_le_div_of_nonneg_right (finite_gap_sum f0 S n j) (rpow_nonneg (by positivity) _)

theorem weighted_geometric_le_poly {p η:ℝ}(p0:0≤p)(a:0<η)(b:η<1):
    ∃C:ℝ,0≤C ∧ ∀k:ℕ,η^k≤C/((k:ℝ)+1)^p:=by
  let f:=fun k:ℕ=>η^k*((k:ℝ)+1)^p
  have f0(k:ℕ):0≤f k:=by dsimp only [f];positivity
  have H:Summable f:=kernel_summable p0 a b
  refine ⟨∑'k:ℕ,f k,tsum_nonneg f0,?_⟩
  intro k
  apply (le_div_iff₀ (rpow_pos_of_pos (by positivity) _)).mpr
  exact (Finset.single_le_sum (s:={k}) (f:=f) (fun i _=>f0 i) (by simp)).trans (H.sum_le_tsum _ (fun i _=>f0 i))
#print axioms mesh_poly_convolution
end KiwiLean.R033
