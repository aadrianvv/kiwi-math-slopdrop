import KiwiLean.S0009.Stable

/-! Selection of the spatial width before the time mesh is fixed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

namespace Tilt

lemma width_choice {R A ε : ℝ} (ap : 0 < A) (ep : 0 < ε) (M : ℕ) :
    ∃ (δ : ℝ) (t j : ℕ), 0 < δ ∧
      2*R+2 ≤ t*δ ∧ 512*16^j*(δ*A)*(M+3:ℝ) ≤ 1 ∧
      exp (A^2)*(t*(↑(M+1:ℕ)*(64*exp (-6*j)))) < ε := by
  let C := (512*A*(M+3:ℝ))⁻¹
  have P : 0 < C := by unfold C;positivity
  let T := ⌈(2*R+2)/C⌉₊
  have E : 2*R+2 ≤ T*C := (div_le_iff₀ P).mp (Nat.le_ceil _)
  have D : 16*exp (-6) < 1 := by linarith [exp_six,exp_pos (-6)]
  have L := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) D).const_mul
    (exp (A^2)*(T*(↑(M+1:ℕ)*64)))
  rw [mul_zero] at L
  obtain ⟨j,h⟩ := (L.eventually (gt_mem_nhds ep)).exists
  refine ⟨C/16^j,T*16^j,j,by positivity,?_,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact E.trans_eq (by field_simp)
  · unfold C
    field_simp
    exact le_rfl
  · rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm (-6:ℝ),Real.exp_nat_mul]
    change exp (A^2)*(T*(↑(M+1:ℕ)*64))*(16*exp (-6))^j < ε at h
    rw [mul_pow] at h
    linarith

lemma width_cover {R δ : ℝ} {t n : ℕ} (p : 0 < n) (r : 0 ≤ R)
    (b : 2*R+2 ≤ t*δ) :
    2*⌈R*√n⌉₊ < t*(⌊δ*√n⌋₊+1) := by
  have H : 1 ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast p)
  have F := Nat.ceil_lt_add_one (show 0 ≤ R*√n by positivity)
  have G := Nat.lt_floor_add_one (δ*√n)
  have L : (2:ℝ)*⌈R*√n⌉₊ < t*(↑⌊δ*√n⌋₊+1:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right b (sqrt_nonneg (n:ℝ)),
      mul_le_mul_of_nonneg_left G.le (Nat.cast_nonneg (α := ℝ) t)]
  exact_mod_cast L

end Tilt

theorem Simple.stable {μ : Measure Path} [IsProbabilityMeasure μ] (S : Simple μ)
    {R A ε : ℝ} (r : 0 ≤ R) (ap : 0 < A) (ep : 0 < ε) (M : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, μ.real {w | ¬Stable n R A δ M w} < ε := by
  obtain ⟨δ,t,j,d,b,u,c⟩ := Tilt.width_choice (R := R) ap ep M
  refine ⟨δ,d,?_⟩
  filter_upwards [Tilt.at_scale ap,eventually_gt_atTop 0] with n q p
  obtain ⟨V,e,s⟩ := q
  let D := ⌊δ*√n⌋₊
  have H : (D:ℝ)*V.speed ≤ δ*A := by
    rw [←e]
    linarith [mul_le_mul_of_nonneg_right (Nat.floor_le
      (show 0 ≤ δ*√n by positivity)) V.speed_pos.le]
  have L : 512*16^j*(D*V.speed)*(M+3:ℝ) ≤ 1 := by
    apply le_trans _ u
    gcongr
  apply lt_of_le_of_lt _ c
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (V.cracks_cost n M ⌈R*√n⌉₊ D t j L) (exp_pos _).le)
  apply V.horizon_price S 0 n e s
  exact fun _ h _ l m => Classical.byContradiction fun q =>
    h (V.stable_off_cracks p e (Tilt.width_cover p r b) l m q)

end KiwiLean.S0009
