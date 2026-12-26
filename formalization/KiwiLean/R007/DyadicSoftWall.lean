import KiwiLean.R007.ReferenceDyadicExhaustion
import KiwiLean.R007.ReferenceShellEscape
/-! Remove a soft reference wall uniformly in the long horizon using the
priced moments on *larger* dyadic walls. The common factor Z may be the true
rare Gaussian hard survival or a product of two such masses. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real Filter
open scoped ENNReal

theorem dyadic_overWall_mono {Ω:Type*} (T η:ℝ) (U:ℝ→Ω→ℝ):
    Monotone (fun m:ℕ=>overWall T (2^m) η U):=by
  intro i j ij w hw t ht
  exact (hw t ht).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ij) (exp_pos _).le)

theorem dyadic_overWall_exhaust {Ω:Type*} (T:ℝ){η:ℝ}(hη:0≤η)(U:ℝ→Ω→ℝ)
    (hc:∀w,ContinuousOn (fun t=>U t w) (Icc 0 T)) (w:Ω):
    ∃m:ℕ,w∈overWall T (2^m) η U:=by
  obtain ⟨M,hm⟩:=isCompact_Icc.bddAbove_image (hc w)
  have grows:Tendsto (fun m:ℕ=>(2:ℝ)^m*exp (-η*T)) atTop atTop:=
    Tendsto.atTop_mul_const (exp_pos _) (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨m,hm'⟩:=(grows.eventually_ge_atTop M).exists
  refine ⟨m,?_⟩
  intro t ht
  have dep: endDepth T t≤T:=(endDepth_mem ht).2
  exact (hm (mem_image_of_mem _ ht)).trans (hm'.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [mul_nonneg hη (sub_nonneg.mpr dep)])) (by positivity)))

theorem dyadic_soft_wall_removal {Ω:Type*} [MeasurableSpace Ω] (ν:Measure Ω) [IsFiniteMeasure ν]
    {T η s K Z v:ℝ} (ht:1≤T)(hη:0<η)(hs:0≤s)(s1:s<1)(hK:0≤K)(hZ:0≤Z)
    (p:ℕ)(hv:0≤v)(v1:v<(2:ℝ)^p)
    (U V:ℝ→Ω→ℝ)(X:ℕ→Bool→Ω→ℝ)
    (cu:∀w,ContinuousOn (fun t=>U t w) (Icc 0 T))
    (me:∀m:ℕ,MeasurableSet (overWall T (2^m) η U))
    (err:∀j b,∀t∈Icc 0 T, ⌊endDepth T t⌋₊=j →
      t∈Icc (shellStart T j b) (shellStart T j b+1) →
      ∀w,U t w-V t w ≤ (exp (-η))^j*X j b w)
    (mom:∀m:ℕ,let μ:=ν.restrict (overWall T (2^(m+1)) η U)
      ∀j b, (0≤ᵐ[μ] X j b) ∧ Integrable (fun w=>X j b w^p) μ ∧
        (∫w,X j b w^p ∂μ)≤(K*Z*v^m)*s^j) (k:ℕ):
    ν.real ({w|∀t∈Icc 0 T,V t w≤0} \ overWall T (2^k) η U)
      ≤ (2*(K*Z)/(exp (-η))^p/(1-s))*(v/2^p)^k/(1-v/2^p):=by
  let A:=fun m:ℕ=>overWall T (2^m) η U
  let B: Set Ω:={w|∀t∈Icc 0 T,V t w≤0}
  have denom:0<(2:ℝ)^p:=by positivity
  have hden:0<1-s:=sub_pos.mpr s1
  apply geometric_height_exhaustion ν (dyadic_overWall_mono T η U)
    (fun w _=>dyadic_overWall_exhaust T hη.le U cu w)
    (by positivity) (div_nonneg hv denom.le) ((div_lt_one denom).mpr v1)
  intro m
  have e:=exit_shell_from_moments (ν.restrict (A (m+1))) ht (by positivity:(0:ℝ)<2^m) hη
    (by positivity:0≤K*Z*v^m) hs s1 U V X p
    (fun j b=>(mom m j b).1) (fun j b=>(mom m j b).2.1) (fun j b=>(mom m j b).2.2) err
  have sets:(B\A m) ∩ A (m+1) = ((B ∩ A (m+1))\A m):=by
    ext w; constructor
    · rintro ⟨⟨x,y⟩,z⟩;exact ⟨⟨x,z⟩,y⟩
    · rintro ⟨⟨x,z⟩,y⟩;exact ⟨⟨x,y⟩,z⟩
  change (ν.restrict (A (m+1))).real (B\A m) ≤ _ at e
  rw [measureReal_restrict_apply' (me (m+1)),sets] at e
  apply e.trans_eq
  have powers:((2:ℝ)^m)^p=((2:ℝ)^p)^m:=by rw [←pow_mul,←pow_mul,Nat.mul_comm m p]
  rw [mul_pow,powers,div_pow]
  simp only [div_eq_mul_inv,mul_inv]
  ring

#print axioms dyadic_overWall_exhaust
#print axioms dyadic_soft_wall_removal
end KiwiLean.R007.Gaussian
