import KiwiLean.R007.ExactTemperatureUniformRatio
import Mathlib.Analysis.SpecificLimits.Basic
/-! An actual inverse-square-root temperature perturbation on any
physical Durfee side between two fixed multiples of the temperature.
The twelfth-root integer used to choose the finite marks is internal. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real Filter
open scoped Topology

def rootIndex (m:ℝ):ℕ:=⌊m^((12:ℝ)⁻¹)⌋₊

theorem rootIndex_tends : Tendsto rootIndex atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by norm_num:0<(12:ℝ)⁻¹))

theorem rootIndex_bounds {m:ℝ}(p:0<m)(high:1≤rootIndex m):
    (rootIndex m:ℝ)^12≤m ∧ m≤(2:ℝ)^12*(rootIndex m:ℝ)^12 ∧ (rootIndex m:ℝ)^6≤sqrt m:=by
  let z:=m^((12:ℝ)⁻¹)
  have E:z^12=m:=Real.rpow_inv_natCast_pow p.le (by decide : (12:ℕ)≠0)
  have Z:0≤z:=rpow_nonneg p.le _
  have f:(rootIndex m:ℝ)≤z:=Nat.floor_le Z
  have g:z < (rootIndex m:ℝ)+1:=Nat.lt_floor_add_one _
  have h:(1:ℝ)≤rootIndex m:=by exact_mod_cast high
  have l: (rootIndex m:ℝ)^12≤m:=(pow_le_pow_left₀ (Nat.cast_nonneg _) f 12).trans_eq E
  refine ⟨l,?_,?_⟩
  · calc m = z^12 := E.symm
         _ ≤ (2*(rootIndex m:ℝ))^12 := pow_le_pow_left₀ Z (by linarith) 12
         _ = _ := mul_pow ..
  · apply le_sqrt_of_sq_le
    calc _ = (rootIndex m:ℝ)^12 := by ring
         _ ≤ m := l

theorem clt_scale_temperature_ratio {ι:Type*} {l:Filter ι}
    (M a:ι→ℝ) (d:ι→ℕ)(p:∀i,0<M i)(pa:∀i,0<a i)(ht:Tendsto M l atTop)
    {A B c:ℝ}(pA:0≤A)(pB:0<B)(pc:0<c)
    (geometry:∀ᶠ i in l, 1/2≤a i ∧ a i≤2 ∧ c*M i≤d i ∧ (d i:ℝ)≤B*M i ∧
      |a i-1|≤A/sqrt (M i)):
    Tendsto (fun i=>signPrice (mul_pos (pa i) (p i)) (d i)/signPrice (p i) (d i)) l (𝓝 1):=by
  let R:=fun i=>rootIndex (M i)
  have rt:Tendsto R l atTop:=rootIndex_tends.comp ht
  let T:ℝ:=max B 1*2^12
  have tp:0<T:=by unfold T;positivity
  refine actual_ratio_at_scale M a d R p pa rt (B:=T) (c:=c) (b:=2*B) pA tp pc ?_
  filter_upwards [geometry, rt.eventually (eventually_ge_atTop 1)] with i hi ri
  rcases hi with ⟨a1,a2,dl,du,small⟩
  obtain ⟨v,w,s⟩:=rootIndex_bounds (p i) ri
  have rp:(0:ℝ)<(R i:ℝ):=by exact_mod_cast (show 0<R i by omega)
  have w':M i≤(2:ℝ)^12*(R i:ℝ)^12:=w
  have l₁: B≤max B 1:=le_max_left _ _
  have l₂: 1≤max B 1:=le_max_right _ _
  have b1:(d i:ℝ)/(M i)≤2*B:=((div_le_iff₀ (p i)).mpr du).trans (by linarith)
  have b2:(d i:ℝ)/(a i*M i)≤2*B:=by
    apply (div_le_iff₀ (mul_pos (pa i) (p i))).mpr
    have E:=mul_le_mul_of_nonneg_right a1 (mul_nonneg pB.le (p i).le)
    nlinarith only [du,E]
  have mu:M i≤T*(R i:ℝ)^12:=by
    unfold T
    calc _ ≤ (2:ℝ)^12*(R i:ℝ)^12:=w'
         _ ≤ _ :=by nlinarith only[mul_le_mul_of_nonneg_right l₂ (show 0≤(2:ℝ)^12*(R i:ℝ)^12 by positivity)]
  have ds:(d i:ℝ)≤T*(R i:ℝ)^12:=by
    unfold T
    calc _ ≤ B*M i:=du
         _ ≤ (max B 1)*((2:ℝ)^12*(R i:ℝ)^12):=mul_le_mul l₁ w' (p i).le (l₂.trans' (by norm_num))
         _ = _ :=by ring
  exact ⟨a1,a2,b1,b2,ds,(mul_le_mul_of_nonneg_left v pc.le).trans dl,mu,
    small.trans (div_le_div_of_nonneg_left pA (pow_pos rp _) s)⟩

#print axioms clt_scale_temperature_ratio
end KiwiLean.R007.BlockFourier.Temperature
