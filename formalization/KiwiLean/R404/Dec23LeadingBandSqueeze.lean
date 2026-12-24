import KiwiLean.R404.Dec23UniformLocalUpperCore
import KiwiLean.R404.Dec23PhysicalMassBands

/-! For the ranked leading profile only the first lattice-difference
bound is needed to read a point mass from arbitrarily thin *macroscopic*
volume bands. Both endpoints may be moved independently; the estimator is
the genuine unmarked finite-cluster probability and never sees the atom
at infinity, even above criticality. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory
open KiwiLean.R398.Arm
open scoped ENNReal Topology Classical BigOperators

/-- Captures literal lattice scale x via the growing size n. -/
def leadingArgument (n:ℕ) (p:Icc (0:ℝ) 1):ℝ:=((p:ℝ)-1/2)*(n:ℝ)^(36/91:ℝ)
def leadingAtom (n:ℕ) (p:Icc (0:ℝ) 1):ℝ:=(n:ℝ)^(96/91:ℝ)*fullVolumeMass p n
def leadingBand (n i len:ℕ) (p:Icc (0:ℝ) 1):ℝ:=
  (n:ℝ)^(96/91:ℝ)*(siteLaw p).real (volumeCardinalInterval (n+i) len)/(len:ℝ)

theorem leading_band_linear_error (q:ℕ→ℝ) {M C B:ℝ} (mp:0<M) (B0:0≤B)
    (n i len:ℕ) (hl:0<len) (der:∀k:ℕ,n≤k→|scaled M C 1 q k|≤B):
    |(∑ k∈range len,scaled M C 0 q (n+i+k))/(len:ℝ)-scaled M C 0 q n|
      ≤B*((i+len:ℕ):ℝ)/M:=by
  let f:=scaled M C 0 q
  let E:=B*((i+len:ℕ):ℝ)/M
  have lp:0<(len:ℝ):=Nat.cast_pos.mpr hl
  have bound (k:ℕ) (hk:k∈range len):|f (n+i+k)-f n|≤E:=by
    obtain kk:=mem_range.mp hk
    have H:=scaled_grid_lipschitz mp 0 n (i+k) q (fun j _=>der _ (Nat.le_add_right n j))
    rw [←Nat.add_assoc] at H
    have ik : i+k ≤ i+len := Nat.add_le_add_left kk.le i
    exact H.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ik) B0) mp.le)
  have eq:(∑k∈range len,f (n+i+k))/(len:ℝ)-f n = (∑k∈range len,(f (n+i+k)-f n))/(len:ℝ):=by
    rw [sum_sub_distrib];simp only [sum_const,card_range,nsmul_eq_mul];field_simp [lp.ne']
  change |(∑k∈range len,f (n+i+k))/(len:ℝ)-f n|≤E
  rw [eq,abs_div,abs_of_pos lp,div_le_iff₀ lp]
  calc _ ≤ ∑k∈range len,|f (n+i+k)-f n|:=abs_sum_le_sum_abs ..
       _ ≤ ∑_k∈range len,E:=sum_le_sum bound
       _ = _:=by simp [mul_comm]

/-- At every bias in a fixed compact scaled parameter set, independently
of the placement or width of the finite band. No derivative limit, density
of a continuum measure, or assumption about a limiting F appears. -/
theorem leading_band_error_uniform {Λ:ℝ} (upper:UniformLocalUpper Λ 1 1):
    ∃ B:ℝ,0≤B ∧ ∀ᶠ n:ℕ in atTop,∀p:Icc (0:ℝ) 1, |leadingArgument n p|≤Λ →
      ∀i len:ℕ,0<len → |leadingBand n i len p-leadingAtom n p|≤B*((i+len:ℕ):ℝ)/(n:ℝ):=by
  obtain ⟨B,hB,upper⟩:=upper
  let R:=fun n:ℕ=>(n:ℝ)^(1/volumeExponent)
  have inf:Tendsto R atTop atTop:=(tendsto_rpow_atTop (by norm_num [volumeExponent]:(0:ℝ)<1/volumeExponent)).comp tendsto_natCast_atTop_atTop
  refine ⟨B,hB,?_⟩
  filter_upwards [inf.eventually upper,eventually_gt_atTop (0:ℕ)] with n U np p tilt i len lp
  have nn:0<(n:ℝ):=Nat.cast_pos.mpr np
  have nr:R n^volumeExponent=(n:ℝ):=by
    dsimp only [R];rw [←Real.rpow_mul nn.le,div_mul_cancel₀ _ (by norm_num [volumeExponent]),Real.rpow_one]
  have budget:|(p:ℝ)-(critical:ℝ)|≤Λ*R n^(-(3/4:ℝ)):=by
    dsimp only [leadingArgument] at tilt
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg nn.le _)] at tilt
    change |(p:ℝ)-1/2|≤_
    rw [show R n^(-(3/4:ℝ))=(n:ℝ)^(-(36/91:ℝ)) by dsimp only [R];rw [←Real.rpow_mul nn.le];norm_num [volumeExponent]]
    rw [Real.rpow_neg nn.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos nn _)]
    exact tilt
  have H:=U p budget
  rw [nr,mul_one,Nat.floor_natCast] at H
  let z:ℝ:=(n:ℝ)^(5/91:ℝ)
  let q:=fullVolumeMass p
  have e0:z*(n:ℝ)=(n:ℝ)^(96/91:ℝ):=by dsimp only [z];rw [←Real.rpow_add_one nn.ne'];norm_num
  have e1:R n^(armExponent+volumeExponent*(1+((1:ℕ):ℝ)))=z*(n:ℝ)^2:=by
    dsimp only [z,R];rw [←Real.rpow_mul nn.le,←Real.rpow_natCast,←Real.rpow_add nn]
    norm_num [armExponent,volumeExponent]
  have der (k:ℕ) (nk:n≤k):|scaled (n:ℝ) z 1 q k|≤B:=by
    rw [scaled,abs_mul,abs_of_nonneg (mul_nonneg (Real.rpow_nonneg nn.le _) (sq_nonneg _))]
    exact e1 ▸ H k nk
  have G:=leading_band_linear_error q nn hB n i len lp der
  have eq (k:ℕ):scaled (n:ℝ) z 0 q k=(n:ℝ)^(96/91:ℝ)*q k:=by simp only [scaled,Nat.zero_add,pow_one,e0,diff]
  simpa only [leadingBand,leadingAtom,eq,exact_cardinal_interval_sum,q,mul_sum] using G

#print axioms leading_band_linear_error
#print axioms leading_band_error_uniform
end KiwiLean.R404.Triangular.RecordCross
end
