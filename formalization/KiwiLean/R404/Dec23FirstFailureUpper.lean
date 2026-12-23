import KiwiLean.R404.Dec23BulkRussoLower
import KiwiLean.R404.Dec23KestenExterior

/-! No product formula for the characteristic length and no separately
assumed finite first failure: integrate actual bulk pivotal probabilities.
One lower comparison for four specified arms is needed in addition to
DGLZ's critical lower order. The upper, not the lower, characteristic
length bound suffices for the exterior. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem upper_guard_from_landed {ε:ℝ} (raw:CriticalSingleHexLower) (land:LandedLowerComparison ε):
    ∃C:ℝ,0<C ∧ ∀ᶠ s:ℕ in atTop,∀p:Icc (0:ℝ) 1,p≠critical→NoEarlier ε p (4*s+1)→
      |(p:ℝ)-(critical:ℝ)| *(s:ℝ)^(3/4:ℝ)≤C:=by
  obtain ⟨a,ap,law⟩:=ordered_lower_of_single_hex_order raw
  obtain ⟨b,bp,dom⟩:=land
  refine ⟨1/(b*a),by positivity,?_⟩
  filter_upwards [law,dom,eventually_gt_atTop (0:ℕ)] with s A B sp
  intro p pc guard
  let δ:ℝ:=|(p:ℝ)-(critical:ℝ)|
  have d0:0≤δ:=abs_nonneg _
  have x0:0<(s:ℝ):=Nat.cast_pos.mpr sp
  have E:(s:ℝ)^(5/4:ℝ)*(s:ℝ)^(3/4:ℝ)=(s:ℝ)^2:=by
    rw [←Real.rpow_add x0,show (5/4:ℝ)+3/4=2 by norm_num,Real.rpow_two]
  have pay:=square_guard_pays_bulk sp B p pc guard
  apply (le_div_iff₀ (mul_pos bp ap)).mpr
  change δ*(s:ℝ)^(3/4:ℝ)*(b*a)≤1
  calc
    _ ≤ δ*(s:ℝ)^(3/4:ℝ)*(b*(weight critical alternatingFour 0 s*(s:ℝ)^(5/4:ℝ))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left A bp.le) (mul_nonneg d0 (Real.rpow_nonneg x0.le _))
    _ = δ*((s:ℝ)^(5/4:ℝ)*(s:ℝ)^(3/4:ℝ))*(b*weight critical alternatingFour 0 s):=by ring
    _ = δ*((s:ℝ)^2*(b*weight critical alternatingFour 0 s)):=by rw [E];ring
    _ ≤ 1:=pay

/-- All scales cannot stay below the characteristic length once the
deterministic reference radius is exceeded by a fixed constant. -/
theorem first_square_before_reference {ε C:ℝ} (Cp:0<C)
    (control:∀ᶠ s:ℕ in atTop,∀p:Icc (0:ℝ) 1,p≠critical→NoEarlier ε p (4*s+1)→
      |(p:ℝ)-(critical:ℝ)| *(s:ℝ)^(3/4:ℝ)≤C):
    ∃K:ℝ,0<K ∧ ∀p:Icc (0:ℝ) 1,p≠critical→
      ∃n:ℕ,below ε p n ∧ (n:ℝ)+1≤K*referenceRadius p:=by
  obtain ⟨S,above⟩:=eventually_atTop.mp control
  let H:ℝ:=(C+1)^(4/3:ℝ)
  have Hp:0<H:=Real.rpow_pos_of_pos (by linarith) _
  let M:ℝ:=H+(S:ℝ)+2
  have Mp:0<M:=by dsimp only [M];positivity
  refine ⟨4*M+1,by positivity,?_⟩
  intro p pc
  let δ:ℝ:=|(p:ℝ)-(critical:ℝ)|
  have dp:0<δ:=abs_pos.mpr (sub_ne_zero.mpr (fun z=>pc (Subtype.ext z)))
  let R:=referenceRadius p
  have R1:1≤R:=referenceRadius_ge_one p (fun h=>pc (Subtype.ext h))
  have Rp:0<R:=one_pos.trans_le R1
  let s:ℕ:=⌈H*R+(S:ℝ)⌉₊
  have ceil:H*R+(S:ℝ)≤s:=Nat.le_ceil _
  have sm:(s:ℝ)≤M*R:=by
    have top: (s:ℝ)<H*R+(S:ℝ)+1:=Nat.ceil_lt_add_one (by positivity)
    dsimp only [M]
    nlinarith only [top,R1,mul_le_mul_of_nonneg_left R1 (Nat.cast_nonneg S)]
  have ds:S≤s:=by exact_mod_cast (show (S:ℝ)≤s from (le_add_of_nonneg_left (mul_nonneg Hp.le Rp.le)).trans ceil)
  have Hpow:H^(3/4:ℝ)=C+1:=by
    dsimp only [H]
    rw [←Real.rpow_mul (by linarith:0≤C+1),show (4/3:ℝ)*(3/4)=1 by norm_num,Real.rpow_one]
  have Rpow:R^(3/4:ℝ)=δ⁻¹:=by
    change (δ^(-(4/3:ℝ)))^(3/4:ℝ)=δ⁻¹
    rw [←Real.rpow_mul dp.le,show (-(4/3):ℝ)*(3/4)=(-1) by norm_num,Real.rpow_neg_one]
  have cross:C<δ*(s:ℝ)^(3/4:ℝ):=by
    have base:H*R≤(s:ℝ):=(le_add_of_nonneg_right (Nat.cast_nonneg S)).trans ceil
    have pow:=Real.rpow_le_rpow (mul_nonneg Hp.le Rp.le) base (by norm_num:(0:ℝ)≤3/4)
    rw [Real.mul_rpow Hp.le Rp.le,Hpow,Rpow] at pow
    have qq:=mul_le_mul_of_nonneg_left pow dp.le
    have id:δ*((C+1)*δ⁻¹)=C+1:=by field_simp
    linarith only [qq,id]
  have ex:∃n:ℕ,n<4*s+1 ∧ below ε p n:=by
    by_contra bad
    exact cross.not_ge (above s ds p pc (fun n hn hf=>bad ⟨n,hn,hf⟩))
  obtain ⟨n,ns,failed⟩:=ex
  have ub:(n:ℝ)≤4*(s:ℝ):=by exact_mod_cast (show n≤4*s by omega)
  refine ⟨n,failed,?_⟩
  nlinarith only [ub,sm,R1]

theorem near_easy_from_landed_sides (raw:CriticalSingleHexLower) (rsw:HighMajorityRSW2)
    (land:∀ε:ℝ,0<ε→ε<1/2→LandedLowerComparison ε):NearEasySeed:=by
  obtain ⟨ε,ep,e1,aspect⟩:=failed_square_controls_easy rsw (show 0<exp (-1)/81 by positivity)
  obtain ⟨C,Cp,bill⟩:=upper_guard_from_landed raw (land ε ep e1)
  obtain ⟨K,Kp,run⟩:=first_square_before_reference Cp bill
  refine ⟨1,K,zero_lt_one,Kp,?_⟩
  intro p pc _
  obtain ⟨n,failed,upper⟩:=run p pc
  refine ⟨n,failed.1,upper,?_⟩
  rw [mul_comm (81:ℝ)]
  exact (le_div_iff₀ (by norm_num:(0:ℝ)<81)).mp (aspect (minority p) n failed.1 failed.2)

#print axioms upper_guard_from_landed
#print axioms first_square_before_reference
#print axioms near_easy_from_landed_sides
end KiwiLean.R404.Triangular.Nolin
end
