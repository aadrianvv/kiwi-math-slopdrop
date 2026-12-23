import KiwiLean.R404.Dec23CofinalMetric
import KiwiLean.R404.Dec23NonmicroscopicBand
/-! Genuine physical error of truncating the critical volume band between
two macroscopic radii. Its estimate is independent of every continuum
state and of the choice of continuity levels within the cofinal aperture. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology Classical BigOperators

def volumeRadius (n:ℕ):ℝ:=(n:ℝ)^(1/volumeExponent)
def massInnerIndex (h n:ℕ):ℕ:=⌊volumeRadius n/(8*(h:ℝ))⌋₊
def massOuterIndex (h n:ℕ):ℕ:=⌈(h:ℝ)*volumeRadius n⌉₊

def criticalBandMass (n:ℕ):ℝ:=(n:ℝ)^(5/91:ℝ)*(siteLaw critical).real (dyadicFiniteVolumeBand n)
def apertureMass (β A:ℝ) (n:ℕ):ℝ:=(n:ℝ)^(5/91:ℝ)*(siteLaw critical).real (macroscopicSealedBand n
  ⌈A*volumeRadius n⌉₊ (3*⌊β*volumeRadius n⌋₊))

theorem area_aperture_window {h:ℕ} (hp:0<h) {β A:ℝ} (βp:0<β) (βsmall:β≤1/(8*(h:ℝ))) (Alow:(h:ℝ)≤A):
    let t:=fun n:ℕ=>⌊β*volumeRadius n⌋₊
    let m:=fun n:ℕ=>⌈A*volumeRadius n⌉₊
    ∀ᶠ n:ℕ in atTop,0<m n ∧ 0<t n ∧ 3*t n≤m n ∧ (β/2)*volumeRadius n≤(t n:ℝ) ∧ ((3*t n:ℕ):ℝ)≤(1/(h:ℝ))*volumeRadius n:=by
  intro t m
  have hr:0<(h:ℝ):=Nat.cast_pos.mpr hp
  have h1:1≤(h:ℝ):=by exact_mod_cast hp
  have Ap:0<A:=hr.trans_le Alow
  let b:=β/2
  have inf:Tendsto volumeRadius atTop atTop:=(tendsto_rpow_atTop (by norm_num [volumeExponent]:(0:ℝ)<1/volumeExponent)).comp tendsto_natCast_atTop_atTop
  filter_upwards [inf.eventually_ge_atTop (2/β),eventually_gt_atTop (0:ℕ)] with n rlow np
  have rp:0<volumeRadius n:=Real.rpow_pos_of_pos (Nat.cast_pos.mpr np) _
  have x0:0<β*volumeRadius n:=mul_pos βp rp
  have x2:2≤β*volumeRadius n:=by simpa only [mul_comm] using (div_le_iff₀ βp).mp rlow
  have tlo:β*volumeRadius n<(t n:ℝ)+1:=Nat.lt_floor_add_one _
  have thi:(t n:ℝ)≤β*volumeRadius n:=Nat.floor_le x0.le
  have ml:A*volumeRadius n≤(m n:ℝ):=Nat.le_ceil _
  have mpos:0<m n:=by exact_mod_cast (mul_pos Ap rp).trans_le ml
  have tpos:0<t n:=by exact_mod_cast (show (0:ℝ)<(t n:ℝ) by linarith only [x2,tlo])
  have cost:((3*t n:ℕ):ℝ)≤(1/(h:ℝ))*volumeRadius n:=by
    push_cast
    calc _ ≤ (3*β)*volumeRadius n:=by linarith only [thi]
         _ ≤ _:=by
           apply mul_le_mul_of_nonneg_right _ rp.le
           calc 3*β≤3*(1/(8*(h:ℝ))):=by linarith only [βsmall]
                _ ≤ _:=by field_simp [hr.ne'];norm_num
  have cap:3*t n≤m n:=by
    have hI:(1/(h:ℝ))≤h:=((div_le_one hr).mpr h1).trans h1
    exact_mod_cast cost.trans ((mul_le_mul_of_nonneg_right (hI.trans Alow) rp.le).trans ml)
  have low:b*volumeRadius n≤(t n:ℝ):=by
    have Eq:b*volumeRadius n=(β*volumeRadius n)/2:=by dsimp only [b];ring
    rw [Eq];linarith only [tlo,x2]
  exact ⟨mpos,tpos,cap,low,cost⟩

theorem critical_aperture_price {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃ err:ℕ→ℝ,Tendsto err atTop (𝓝 0) ∧ ∀h:ℕ,0<h→∀β A:ℝ,0<β→β≤1/(8*(h:ℝ))→(h:ℝ)≤A→
      ∀ᶠ n:ℕ in atTop,|criticalBandMass n-apertureMass β A n|≤err h:=by
  obtain ⟨K',K'p,big⟩:=critical_sealed_band_cutoff_from_disk hc disk
  obtain ⟨B,B0,tiny⟩:=critical_microscopic_band_power hc disk (J:=1) (by decide)
  let e:=volumeExponent-armExponent
  have ep:0<e:=by norm_num [e,volumeExponent,armExponent]
  let err:=fun h:ℕ=>K'*(h:ℝ)^(-armExponent)+B*(h:ℝ)^(-e)
  have zero:Tendsto err atTop (𝓝 0):=by
    simpa only [err,mul_zero,add_zero] using (((tendsto_rpow_neg_atTop (by norm_num [armExponent]:0<armExponent)).comp tendsto_natCast_atTop_atTop).const_mul K').add (((tendsto_rpow_neg_atTop ep).comp tendsto_natCast_atTop_atTop).const_mul B)
  refine ⟨err,zero,?_⟩
  intro h hp β A βp βsmall Alow
  have hr:0<(h:ℝ):=Nat.cast_pos.mpr hp
  have Ap:0<A:=hr.trans_le Alow
  let t:=fun n:ℕ=>⌊β*volumeRadius n⌋₊
  let m:=fun n:ℕ=>⌈A*volumeRadius n⌉₊
  have window:=area_aperture_window hp βp βsmall Alow
  filter_upwards [window,eventually_gt_atTop (0:ℕ)] with n ⟨_mp,tp,_cover,_,cost⟩ np
  let z:ℝ:=(n:ℝ)^(5/91:ℝ)
  let P: Set Config→ℝ:=(siteLaw critical).real
  let D:=dyadicFiniteVolumeBand n
  let S:=sealedDyadicMassBand n (m n)
  let Y:=macroscopicSealedBand n (m n) (3*t n)
  let U:=D∩(fullPlaneArm 0 (3*t n))ᶜ
  have zz:0≤z:=Real.rpow_nonneg (Nat.cast_nonneg _) _
  have sub:S⊆Y∪U:=by
    intro ω hw
    by_cases sm:ω∈fullPlaneArm 0 (3*t n)
    · exact Or.inl ⟨hw,sm⟩
    · exact Or.inr ⟨hw.1,sm⟩
  have price:P S-P Y≤P U:=sub_le_iff_le_add'.mpr ((measureReal_mono sub (measure_ne_top _ _)).trans (measureReal_union_le ..))
  have sub':Y⊆D:=fun _ hA=>hA.1.1
  have sg:0≤P D-P Y:=sub_nonneg.mpr (measureReal_mono sub' (measure_ne_top _ _))
  have sg':0≤P D-P S:=sub_nonneg.mpr (measureReal_mono inter_subset_left (measure_ne_top _ _))
  have large:z*(P D-P S)≤K'*(h:ℝ)^(-armExponent):=by
    have e:z*(P D-P S)≤K'*A^(-armExponent):=by simpa only [abs_of_nonneg sg'] using big Ap np
    exact e.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr Alow (by norm_num [armExponent])) K'p.le)
  have small:z*P U≤B*(h:ℝ)^(-e):=by
    have H:=tiny (one_div_pos.mpr hr) np (show 0<3*t n by omega) cost
    simpa only [Nat.cast_one,mul_one,one_div,Real.inv_rpow hr.le,←Real.rpow_neg hr.le] using H
  change |z*P D-z*P Y|≤_
  rw [←mul_sub,abs_of_nonneg (mul_nonneg zz sg)]
  calc _ = z*(P D-P S)+z*(P S-P Y):=by ring
       _ ≤ _:=add_le_add large ((mul_le_mul_of_nonneg_left price zz).trans small)


/-- Abstract the *detector*, not the volume law. The physical radius-error
function is already provided by the lattice one-arm and moment theorems. -/
theorem critical_band_of_cofinal_marginal_tests {c C:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (near:∀ h:ℕ,0<h→∃ β A:ℝ,0<β ∧ β≤1/(8*(h:ℝ)) ∧ (h:ℝ)≤A ∧
       ∃f:ℕ→ℝ,∃L:ℝ,Tendsto f atTop (𝓝 L) ∧ ∀ᶠ n:ℕ in atTop,|apertureMass β A n-f n|≤C/(h:ℝ)):
    ∃ a:ℝ,Tendsto criticalBandMass atTop (𝓝 a):=by
  obtain ⟨err,zero,bound⟩:=critical_aperture_price hc disk
  have z:Tendsto (fun h:ℕ=>err h+C/(h:ℝ)) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using zero.add ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C)
  apply scalar_limit_of_cofinal_approximations _ _ z
  intro h hp
  obtain ⟨β,A,bp,lo,hi,f,L,conv,small⟩:=near h hp
  refine ⟨f,L,conv,?_⟩
  filter_upwards [bound h hp β A bp lo hi,small] with n a b
  exact (abs_sub_le (criticalBandMass n) (apertureMass β A n) (f n)).trans (add_le_add a b)

#print axioms area_aperture_window
#print axioms critical_aperture_price
#print axioms critical_band_of_cofinal_marginal_tests
end KiwiLean.R404.Triangular.RecordCross
end
