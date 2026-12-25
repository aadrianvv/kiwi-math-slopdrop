import KiwiLean.R007.ExactSixRealMarks
import KiwiLean.R007.ExactAreaGivenCutsCLT
import KiwiLean.R007.ExactPooledPhysicalCenter
/-! An exact bridge between the accepted one-pair Gibbs sign
orientation and its two centered low-wing marks after reflecting
the wings. Both area and terminal contrast are decomposed on the same
sample; no posterior independence is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set Temperature
open scoped ENNReal Topology
theorem true_centered_area_sum {M:ℝ}(p:0<M){d:ℕ}(v:ArrayPair d):
    normalizedArea M d v=centeredWingMark M p v.1+centeredWingMark M p v.2:=by
  rw [normalizedArea,physical_center_exact p,SideCLT.target_true M p]
  unfold centeredWingMark sizeOfArrays
  push_cast
  have E:chargeMean 1 (@rawRates d M p 0)=chargeMean 1 (fun i:Fin d=>geomSuccess (boltzTilt M p) i.val):=
    congrArg (chargeMean 1) (funext fun i:Fin d=>congrArg (geomSuccess (boltzTilt M p)) (Nat.zero_add i.val))
  rw[E];ring
theorem true_centered_area_diff {M:ℝ}(p:0<M){d:ℕ}(v:ArrayPair d):
    rdgap d v/(M*sqrt M)=centeredWingMark M p v.2-centeredWingMark M p v.1:=by
  rw [←true_low_contrast_coords M p]
  have Cc(x:Fin d→ℕ):cappedMass d x=arrayMass x:=by
    unfold cappedMass arrayMass; apply Finset.sum_congr rfl;intro i _
    rw [min_eq_right (by have q:=i.isLt;omega)]
  simp [rdgap,earlyEnd,Cc]
theorem sign_reflect_tolerance {d:ℕ}(dp:0<d)(v:ArrayPair d):
    v∈event d ↔ 0≤cutTolerance dp (contrastRow (Prod.swap v)):=by
  rw[accepted_iff,tolerance_ge_iff]
  simp [rdgap,contrast_cut]
theorem centered_wings_of_two_caps {M R X:ℝ}(p:0<M)(big:1≤M)(xp:0≤X){d:ℕ}(small:(d:ℝ)≤M)(v:ArrayPair d)
    (accepted:v∈event d)(ar:|normalizedArea M d v|≤R)(term:rdgap d v/(2*M)/sqrt ((d:ℝ)+1)≤X):
    |centeredWingMark M p v.1|≤R+4*X ∧ |centeredWingMark M p v.2|≤R+4*X:=by
  have mp:=sqrt_pos.mpr p;have dp:0<(d:ℝ)+1:=by positivity
  have e:sqrt ((d:ℝ)+1)≤2*sqrt M:=by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt dp.le,mul_pow,sq_sqrt p.le];linarith
  have t':rdgap d v≤X*sqrt ((d:ℝ)+1)*(2*M):=(div_le_iff₀ (by positivity)).mp ((div_le_iff₀ (sqrt_pos.mpr dp)).mp term)
  have fee:rdgap d v/(M*sqrt M)≤4*X:=by
    apply (div_le_iff₀ (mul_pos p mp)).mpr
    calc _≤X*sqrt ((d:ℝ)+1)*(2*M):=t'
         _≤X*(2*sqrt M)*(2*M):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e xp) (by positivity)
         _=4*X*(M*sqrt M):=by ring
  have dn:0≤rdgap d v/(M*sqrt M):=div_nonneg ((accepted_iff v).mp accepted d le_rfl) (mul_pos p mp).le
  rw [true_centered_area_diff p] at dn fee
  rw [true_centered_area_sum p] at ar
  obtain ⟨arneg,arpos⟩:=abs_le.mp ar
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith
#print axioms centered_wings_of_two_caps
end KiwiLean.R007.BlockFourier.MacroBridge
