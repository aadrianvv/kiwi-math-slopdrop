import KiwiLean.R404.Dec23TrimmedBandMoments
import KiwiLean.R404.Dec23CofinalMassBands

/-! The exact critical coefficient of the *point mass*, not only its exponent,
needs just ordinary finite-domain laws at arbitrarily close inner choices of
all four cutoffs (size, observed spatial radius). No atomless mass law,
root-conditioned scaling limit, or convergence of expectations is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology Classical BigOperators

def OrdinaryTrimmedApertures :Prop :=
  ∀h:ℕ,0<h→∃β A:ℝ,0<β ∧ β≤1/(8*(h:ℝ)) ∧ (h:ℝ)≤A ∧ ∃u v:ℕ→ℕ,∃ν:ProbabilityMeasure ℝ,
  (∀ᶠ n:ℕ in atTop,n≤u n ∧ u n≤v n ∧ v n≤2*n ∧ (((u n-n)+(2*n-v n):ℕ):ℝ)≤(n:ℝ)/(h:ℝ)) ∧
  Tendsto (fun n:ℕ=>trimmedAreaLaw critical 0 n ⌈A*volumeRadius n⌉₊ ⌊β*volumeRadius n⌋₊ (u n) (v n)) atTop (𝓝 ν)

theorem critical_leading_of_trimmed_ordinary_mass_bands {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (ordinary:OrdinaryTrimmedApertures):
    ∃ cV:ℝ,0<cV ∧ Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV) ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(96/91:ℝ)*fullVolumeMass critical n) atTop (𝓝 ((5/91:ℝ)*cV)):=by
  apply critical_leading_of_convergent_band hc disk
  obtain ⟨B,B0,budget⟩:=critical_clipped_mass_band_boundary hc disk
  apply critical_band_of_cofinal_marginal_tests (C:=B) hc disk
  intro h hp
  obtain ⟨β,A,βp,βsmall,Alow,u,v,ν,levels,hν⟩:=ordinary h hp
  obtain ⟨K,k,Kp,_kp,arms⟩:=critical_box_arms_from_disk_limit hc disk
  let t:=fun n:ℕ=>⌊β*volumeRadius n⌋₊
  let m:=fun n:ℕ=>⌈A*volumeRadius n⌉₊
  have win:=area_aperture_window hp βp βsmall Alow
  have arm (x:Site) (L:ℕ) (lp:0<L):(siteLaw critical).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent):=by
    rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius lp];exact (arms _ lp).2
  have mean:=trimmed_band_of_ordinary_law (p:=fun _=>critical) 0 m t u v Kp.le (half_pos βp) (win.mono
    (fun n H=>⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,fun x L lp _=>arm x L lp⟩)) hν
  refine ⟨β,A,βp,βsmall,Alow,_,_,mean,?_⟩
  filter_upwards [budget,levels,eventually_gt_atTop (0:ℕ)] with n cut ⟨nu,uv,vn,small⟩ np
  let S:=macroscopicSealedBand n (m n) (3*t n)
  let z:ℝ:=(n:ℝ)^(5/91:ℝ)
  let P: Set Config→ℝ:=(siteLaw critical).real
  have eq:dyadicFiniteVolumeBand n∩S=S:=inter_eq_right.mpr (fun _ hx=>hx.1.1)
  have NN:(0:ℝ)<n:=Nat.cast_pos.mpr np
  calc |apertureMass β A n - z*P (trimmedMacroMass n (m n) (t n) (u n) (v n))|
         = z*|P (dyadicFiniteVolumeBand n∩S)-P (innerMassBand (u n) (v n)∩S)|:=by
             rw [eq];change |z*P S-z*P _|=z*|_|;rw [←mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
       _ ≤ B*(((u n-n)+(2*n-v n):ℕ):ℝ)/(n:ℝ):=cut _ _ nu uv vn S
       _ ≤ B*((n:ℝ)/h)/n:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left small B0) NN.le
       _ = B/h:=by field_simp [NN.ne']

#print axioms critical_leading_of_trimmed_ordinary_mass_bands
end KiwiLean.R404.Triangular.RecordCross
end
