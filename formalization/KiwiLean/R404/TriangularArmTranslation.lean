import KiwiLean.R404.TriangularArmCoreBounds

/-! R404: translation invariance of the actual independent triangular
site law. The ordinary one-arm inputs for the reservoir moments can
be given at the origin and only up to the relevant scale. -/

noncomputable section

open Set Relation MeasureTheory ProbabilityTheory
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

def shiftConfig (z : Site) (ω : Config) : Config := fun x => ω (z+x)

theorem measurePreserving_shiftConfig (p : Set.Icc (0 : ℝ) 1) (z : Site) :
    MeasurePreserving (shiftConfig z) (siteLaw p) (siteLaw p) := by
  refine ⟨Measurable.of_eval fun x => measurable_pi_apply (z+x),?_⟩
  let e := (Equiv.addLeft z).symm
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Site => Bool) e : Config → Config) =
      shiftConfig z := by
    funext ω x
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site => Bool) e ω (e.symm x)
    rw [e.apply_symm_apply] at h
    exact h
  rw [← he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : Site => bernoulliMeasure true false p) e

theorem adjacent_add_left_iff (z x y : Site) : adjacent (z+x) (z+y) ↔ adjacent x y := by
  have h₁ : (z.1+y.1)-(z.1+x.1) = y.1-x.1 := by ring
  have h₂ : (z.2+y.2)-(z.2+x.2) = y.2-x.2 := by ring
  have h₃ : (z.1+y.1)+(z.2+y.2) = (z.1+x.1)+(z.2+x.2) ↔
      y.1+y.2 = x.1+x.2 := by omega
  change ((|(z.1+y.1)-(z.1+x.1)| = 1 ∧ z.2+y.2 = z.2+x.2) ∨
    (z.1+y.1 = z.1+x.1 ∧ |(z.2+y.2)-(z.2+x.2)| = 1) ∨
    ((z.1+y.1)+(z.2+y.2) = (z.1+x.1)+(z.2+x.2) ∧ |(z.1+y.1)-(z.1+x.1)| = 1)) ↔ adjacent x y
  simp only [h₁,h₂,h₃,add_left_cancel_iff,adjacent]

theorem latticeDist_add_left (z x y : Site) : latticeDist (z+x) (z+y) = latticeDist x y :=
  congrArg siteRadius (by abel : (z+y)-(z+x) = y-x)

theorem Walk.add_left {U V : Set Site} {x y : Site} (h : Walk U x y) (z : Site)
    (hUV : ∀ u ∈ U, z+u ∈ V) : Walk V (z+x) (z+y) := by
  refine ⟨hUV x h.1,?_⟩
  exact ReflTransGen.lift (fun u => z+u)
    (fun a b he => ⟨(adjacent_add_left_iff z a b).mpr he.1,hUV b he.2⟩) x y h.2

theorem fullPlaneArm_eq_preimage_shift (z : Site) (L : ℕ) :
    fullPlaneArm z L = shiftConfig z ⁻¹' fullPlaneArm 0 L := by
  ext ω
  constructor
  · rintro ⟨y,hy,hw⟩
    refine ⟨-z+y,?_ ,?_⟩
    · simpa only [neg_add_cancel, latticeDist_add_left] using
        (show L ≤ latticeDist (-z+z) (-z+y) by rwa [latticeDist_add_left])
    · have h := hw.add_left (-z) (V := openSites (shiftConfig z ω)) (fun u hu => by
        change ω (z+(-z+u)) = true
        simpa only [← add_assoc,add_neg_cancel,zero_add] using (show ω u = true from hu))
      simpa only [neg_add_cancel] using h
  · rintro ⟨y,hy,hw⟩
    refine ⟨z+y,by simpa only [add_zero,latticeDist_add_left] using
        (show L ≤ latticeDist (z+0) (z+y) by rwa [latticeDist_add_left]),?_⟩
    simpa only [add_zero] using hw.add_left z (V := openSites ω) (fun _ hu => hu)

theorem fullPlaneArm_measureReal_eq_origin (p : Set.Icc (0 : ℝ) 1) (z : Site) (L : ℕ) :
    (siteLaw p).real (fullPlaneArm z L) = (siteLaw p).real (fullPlaneArm 0 L) := by
  rw [fullPlaneArm_eq_preimage_shift, ← map_measureReal_apply
    (measurePreserving_shiftConfig p z).measurable (measurableSet_fullPlaneArm 0 L),
    (measurePreserving_shiftConfig p z).map_eq]

theorem origin_fullPlaneArm_eq_radius {L : ℕ} (hL : 0 < L) :
    fullPlaneArm 0 L = {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} := by
  ext ω
  rw [fullPlaneArm_iff_localized]
  change _ ↔ (L : ℝ≥0∞) ≤ clusterRadius ω
  rw [le_clusterRadius_iff_hitsLayer hL]
  simp only [HitsLayer,boxAround,latticeDist,sub_zero]

#print axioms measurePreserving_shiftConfig
#print axioms fullPlaneArm_measureReal_eq_origin
#print axioms origin_fullPlaneArm_eq_radius

end KiwiLean.R404.Triangular
