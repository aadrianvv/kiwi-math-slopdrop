import KiwiLean.R404.Dec24GPSPairedProbes
import KiwiLean.R404.Dec24GPSSeparatedBoxPrices
import KiwiLean.R404.Dec24GPSUniformOneArm

/-! No auxiliary continuum reference coefficient is needed: the
conditional particle weight can be replaced by its *actual* marginal
divided by the observed block-hit probability, with a geometrically
vanishing cost. This is a true original-sample mean bound. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation.AreaProbe
open Set Filter Real Metric MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R404.Triangular.RecordCross
open scoped ENNReal Topology

variable {c p :ℝ} {U:Set Site}

theorem marginal_reference (P:AreaProbe c U) (rs:AttachmentRSW p) (search:AnnularSearchRSW c)
    (env:AnnularExteriorGeometry) :
    |(siteLaw critical).real P.particle - P.weight*(siteLaw critical).real P.boxHit| ≤
      (circuitFailureFactor p c)^P.m*P.arm*(siteLaw critical).real P.boxHit := by
  let V:=translatedRegion P.center U
  have sm : boxAround (0:Site) (P.b*1024^P.m) ⊆ V := fun x hx=>P.mainRoom
    ((show latticeDist 0 x≤P.b*1024^P.m from hx).trans
      (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ 4 (by decide))))
  have h:=remote_site_reference_domain rs search env P.scale_pos P.bmin P.target P.close
    P.dom P.refDom sm P.refRoom Set.univ
  simp only [Set.preimage_univ,Set.inter_univ] at h
  have x : P.particle=shiftConfig P.center ⁻¹' occupiedSites V {P.offset}:=spatial_wired_occupied _ _ _
  have y : P.boxHit=shiftConfig P.center ⁻¹' reach V (100*P.scale):=spatial_wired_coarse _ _ _
  rw [x,y,(measurePreserving_shiftConfig critical _).measureReal_preimage
    (occupiedSites_measurable P.dom.1 {P.offset}).nullMeasurableSet,
    (measurePreserving_shiftConfig critical _).measureReal_preimage (reach_measurable P.dom.1 _).nullMeasurableSet]
  exact h

theorem actual_coarse_pos (P:AreaProbe c U) : 0<(siteLaw critical).real P.boxHit := by
  rw [show P.boxHit=shiftConfig P.center ⁻¹' reach (translatedRegion P.center U) (100*P.scale)
    from spatial_wired_coarse _ _ _,(measurePreserving_shiftConfig critical _).measureReal_preimage
      (reach_measurable P.dom.1 _).nullMeasurableSet]
  exact reach_pos P.dom (by linarith only [P.scale_pos])

theorem true_marginal_weight (P:AreaProbe c U) (rs:AttachmentRSW p) (search:AnnularSearchRSW c)
    (env:AnnularExteriorGeometry) :
    |(siteLaw critical).real P.particle/(siteLaw critical).real P.boxHit - P.weight| ≤
      (circuitFailureFactor p c)^P.m*P.arm := by
  have sp:=P.actual_coarse_pos
  rw [div_sub' sp.ne',abs_div,abs_of_pos sp]
  apply (div_le_iff₀ sp).mpr
  rw [mul_comm ((siteLaw critical).real P.boxHit) P.weight]
  exact P.marginal_reference rs search env

theorem arm_coarse_product {d0:ℝ} (pos:0<d0)
    (sharp:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 d0)) (rs:AttachmentRSW p) :
    ∃C:ℝ,0<C ∧ ∀ {U:Set Site} (P:AreaProbe c U) {d:ℝ},1604*P.scale≤d →
      disk d⊆translatedRegion P.center U →
      P.arm*(siteLaw critical).real P.boxHit≤C*diskProb (d-1) := by
  obtain ⟨K,kp,h⟩:=same_scale_arm_ratio (by norm_num [armExponent]:0≤armExponent) pos sharp
  have pp:0<p^3:=pow_pos rs.pos _
  refine ⟨K/(p^3),div_pos kp pp,?_⟩
  intro U P d room inside
  let V:=translatedRegion P.center U
  have keep : reach V (100*P.scale)⊆reach (disk d) (100*P.scale) := by
    rintro w ⟨z,wire,near⟩;exact ⟨z,wire_antitone_sites inside w wire,near⟩
  have m: (siteLaw critical).real P.boxHit≤(siteLaw critical).real (reach (disk d) (100*P.scale)) := by
    rw [show P.boxHit=shiftConfig P.center ⁻¹' reach V (100*P.scale) from spatial_wired_coarse _ _ _,
      (measurePreserving_shiftConfig critical _).measureReal_preimage (reach_measurable P.dom.1 _).nullMeasurableSet]
    exact measureReal_mono keep
  have up : P.arm*(siteLaw critical).real P.boxHit≤(K*diskProb (50*P.scale))*(siteLaw critical).real (reach (disk d) (100*P.scale)) :=
    mul_le_mul (h P.scale_pos) m measureReal_nonneg (mul_nonneg kp.le measureReal_nonneg)
  have cut:=local_coarse_arm_price rs P.scale_pos room
  apply up.trans
  calc _ = (K/p^3)*((siteLaw critical).real (reach (disk d) (100*P.scale))*(p^3*diskProb (50*P.scale))) :=by
          field_simp [rs.pos.ne']
       _ ≤ _ :=mul_le_mul_of_nonneg_left cut (div_nonneg kp.le pp.le)

#print axioms true_marginal_weight
#print axioms arm_coarse_product
end KiwiLean.R404.GPSOccupation.AreaProbe
end

