import KiwiLean.R404.Dec24GPSRecenteredDiskDomain
import KiwiLean.R398.WiredAttachment
import KiwiLean.R404.TriangularArmIndependence

/-! Disjoint true local witnesses for two distinct coarse boxes, or a
coarse box and a particle. An annular hit pays the one-arm ratio from
the observation scale to the separation scale instead of a union bound
over microscopic sites. All dependences of the original wired cluster
are retained; independence is used only after truncation. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Metric MeasureTheory ProbabilityTheory KiwiLean.R398.Arm KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.RecordCross
open scoped ENNReal Classical

theorem local_coarse_arm_price {p ℓ D : ℝ} (rs : AttachmentRSW p) (lp : 1≤ℓ) (room : 1604*ℓ≤D) :
    (siteLaw critical).real (reach (disk D) (100*ℓ)) * (p^3 * diskProb (50*ℓ)) ≤ diskProb (D-1) := by
  have pos : 0≤D := by linarith
  have dom:=disk_domain pos
  have reachPos:=reachProb_pos dom lp
  have h:=rs.attach dom lp (fun _ hz=>(show euclideanRadius _≤1604*ℓ from hz).trans room)
  change diskProb (50*ℓ) ≤ 1/p^3 * (armProb (disk D) /reachProb (disk D) ℓ) at h
  have mon : reachProb (disk D) ℓ * (p^3*diskProb (50*ℓ)) ≤ armProb (disk D) := by
    have pp:0<p^3:=by have:=rs.pos;positivity
    have h' : diskProb (50*ℓ) ≤ armProb (disk D)/(p^3*reachProb (disk D) ℓ) := by
      convert h using 1;ring
    have f:=(le_div_iff₀ (mul_pos pp reachPos)).mp h'
    linarith only [f,show diskProb (50*ℓ)*(p^3*reachProb (disk D) ℓ)=
      reachProb (disk D) ℓ*(p^3*diskProb (50*ℓ)) by ring]
  exact mon.trans (by simpa only [sub_add_cancel] using (disk_lower (r:=D-1)))

private theorem disk_loc (D ℓ : ℝ) : SiteLocal (disk D) (reach (disk D) (100*ℓ)) := by
  intro ω ν he
  exact reach_local (fun x hx=>he x hx.1)

private theorem reach_trunc {U : Set Site} {D L : ℝ} (inc : disk D ⊆ U) :
    reach U L ⊆ reach (disk D) L := by
  rintro ω ⟨z,wire,near⟩
  exact ⟨z,wire_antitone_sites inc ω wire,near⟩

private theorem shifted_local (z : Site) {D : Set Site} {A : Set Config} (loc : SiteLocal D A) :
    SiteLocal ((fun x : Site=>z+x) '' D) (shiftConfig z ⁻¹' A) := by
  intro w v eq
  apply loc
  intro x hx
  exact eq (z+x) ⟨x,hx,rfl⟩

/-- Distinct arbitrary domains/observations are *not* assumed independent. -/
theorem separated_two_coarse_boxes {p ℓ h D d : ℝ} (rs : AttachmentRSW p)
    (lp : 1≤ℓ) (hp : 1≤h) (room : 1604*ℓ≤D) (room' : 1604*h≤d) (z : Site)
    {U V : Set Site} (inU : disk D ⊆ U) (inV : disk d ⊆ V)
    (disj : Disjoint (disk D) ((fun x : Site=>z+x) '' disk d)) :
    (siteLaw critical).real (reach U (100*ℓ) ∩ (shiftConfig z ⁻¹' reach V (100*h))) *
      ((p^3*diskProb (50*ℓ))*(p^3*diskProb (50*h))) ≤ diskProb (D-1)*diskProb (d-1) := by
  let μ:=siteLaw critical
  let A:=reach (disk D) (100*ℓ)
  let B:=reach (disk d) (100*h)
  have both:= local_independent (disk_finite D) ((disk_finite d).image (fun x : Site=>z+x)) disj
    (fun w v e=>(disk_loc D ℓ) (ω:=w) (ν:=v) e)
    (fun w v e=>(shifted_local z (disk_loc d h)) (ω:=w) (ν:=v) e)
  have marg := (measurePreserving_shiftConfig critical z).measureReal_preimage
    ((reach_measurable (disk_finite d) (100*h)).nullMeasurableSet)
  have joint : μ.real (A ∩ (shiftConfig z ⁻¹' B)) = μ.real A * μ.real B := by
    exact ((congrArg ENNReal.toReal both).trans ENNReal.toReal_mul).trans (congrArg (fun x=>μ.real A *x) marg)
  have sub : reach U (100*ℓ) ∩ (shiftConfig z ⁻¹' reach V (100*h)) ⊆ A ∩ (shiftConfig z ⁻¹' B) :=
    inter_subset_inter (reach_trunc inU) (preimage_mono (reach_trunc inV))
  have p0 := rs.pos.le
  have nA : 0≤p^3*diskProb (50*ℓ) :=mul_nonneg (pow_nonneg p0 _) measureReal_nonneg
  have nB : 0≤p^3*diskProb (50*h) :=mul_nonneg (pow_nonneg p0 _) measureReal_nonneg
  calc _ ≤ (μ.real A*μ.real B)*((p^3*diskProb (50*ℓ))*(p^3*diskProb (50*h))) :=
          mul_le_mul_of_nonneg_right ((measureReal_mono sub).trans_eq joint) (mul_nonneg nA nB)
       _ = (μ.real A*(p^3*diskProb (50*ℓ)))*(μ.real B*(p^3*diskProb (50*h))) :=by ring
       _ ≤ _ :=mul_le_mul (local_coarse_arm_price rs lp room) (local_coarse_arm_price rs hp room')
          (mul_nonneg measureReal_nonneg nB) measureReal_nonneg

#print axioms separated_two_coarse_boxes
end KiwiLean.R404.GPSOccupation
end
