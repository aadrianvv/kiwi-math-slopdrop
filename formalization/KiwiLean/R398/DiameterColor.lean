import KiwiLean.R398.PolygonTransfer

/-! The diameter law for the cluster of whichever color occurs at the
origin is exactly twice the white-cluster tail. No factor of two enters
the white-site prefactor itself. -/

namespace KiwiLean.R398

open Filter MeasureTheory ProbabilityTheory Set Real
open KiwiLean.R404.Triangular
open scoped ENNReal
noncomputable section

def flipColors (ω : Config) : Config := fun x => !ω x

theorem measurable_flipColors : Measurable flipColors :=
  measurable_pi_iff.mpr fun x => (Measurable.of_discrete (f := Bool.not)).comp (measurable_pi_apply x)

theorem criticalLaw_map_flip : criticalLaw.map flipColors = criticalLaw := by
  change (Measure.infinitePi (fun _ : Site => bernoulliMeasure true false critical)).map
    (fun ω x => !ω x) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => Measurable.of_discrete)]
  change (Measure.infinitePi (fun _ : Site => (bernoulliMeasure true false critical).map Bool.not)) =
    Measure.infinitePi (fun _ : Site => bernoulliMeasure true false critical)
  simp only [map_bernoulliMeasure,Bool.not_true,Bool.not_false]
  have h : unitInterval.symm critical = critical := by
    apply Subtype.ext
    norm_num [critical,unitInterval.symm]
  simp only [bernoulliMeasure_def,h,add_comm]

def eitherColorDiameterEvent (r : ℝ) : Set Config :=
  diameterEvent r ∪ flipColors ⁻¹' diameterEvent r

private theorem color_of_diameterEvent {ω : Config} {r : ℝ} (hr : 0 ≤ r)
    (h : ω ∈ diameterEvent r) : ω 0 = true := by
  by_contra hb
  have hf : ω 0 = false := Bool.eq_false_of_not_eq_true hb
  rcases h with ⟨x,hx,y,hy,hd⟩
  rw [centeredCluster_of_closed hf,mem_singleton_iff] at hx hy
  subst x
  subst y
  simp only [sub_self,norm_zero,not_lt.mpr hr] at hd

theorem measureReal_eitherColorDiameterEvent {r : ℝ} (hr : 0 ≤ r) :
    criticalLaw.real (eitherColorDiameterEvent r) = 2*criticalLaw.real (diameterEvent r) := by
  have hm := measurableSet_diameterEvent r
  have hd : Disjoint (diameterEvent r) (flipColors ⁻¹' diameterEvent r) := by
    rw [Set.disjoint_left]
    intro ω h h'
    have hz := color_of_diameterEvent hr h
    have hz' := color_of_diameterEvent (ω := flipColors ω) hr h'
    simp [flipColors,hz] at hz'
  have he : criticalLaw.real (flipColors ⁻¹' diameterEvent r) =
      criticalLaw.real (diameterEvent r) := by
    rw [measureReal_def,measureReal_def,← Measure.map_apply measurable_flipColors hm,criticalLaw_map_flip]
  rw [eitherColorDiameterEvent,measureReal_union hd (hm.preimage measurable_flipColors),he,two_mul]

/-- Same exact relative error and doubled prefactor for the origin's own
color, with the same sole comparable-domain hypothesis. -/
theorem eitherColor_diameter_of_ratioPower {η : ℝ} (hη : 0 < η) (h : Arm.RatioPower η) :
    ∃ cdiam : ℝ, 0 < cdiam ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      |r^((5:ℝ)/48)*criticalLaw.real (eitherColorDiameterEvent r)/(2*cdiam)-1| ≤
        C*(log (log r)/log r)^2 := by
  obtain ⟨_,cd,_,hp,_,_,_,C,hC,hbd⟩ := diameter_of_ratioPower hη h
  refine ⟨cd,hp,C,hC,?_⟩
  filter_upwards [hbd,eventually_ge_atTop (0:ℝ)] with r hbd hr
  have he : {ω | ENNReal.ofReal r < euclideanDiameter ω} = diameterEvent r := by
    ext ω
    symm
    exact mem_diameterEvent (ω := ω) hr
  rw [he] at hbd
  rw [measureReal_eitherColorDiameterEvent hr]
  convert hbd using 1
  field_simp

end
end KiwiLean.R398
