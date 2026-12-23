import KiwiLean.R404.Dec23GPSPhysicalSkeleton
import KiwiLean.R404.ShortcutWeakVaryingClock

/-! Continuity of moving-time evaluation at actual continuity paths in
the compact rational-skeleton topology. This is not a J1 convergence
claim: it proves exactly what the one-time physical profile consumes. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSHereditary

theorem moving_after {ι : Type*} {l : Filter ι} {t : ℝ} {ts : ι → ℝ} (tlim : Tendsto ts l (𝓝 t))
    {c : Chains} {cs : ι → Chains} (clim : Tendsto cs l (𝓝 c)) (ct : ContinuousAt (after c) t) :
    Tendsto (fun i => after (cs i) (ts i)) l (𝓝 (after c t)) := by
  have coord (p : ℚ) : Tendsto (fun i => (cs i).val p) l (𝓝 (c.val p)) :=
    ((continuous_apply p).comp continuous_subtype_val).continuousAt.tendsto.comp clim
  apply tendsto_state
  · intro x hx
    obtain ⟨p,hp,no⟩ := not_forall.mp (mem_after.not.mp hx) |>.imp (fun p h => not_imp.mp h)
    filter_upwards [tlim.eventually (eventually_lt_nhds hp),(coord p).eventually ((isOpen_miss x).mem_nhds no)]
      with i ti ni hix
    exact ni (mem_after.mp hix p ti)
  · intro U op hit'
    have hN := ct.tendsto.eventually ((isOpen_hit op).mem_nhds hit')
    obtain ⟨s,st,hitS⟩ : ∃ s : ℝ, s<t ∧ after c s ∈ hit U :=
      ((show ∀ᶠ s in 𝓝[<] t, s < t from self_mem_nhdsWithin).and (hN.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨q,sq,qt⟩ := exists_rat_btwn st
    obtain ⟨x,xU,xS⟩ := hitS
    have qhit : c.val q ∈ hit U := ⟨x,xU,mem_after.mp xS q sq⟩
    filter_upwards [tlim.eventually (eventually_gt_nhds qt),(coord q).eventually ((isOpen_hit op).mem_nhds qhit)]
      with i ti yi
    obtain ⟨y,yU,yQ⟩ := yi
    exact ⟨y,yU,mem_after.mpr (fun p tp => (cs i).property _ _ (by exact_mod_cast (ti.trans tp).le) yQ)⟩

def sampleStateLaw (R : ℝ) (rp : 0 < R) (r : ℝ) (rr : 0 ≤ r) (t : ℝ) : ProbabilityMeasure State :=
  ProbabilityMeasure.map (⟨siteLaw (GPSMarks.biasAt r rr t),inferInstance⟩ : ProbabilityMeasure Config) (encode R rp)

theorem skeleton_slice (R : ℝ) (rp : 0<R) (r : ℝ) (rr : 0≤r) (t : ℝ) :
    MeasurePreserving (fun c : Chains => after c t) (skeletonLaw R rp r rr : Measure Chains)
      (sampleStateLaw R rp r rr t : Measure State) := by
  refine ⟨measurable_after t,?_⟩
  change (GPSMarks.markLaw.map (skeleton R rp r rr)).map _ = _
  rw [Measure.map_map (measurable_after t) (measurable_skeleton R rp r rr)]
  have eq : (fun c : Chains => after c t) ∘ skeleton R rp r rr =
      encode R rp ∘ GPSMarks.configuration (GPSMarks.biasAt r rr t) := funext (fun m => skeleton_recovery R rp r rr m t)
  rw [eq,← Measure.map_map (continuous_encode R rp).measurable
    (GPSMarks.measurePreserving_configuration _).measurable,(GPSMarks.measurePreserving_configuration _).map_eq]
  rfl

theorem weak_skeleton_slice {R r : ℕ → ℝ} (pos : ∀ n, 0<R n) (hr : ∀ n, 0≤r n)
    {limit : ProbabilityMeasure Chains} (weak : Tendsto (fun n => skeletonLaw (R n) (pos n) (r n) (hr n)) atTop (𝓝 limit))
    {t : ℝ} {ts : ℕ → ℝ} (times : Tendsto ts atTop (𝓝 t))
    (nj : ∀ᵐ c ∂(limit : Measure Chains), ContinuousAt (after c) t) :
    Tendsto (fun n => sampleStateLaw (R n) (pos n) (r n) (hr n) (ts n)) atTop
      (𝓝 (limit.map (fun c => after c t))) := by
  let : MetricSpace Chains := TopologicalSpace.metrizableSpaceMetric Chains
  exact tendsto_probabilityMeasure_of_varying_map weak _ _ (fun n => skeleton_slice _ _ _ _ _)
    ⟨measurable_after t,rfl⟩ {c | ¬ ContinuousAt (after c) t} (ae_iff.mp nj)
    (fun k cs c ki ci good => moving_after (times.comp ki) ci (not_not.mp good))

#print axioms moving_after
#print axioms weak_skeleton_slice
end KiwiLean.R404.Triangular.GPSPlane
