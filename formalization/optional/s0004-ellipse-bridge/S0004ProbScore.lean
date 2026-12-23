import S0004ProbChartAlgebra

/-! Transfer the genuine iid ordinate law to the same Euclidean body score
used by compact maximization and affine-orbit normalization. -/
namespace KiwiLean.S0004.Global
open AFEquality MeasureTheory Filter Set Metric Chords
open scoped Topology ENNReal
open KiwiLean.S0004.IID
noncomputable section

abbrev event {V:Type*} [AddCommGroup V] [Module ℝ V] (n:ℕ) : Set (Fin n→V) := {p|ConvexIndependent ℝ p}

lemma convex_independence_preserved {V W ι:Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f:V→ᵃ[ℝ]W) (hf:Function.Injective f) (p:ι→V) :
    ConvexIndependent ℝ (f∘p) ↔ ConvexIndependent ℝ p := by
  have hz (s:Set ι) (i:ι) : f (p i)∈convexHull ℝ ((f∘p) '' s) ↔ p i∈convexHull ℝ (p '' s) := by
    change f (p i) ∈ convexHull ℝ ((fun j=>f (p j)) '' s) ↔ _
    rw [←image_image f p s,←f.image_convexHull]; exact hf.mem_set_image
  exact ⟨fun h s i hp=>h s i ((hz s i).mpr hp),fun h s i hp=>h s i ((hz s i).mp hp)⟩

private lemma transfer_event_mass {V W:Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [MeasureSpace V] [MeasureSpace W] [SigmaFinite (volume:Measure W)] [SigmaFinite (volume:Measure V)] (n:ℕ)
    (f:V→ᵃ[ℝ]W) (hf:Function.Injective f) (hvol:MeasurePreserving f volume volume) (K:Set V)
    (hm:MeasurableSet ((event (V:=W) n) ∩ univ.pi (fun _=>f '' K))) :
    volume (event n ∩ univ.pi (fun _=>f '' K))=volume (event n ∩ univ.pi (fun _=>K)) := by
  have T:=volume_preserving_pi (α':=fun _:Fin n=>V) (β':=fun _=>W) (f:=fun _=>f) (fun _=>hvol)
  rw [←T.measure_preimage hm.nullMeasurableSet]
  congr 1; ext p
  change (ConvexIndependent ℝ (f ∘ p) ∧ (fun i=>f (p i))∈_) ↔ _
  simp [event,convex_independence_preserved f hf,Set.mem_pi,hf.mem_set_image]

lemma euclid_event_measurable (n:ℕ) : MeasurableSet (event (V:=Plan) n) := by
  let C:=cartCoords
  let f (p:Fin n→Plan) (i:Fin n) := C (p i)
  have he:event n=f ⁻¹' (event (V:=Cart) n) := by
    ext p; exact (convex_independence_preserved C.toLinearMap.toAffineMap C.injective p).symm
  rw [he]; exact (Measurable.of_eval (fun i=>C.continuous.measurable.comp (measurable_pi_apply i))) isOpen_convexIndependent.measurableSet

def polyMass (n:ℕ) (K:PlanBody) : ℝ := trueSampleMass (event n) K
def polyScore (n:ℕ) (K:PlanBody) : ℝ := polyMass n K/(bodyVolume K)^n

lemma affImage_volume {P : AffParam} (hd:|P.1.det|=1) (K:PlanBody) :
    volume (affImage P K:Set Plan)=volume (K:Set Plan) := by
  have hne:P.1.det≠0:=by intro he; simp [he] at hd
  have H:=(affApply_preserving P hd).measure_preimage (s:=(affImage P K:Set Plan)) (affImage P K).isClosed.measurableSet.nullMeasurableSet
  change volume (affApply P ⁻¹' (affApply P '' (K:Set Plan)))=volume (affImage P K:Set Plan) at H
  simpa [(affApply_injective hne).preimage_image] using H.symm

lemma polyMass_affImage (n:ℕ) (K:PlanBody) {P:AffParam} (hd:|P.1.det|=1) : polyMass n (affImage P K)=polyMass n K := by
  have hne:P.1.det≠0:=by intro he; simp [he] at hd
  have hm:MeasurableSet (event n∩univ.pi (fun _:Fin n=>(affImage P K:Set Plan))):=
    (euclid_event_measurable n).inter (MeasurableSet.univ_pi fun _=>(affImage P K).isClosed.measurableSet)
  exact congrArg ENNReal.toReal (transfer_event_mass n (affMap P) (affApply_injective hne) (affApply_preserving P hd) (K:Set Plan) hm)

lemma chartMass (e : Plan≃ₗᵢ[ℝ]Plan) (n:ℕ) (K:PlanBody) :
    volume.real (event n ∩ univ.pi (fun _:Fin n=>(chartBody e K:Set Cart)))=polyMass n K := by
  have hm:MeasurableSet (event n∩univ.pi (fun _:Fin n=>(chartBody e K:Set Cart))):=
    isOpen_convexIndependent.measurableSet.inter (MeasurableSet.univ_pi (fun _=>(chartBody e K).isClosed.measurableSet))
  exact congrArg ENNReal.toReal (transfer_event_mass n (coords e).toLinearMap.toAffineMap (coords e).injective (coords_preserving e) (K:Set Plan) hm)

lemma prob_finite (n:ℕ) (K:CartBody) (hk:volume (K:Set Cart)≠0) : polygonProb n (K:Set Cart)≠⊤ := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond volume (K:Set Cart)):=ProbabilityTheory.cond_isProbabilityMeasure_of_finite hk K.isCompact.measure_ne_top
  let _ : IsProbabilityMeasure (iidLaw n (K:Set Cart)):= by unfold iidLaw; infer_instance
  exact measure_ne_top _ _

/-- Real score in the Hausdorff space = exact probability under n independent
uniform draws in *any* orthonormal chart, not merely proportional. -/
theorem chart_score (n:ℕ) (e:Plan≃ₗᵢ[ℝ]Plan) (K:PlanBody) (ha:0<bodyVolume K) :
    (polygonProb n (chartBody e K:Set Cart)).toReal=polyScore n K := by
  let C:=chartBody e K
  have hne:volume (C:Set Cart)≠0:= by
    rw [chart_volume]; intro h; simp [bodyVolume,measureReal_def,h] at ha
  have he: volume.real (C:Set Cart)=bodyVolume K := congrArg ENNReal.toReal (chart_volume e K)
  rw [polygonProb,iidLaw_eq_restrict n C.isClosed.measurableSet hne C.isCompact.measure_ne_top,Measure.smul_apply,
    Measure.restrict_apply isOpen_convexIndependent.measurableSet,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv]
  change (volume.real (C:Set Cart))⁻¹^n *volume.real (event n∩univ.pi (fun _:Fin n=>(C:Set Cart))) = _
  rw [he,chartMass,polyScore,div_eq_mul_inv,inv_pow,mul_comm]

lemma prob_le_iff_mass {K L:PlanBody} (n:ℕ) (e:Plan≃ₗᵢ[ℝ]Plan) (ha:0<bodyVolume K) (hA:bodyVolume L=bodyVolume K) :
    polygonProb n (chartBody e K:Set Cart)≤polygonProb n (chartBody e L:Set Cart) ↔ polyMass n K≤polyMass n L := by
  have hp (B:PlanBody) (hb:0<bodyVolume B) : volume (chartBody e B:Set Cart)≠0:=by rw [chart_volume]; intro he; simp [bodyVolume,measureReal_def,he] at hb
  have hL:0<bodyVolume L:=by simpa only [hA] using ha
  rw [←ENNReal.toReal_le_toReal (prob_finite n _ (hp K ha)) (prob_finite n _ (hp L hL)),chart_score _ _ _ ha,chart_score _ _ _ hL,
    polyScore,polyScore,hA,div_le_div_iff_of_pos_right (pow_pos ha _)]

/-- Unchart the literal centered graph body. Area and enclosing-radius
constraints, including their sign condition, are both transported. -/
def chartSteiner (e:Plan≃ₗᵢ[ℝ]Plan) (K:PlanBody) : PlanBody := unchart e (centered (chartBody e K))

lemma chartSteiner_class {R:ℝ} (e:Plan≃ₗᵢ[ℝ]Plan) (K:PlanBody) (hK:(K:Set Plan)⊆closedBall 0 R) :
    chartSteiner e K∈compactClass R (bodyVolume K) := by
  obtain ⟨p,hp⟩:=K.nonempty
  have hr:0≤R:=(norm_nonneg _).trans (mem_closedBall_zero_iff.mp (hK hp))
  have h1: chartBody e (chartSteiner e K)=centered (chartBody e K) := chart_unchart _ _
  constructor
  · apply (chart_disk hr e _).mp; rw [h1]; exact centered_subset_disk ((chart_disk hr e K).mpr hK)
  · apply congrArg ENNReal.toReal; rw [←chart_volume e (chartSteiner e K),h1,area_centered,chart_volume]

#print axioms chart_score
#print axioms chartSteiner_class
end
end KiwiLean.S0004.Global
