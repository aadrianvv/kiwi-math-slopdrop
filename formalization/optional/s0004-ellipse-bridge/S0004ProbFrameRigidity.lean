import S0004ProbOrbit
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Strict convexity of the actual integrated polar inertia along a surviving
unimodular chord in the affine orbit. If c is affine, the oblique reflection
F(x,y)=(x,2c(x)-y) preserves the maximizing body. Its orthogonal reflection
rF is an area-preserving shear and has the same integrated inertia. So does
the identity before symmetrization, but their midpoint (x,y-c(x)) can tie only
when both affine maps agree on the entire body. -/
namespace KiwiLean.S0004.Global
open AFEquality MeasureTheory Filter Set Metric
open scoped Topology
noncomputable section

def midParam (P Q : AffParam) : AffParam := ((2:ℝ)⁻¹ • (P.1+Q.1),(2:ℝ)⁻¹ • (P.2+Q.2))

lemma mid_apply (P Q : AffParam) (x : Plan) : affApply (midParam P Q) x = (2:ℝ)⁻¹ • (affApply P x+affApply Q x) := by
  simp [affApply,midParam,smul_add]; abel

private lemma integrable_frame (K : PlanBody) (P : AffParam) :
    IntegrableOn (fun x=>‖affApply P x‖^2) (K:Set Plan) volume :=
  (show Continuous (fun x=>‖affApply P x‖^2) from by unfold affApply; fun_prop).continuousOn.integrableOn_compact K.isCompact

lemma inertia_gap_identity (K : PlanBody) (P Q : AffParam) :
    4*frameMoment K (midParam P Q) + ∫ x in (K:Set Plan), ‖affApply P x-affApply Q x‖^2 =
      2*(frameMoment K P+frameMoment K Q) := by
  let d (x : Plan) := ‖affApply P x-affApply Q x‖^2
  have hd : IntegrableOn d (K:Set Plan) volume :=
    (show Continuous d from by unfold d affApply; fun_prop).continuousOn.integrableOn_compact K.isCompact
  have pt (x:Plan) : 4*‖affApply (midParam P Q) x‖^2+d x = 2*(‖affApply P x‖^2+‖affApply Q x‖^2) := by
    rw [mid_apply,norm_smul]; dsimp [d]; norm_num
    nlinarith [parallelogram_law_with_norm ℝ (affApply P x) (affApply Q x)]
  have iP:=integrable_frame K P; have iQ:=integrable_frame K Q; have iM:=integrable_frame K (midParam P Q)
  unfold frameMoment
  change 4*(∫ x in (K:Set Plan),‖affApply (midParam P Q) x‖^2)+(∫ x in (K:Set Plan),d x)=_
  rw [←integral_const_mul,←integral_add (iM.const_mul _) hd,←integral_add iP iQ,←integral_const_mul]
  exact integral_congr_ae (.of_forall pt)

/-- Actual pointwise equality on the entire original body, not merely an a.e.
identity. The positive-area assumption makes K the closure of its interior. -/
theorem minimum_frame_chord_rigidity (K : PlanBody) (hvol : 0<bodyVolume K) (P Q : AffParam)
    (he : frameMoment K P=frameMoment K Q) (hm : frameMoment K P≤frameMoment K (midParam P Q)) :
    Set.EqOn (affApply P) (affApply Q) (K:Set Plan) := by
  let d (x : Plan) := ‖affApply P x-affApply Q x‖^2
  have hd : IntegrableOn d (K:Set Plan) volume :=
    (show Continuous d from by unfold d affApply; fun_prop).continuousOn.integrableOn_compact K.isCompact
  have hn : ∀ᵐ x ∂volume.restrict (K:Set Plan),0≤d x:=.of_forall fun x=>sq_nonneg _
  have hg:=inertia_gap_identity K P Q
  have hz : (∫ x in (K:Set Plan),d x)=0 := by
    change 4 * _ + (∫x in (K:Set Plan),d x) = _ at hg
    linarith [integral_nonneg_of_ae hn]
  have heq : affApply P =ᵐ[volume.restrict (K:Set Plan)] affApply Q := by
    filter_upwards [(setIntegral_eq_zero_iff_of_nonneg_ae hn hd).mp hz] with x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa [d] using (show d x=0 from hx)))
  obtain ⟨q,r,hr,hq⟩:=exists_inner_ball K hvol
  have hI : (interior (K:Set Plan)).Nonempty:=⟨q,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (closedBall_mem_nhds q hr) hq)⟩
  apply Measure.eqOn_of_ae_eq heq (by unfold affApply; fun_prop) (by unfold affApply; fun_prop)
  rw [K.convex.closure_interior_eq_closure_of_nonempty_interior hI]
  exact subset_closure

lemma affApply_embedding (P : AffParam) (hd : P.1.det≠0) : MeasurableEmbedding (affApply P) := by
  let e:= (P.1.toContinuousLinearEquivOfDetNeZero hd).toHomeomorph.trans (Homeomorph.addRight P.2)
  exact e.measurableEmbedding

lemma frameMoment_eq_image_inertia (K : PlanBody) (P : AffParam) (hd : |P.1.det|=1) :
    frameMoment K P = ∫ y in (affImage P K : Set Plan),‖y‖^2 := by
  have hn:P.1.det≠0:=by intro he; simp [he] at hd
  exact ((affApply_preserving P hd).setIntegral_image_emb (affApply_embedding P hn) (fun y=>‖y‖^2) (K:Set Plan)).symm

def orthParam (r : Plan ≃ₗᵢ[ℝ] Plan) : AffParam := (r.toContinuousLinearEquiv.toContinuousLinearMap,0)

@[simp] lemma orth_apply (r : Plan ≃ₗᵢ[ℝ] Plan) (p : Plan) : affApply (orthParam r) p = r p := by simp [orthParam,affApply]

lemma frameMoment_orth (r : Plan ≃ₗᵢ[ℝ] Plan) (K : PlanBody) (Q : AffParam) :
    frameMoment K (composeParam (orthParam r) Q)=frameMoment K Q := by
  simp [frameMoment,compose_apply]

/-- The area determinant of the midpoint is an explicit algebraic condition:
after moving into the chord chart both candidate maps differ by the shear
(x,y)→(x,y−2c(x)), whose half shear also has determinant one. No equality
case of mixed volume is used or assumed in this argument. -/
theorem optimal_oblique_reflection_is_orthogonal {R : ℝ} (K : PlanBody) (ha : 0<bodyVolume K)
    (P : AffParam) (hp : P∈orbitParams R K)
    (hmin : ∀ Q∈orbitParams R K,frameMoment K P≤frameMoment K Q)
    (r : Plan ≃ₗᵢ[ℝ] Plan) (F : AffParam) (hf : |F.1.det|=1)
    (hs : affImage F (affImage P K)=affImage P K)
    (hd : |(midParam P (composeParam (orthParam r) (composeParam F P))).1.det|=1) :
    ∀ x∈affImage P K, r (affApply F x)=x := by
  let B:=affImage P K
  let Q:=composeParam (orthParam r) (composeParam F P)
  have hQ (x:Plan) : affApply Q x=r (affApply F (affApply P x)) := by simp [Q,compose_apply]
  have hFB : ∀ x∈B,affApply F x∈B := by
    intro x hx
    change affApply F x ∈ affImage P K
    rw [← hs]
    exact ⟨x,hx,rfl⟩
  have bound : ∀ x∈B,x∈closedBall (0:Plan) R := by rintro x ⟨y,hy,rfl⟩; exact hp.2 y hy
  have hM : midParam P Q∈orbitParams R K := by
    refine ⟨hd,fun x hx=>?_⟩
    have hpB : affApply P x∈B:=⟨x,hx,rfl⟩
    have hqB : affApply Q x∈closedBall 0 R := by
      rw [mem_closedBall_zero_iff,hQ,r.norm_map]; exact mem_closedBall_zero_iff.mp (bound _ (hFB _ hpB))
    rw [mid_apply,smul_add]
    exact (convex_closedBall (0:Plan) R) (bound _ hpB) hqB (by norm_num) (by norm_num) (by norm_num)
  have hdet : |(composeParam F P).1.det|=1:=by rw [compose_det,abs_mul,hf,hp.1,one_mul]
  have he : frameMoment K Q=frameMoment K P := by
    rw [show Q=composeParam (orthParam r) (composeParam F P) from rfl,frameMoment_orth,
      frameMoment_eq_image_inertia _ _ hdet,frameMoment_eq_image_inertia _ _ hp.1,affImage_comp,hs]
  have hr:=minimum_frame_chord_rigidity K ha P Q he.symm (hmin _ hM)
  rintro _ ⟨x,hx,rfl⟩
  exact (hQ x).symm.trans (hr hx).symm

#print axioms optimal_oblique_reflection_is_orthogonal
end
end KiwiLean.S0004.Global
