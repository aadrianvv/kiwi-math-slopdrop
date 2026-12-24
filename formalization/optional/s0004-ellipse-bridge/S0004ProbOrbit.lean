import S0004ProbGlobalCompact
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Independent
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Tactic

/-! Area-preserving affine orbit compactness needs neither John ellipsoids nor
covariance normalization. If B(q,r) is contained in K and A K + b lies in B_R,
then ||A|| ≤ 2R/r by testing two points; next ||b|| ≤ R + ||A|| ||q||.
The determinant level set is closed in its finite-dimensional parameter space. -/
namespace KiwiLean.S0004.Global
open AFEquality MeasureTheory Filter Set Metric
open scoped Topology
noncomputable section

abbrev AffParam := (Plan →L[ℝ] Plan) × Plan

def affApply (P : AffParam) (x : Plan) : Plan := P.1 x + P.2

def affMap (P : AffParam) : Plan →ᵃ[ℝ] Plan where
  toFun := affApply P
  linear := P.1.toLinearMap
  map_vadd' p v := by simp [affApply,vadd_eq_add,map_add,add_assoc]

def composeParam (P Q : AffParam) : AffParam := (P.1.comp Q.1,P.1 Q.2+P.2)

lemma compose_apply (P Q : AffParam) (x : Plan) :
    affApply (composeParam P Q) x = affApply P (affApply Q x) := by simp [affApply,composeParam,map_add,add_assoc]

lemma compose_det (P Q : AffParam) : (composeParam P Q).1.det = P.1.det*Q.1.det :=
  LinearMap.det_comp _ _

def affImage (P : AffParam) (K : PlanBody) : PlanBody :=
  ⟨affApply P '' (K:Set Plan), K.convex.affine_image (affMap P),
    K.isCompact.image (P.1.continuous.add continuous_const),K.nonempty.image _⟩

@[simp] lemma affImage_comp (P Q : AffParam) (K : PlanBody) :
    affImage (composeParam P Q) K = affImage P (affImage Q K) := by
  apply SetLike.ext'; change affApply (composeParam P Q) '' _ = affApply P '' (affApply Q '' _)
  rw [Set.image_image]; congr 1; funext x; exact compose_apply P Q x

/-- A bounded slice of the actual entire affine orbit, not just of shears in
one coordinate chart. -/
def orbitParams (R : ℝ) (K : PlanBody) : Set AffParam :=
  {P | |P.1.det|=1 ∧ ∀ x∈K,affApply P x∈closedBall (0:Plan) R}

lemma orbitParams_closed (R : ℝ) (K : PlanBody) : IsClosed (orbitParams R K) := by
  have e : orbitParams R K = {P:AffParam| |P.1.det|=1} ∩ ⋂ x∈(K:Set Plan), {P|affApply P x ∈closedBall 0 R} := by
    ext P; simp [orbitParams]
  rw [e]
  refine (isClosed_eq (ContinuousLinearMap.continuous_det.comp continuous_fst).abs continuous_const).inter ?_
  apply isClosed_iInter; intro x; apply isClosed_iInter; intro hx
  exact isClosed_closedBall.preimage (by unfold affApply; fun_prop)

lemma exists_inner_ball (K : PlanBody) (hK : 0<bodyVolume K) :
    ∃ (q : Plan) (r : ℝ),0<r ∧ closedBall q r⊆(K:Set Plan) := by
  have hn : (interior (K:Set Plan)).Nonempty := by
    by_contra ht
    have he:interior (K:Set Plan)=∅:=not_nonempty_iff_eq_empty.mp ht
    have f : (K:Set Plan)⊆frontier (K:Set Plan) := by intro x hx; exact ⟨subset_closure hx,by simp [he]⟩
    have hz:=measure_mono_null f (K.convex.addHaar_frontier volume)
    simp [bodyVolume,measureReal_def,hz] at hK
  obtain ⟨q,hq⟩ := hn
  obtain ⟨r,hr,hin⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  exact ⟨q,r,hr,hin⟩

private lemma operator_bound (P : AffParam) (K : PlanBody) {R r : ℝ} (q : Plan)
    (hr : 0<r) (hq : closedBall q r⊆(K:Set Plan)) (h : P∈orbitParams R K) :
    ‖P.1‖≤2*R/r := by
  have hqK : q∈K := hq (mem_closedBall_self hr.le)
  have hqR := mem_closedBall_zero_iff.mp (h.2 q hqK)
  have hR : 0≤R:=(norm_nonneg _).trans hqR
  apply P.1.opNorm_le_bound (by positivity)
  intro x
  by_cases hx:x=0
  · simp [hx]
  have hn:0<‖x‖:=norm_pos_iff.mpr hx
  let t:=r/‖x‖
  have ht:0<t:=div_pos hr hn
  have htx:‖t • x‖=r:=by rw [norm_smul,Real.norm_of_nonneg ht.le]; dsimp [t]; field_simp
  have hxK : q+t • x∈K:= hq (by simp [mem_closedBall,dist_eq_norm,htx])
  have hxR := mem_closedBall_zero_iff.mp (h.2 _ hxK)
  have eq : affApply P (q+t • x)-affApply P q=t • (P.1 x) := by simp [affApply,map_add,map_smul]
  have HB : t*‖P.1 x‖ ≤ 2*R := calc
    _ = ‖t • (P.1 x)‖ := by rw [norm_smul,Real.norm_of_nonneg ht.le]
    _ ≤ _ := by rw [←eq]; exact (norm_sub_le _ _).trans (by linarith)
  dsimp [t] at HB
  field_simp [hn.ne'] at HB
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hr).mpr
  ring_nf at HB ⊢; linarith

/-- The area-preserving affine maps whose images of K stay in the window
are compact as true affine-map parameters. -/
theorem isCompact_orbitParams (R : ℝ) (K : PlanBody) (hK : 0<bodyVolume K) : IsCompact (orbitParams R K) := by
  obtain ⟨q,r,hr,hq⟩:=exists_inner_ball K hK
  let M:=2*R/r
  apply Metric.isCompact_of_isClosed_isBounded (orbitParams_closed R K)
  apply (Metric.isBounded_iff_subset_closedBall (0:AffParam)).mpr
  refine ⟨max M (R+M*‖q‖),?_⟩
  intro P hP
  have hA:=operator_bound P K q hr hq hP
  have hqR:=mem_closedBall_zero_iff.mp (hP.2 q (hq (mem_closedBall_self hr.le)))
  have hAq:=P.1.le_opNorm q
  have hid : P.2 = affApply P q-P.1 q := by simp [affApply]
  have hb : ‖P.2‖≤R+M*‖q‖ := calc
    _=‖affApply P q-P.1 q‖:=congrArg norm hid
    _≤_ := (norm_sub_le _ _).trans (add_le_add hqR (hAq.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))))
  exact mem_closedBall_zero_iff.mpr (max_le_max hA hb)

def frameMoment (K : PlanBody) (P : AffParam) : ℝ := ∫ x in (K:Set Plan), ‖affApply P x‖^2

/-- Integration takes place over the original K; no continuity of Hausdorff
volume for a second-moment density is needed. -/
lemma continuousOn_frameMoment (R : ℝ) (K : PlanBody) : ContinuousOn (frameMoment K) (orbitParams R K) := by
  intro P hP
  let μ : Measure Plan:=volume.restrict (K:Set Plan)
  let _ : IsFiniteMeasure μ := ⟨by simpa [μ] using K.isCompact.measure_lt_top (μ:=volume)⟩
  change Tendsto (fun Q=>∫ x,‖affApply Q x‖^2 ∂μ) (𝓝[orbitParams R K] P) (𝓝 (∫ x,‖affApply P x‖^2 ∂μ))
  apply tendsto_integral_filter_of_norm_le_const
  · exact .of_forall fun Q=>(show Continuous (fun x=>‖affApply Q x‖^2) from by unfold affApply; fun_prop).aestronglyMeasurable
  · refine ⟨R^2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with Q hQ
    filter_upwards [ae_restrict_mem K.isClosed.measurableSet] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp (hQ.2 x hx)) 2
  · exact .of_forall fun x=>(show Continuous (fun Q : AffParam=>‖affApply Q x‖^2) from by unfold affApply; fun_prop).continuousWithinAt

lemma identity_mem_orbit {R : ℝ} (K : PlanBody) (hK : (K:Set Plan)⊆closedBall 0 R) :
    ((ContinuousLinearMap.id ℝ Plan,0):AffParam) ∈ orbitParams R K := by
  refine ⟨by change |LinearMap.det (LinearMap.id : Plan →ₗ[ℝ] Plan)| = 1; simp, fun x hx=>?_⟩
  simpa [affApply] using hK hx

theorem minimum_affine_frame {R : ℝ} (K : PlanBody) (ha : 0<bodyVolume K) (hK : (K:Set Plan)⊆closedBall 0 R) :
    ∃ P∈orbitParams R K, ∀ Q∈orbitParams R K,frameMoment K P≤frameMoment K Q :=
  (isCompact_orbitParams R K ha).exists_isMinOn ⟨_,identity_mem_orbit K hK⟩ (continuousOn_frameMoment R K)

lemma affApply_injective {P : AffParam} (hd : P.1.det≠0) : Function.Injective (affApply P) := by
  intro a b hab
  apply (P.1.toContinuousLinearEquivOfDetNeZero hd).injective
  exact add_right_cancel hab

lemma affApply_preserving (P : AffParam) (hd : |P.1.det|=1) : MeasurePreserving (affApply P) volume volume := by
  have hne : P.1.det ≠ 0 := by intro he; simp [he] at hd
  have hLin : MeasurePreserving P.1 (volume:Measure Plan) volume := by
    refine ⟨P.1.continuous.measurable,?_⟩
    change |LinearMap.det P.1.toLinearMap| = 1 at hd
    simpa [abs_inv,hd] using Measure.map_linearMap_addHaar_eq_smul_addHaar volume (f:=P.1.toLinearMap) hne
  exact (measurePreserving_add_right volume P.2).comp hLin

lemma affine_convexIndependent {ι : Type*} (P : AffParam) (hd : P.1.det≠0) (p : ι→Plan) :
    ConvexIndependent ℝ (affApply P ∘ p) ↔ ConvexIndependent ℝ p := by
  have h := affApply_injective hd
  have mem (s:Set ι) (i:ι) : affApply P (p i)∈convexHull ℝ ((affApply P ∘ p) '' s) ↔ p i∈convexHull ℝ (p '' s) := by
    change (affMap P) (p i) ∈ convexHull ℝ ((fun j=> (affMap P) (p j)) '' s) ↔ _
    rw [←Set.image_image (affMap P) p s,←(affMap P).image_convexHull]
    exact h.mem_set_image
  exact ⟨fun h₀ s i hi=>h₀ s i ((mem s i).mpr hi),fun h₀ s i hi=>h₀ s i ((mem s i).mp hi)⟩

#print axioms minimum_affine_frame
#print axioms affApply_preserving
end
end KiwiLean.S0004.Global
