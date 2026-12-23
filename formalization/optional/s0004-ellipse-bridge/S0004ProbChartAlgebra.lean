import S0004ProbFrameRigidity
import S0004ProbSymmetral
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! Genuine rotating chord charts. The orthogonal reflection, oblique affine
reflection and half-shear all use the same chart. Computation of the latter's
determinant closes the algebraic hypothesis in the variational rigidity step. -/
namespace KiwiLean.S0004.Global
open AFEquality MeasureTheory Filter Set Metric Chords
open scoped Topology RealInnerProductSpace
noncomputable section

def cartCoords : Plan ≃L[ℝ] Cart :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2=>ℝ)).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

def coords (e : Plan≃ₗᵢ[ℝ]Plan) : Plan≃L[ℝ]Cart := e.toContinuousLinearEquiv.trans cartCoords

lemma coords_apply (e : Plan≃ₗᵢ[ℝ]Plan) (p:Plan) : coords e p=((e p) 0,(e p) 1) := rfl

lemma coords_preserving (e : Plan≃ₗᵢ[ℝ]Plan) : MeasurePreserving (coords e) volume volume :=
  ((volume_preserving_piFinTwo (fun _ : Fin 2=>ℝ)).comp (PiLp.volume_preserving_ofLp (Fin 2))).comp e.measurePreserving

lemma coords_norm (e : Plan≃ₗᵢ[ℝ]Plan) (p:Plan) : (coords e p).1^2+(coords e p).2^2=‖p‖^2 := by
  rw [←e.norm_map p,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]; rfl

def chartBody (e : Plan≃ₗᵢ[ℝ]Plan) (K : PlanBody) : CartBody :=
  ⟨coords e '' (K:Set Plan),K.convex.linear_image (coords e).toLinearMap,K.isCompact.image (coords e).continuous,K.nonempty.image _⟩

def unchart (e : Plan≃ₗᵢ[ℝ]Plan) (C : CartBody) : PlanBody :=
  ⟨(coords e).symm '' (C:Set Cart),C.convex.linear_image (coords e).symm.toLinearMap,C.isCompact.image (coords e).symm.continuous,C.nonempty.image _⟩

@[simp] lemma unchart_chart (e : Plan≃ₗᵢ[ℝ]Plan) (K : PlanBody) : unchart e (chartBody e K)=K := by
  apply SetLike.ext'; change (coords e).symm '' (coords e '' _) = _; simp
@[simp] lemma chart_unchart (e : Plan≃ₗᵢ[ℝ]Plan) (C : CartBody) : chartBody e (unchart e C)=C := by
  apply SetLike.ext'; change coords e '' ((coords e).symm '' _) = _; simp

lemma chart_volume (e : Plan≃ₗᵢ[ℝ]Plan) (K:PlanBody) : volume (chartBody e K:Set Cart)=volume (K:Set Plan) := by
  have h:=(coords_preserving e).measure_preimage (s:=(chartBody e K:Set Cart)) (chartBody e K).isClosed.measurableSet.nullMeasurableSet
  change volume ((coords e) ⁻¹' (coords e '' (K:Set Plan)))=volume (chartBody e K:Set Cart) at h
  simpa [(coords e).injective.preimage_image] using h.symm

lemma chart_disk {R:ℝ} (hR:0≤R) (e : Plan≃ₗᵢ[ℝ]Plan) (K:PlanBody) :
    (chartBody e K : Set Cart)⊆cartDisk R ↔ (K:Set Plan)⊆closedBall (0:Plan) R := by
  constructor
  · intro h p hp
    have H:=show (coords e p).1^2+(coords e p).2^2≤R^2 from h ⟨p,hp,rfl⟩
    rw [coords_norm] at H; exact mem_closedBall_zero_iff.mpr ((sq_le_sq₀ (norm_nonneg _) hR).mp H)
  · rintro h _ ⟨p,hp,rfl⟩; change (coords e p).1^2+(coords e p).2^2≤R^2
    rw [coords_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp (h hp)) 2

/-- Lower triangular matrix in genuine planar product coordinates. -/
def triLin (a d:ℝ) : Cart→ₗ[ℝ]Cart := (LinearMap.fst ℝ ℝ ℝ).prod (a • (LinearMap.fst ℝ ℝ ℝ)+d • (LinearMap.snd ℝ ℝ ℝ))

lemma triLin_det (a d:ℝ) : LinearMap.det (triLin a d)=d := by
  rw [←LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [triLin,LinearMap.toMatrix_apply,Module.Basis.coe_finTwoProd_repr]

/-- In a rotating chord frame, (x,y)↦(x,a x+d y+b). -/
def triParam (C : Plan≃L[ℝ]Cart) (a d b:ℝ) : AffParam :=
  (C.symm.toContinuousLinearMap.comp ((triLin a d).toContinuousLinearMap.comp C.toContinuousLinearMap),C.symm (0,b))

lemma tri_apply (C : Plan≃L[ℝ]Cart) (a d b:ℝ) (p:Plan) :
    C (affApply (triParam C a d b) p)=((C p).1,a*(C p).1+d*(C p).2+b) := by
  simp [affApply,triParam,triLin]

lemma tri_det (C : Plan≃L[ℝ]Cart) (a d b:ℝ) : (triParam C a d b).1.det=d :=
  (LinearMap.det_conj (triLin a d) C.symm.toLinearEquiv).trans (triLin_det a d)

def axisReflect : Plan≃ₗᵢ[ℝ]Plan := (ℝ ∙ (EuclideanSpace.single (0:Fin 2) (1:ℝ))).reflection

def chartReflect (e : Plan≃ₗᵢ[ℝ]Plan) : Plan≃ₗᵢ[ℝ]Plan := (e.trans axisReflect).trans e.symm

lemma axisReflect_cart (p:Plan) : cartCoords (axisReflect p)=((cartCoords p).1,-(cartCoords p).2) := by
  change (axisReflect p 0,axisReflect p 1)=(p 0,-p 1)
  rw [axisReflect,Submodule.reflection_singleton_apply]
  ext <;> simp [EuclideanSpace.inner_single_left]; ring

lemma reflect_cart (e : Plan≃ₗᵢ[ℝ]Plan) (p:Plan) : coords e (chartReflect e p)=((coords e p).1,-(coords e p).2) := by
  simpa [coords,chartReflect] using axisReflect_cart (e p)

/-- Computing both the value at zero and the linear action recovers affine
map parameters; this permits determinant transport without a matrix basis
change for the midpoint. -/
private lemma param_ext (P Q : AffParam) (h : ∀x,affApply P x=affApply Q x) : P=Q := by
  have t:P.2=Q.2:=by simpa [affApply] using (h 0)
  apply Prod.ext _ t
  apply ContinuousLinearMap.ext; intro x
  have v:=h x; unfold affApply at v; rw [t] at v; exact add_right_cancel v

lemma half_reflection_shear (e : Plan≃ₗᵢ[ℝ]Plan) (k l:ℝ) (P : AffParam) :
    midParam P (composeParam (orthParam (chartReflect e)) (composeParam (triParam (coords e) (2*k) (-1) (2*l)) P))=
      composeParam (triParam (coords e) (-k) 1 (-l)) P := by
  apply param_ext; intro p
  apply (coords e).injective
  simp only [mid_apply,compose_apply,orth_apply,map_smul,map_add,reflect_cart,tri_apply]
  apply Prod.ext <;> simp <;> ring

lemma oblique_chart_symmetry (e : Plan≃ₗᵢ[ℝ]Plan) (B : PlanBody) (k l:ℝ)
    (h : oblique k l '' (chartBody e B : Set Cart)=(chartBody e B:Set Cart)) :
    affImage (triParam (coords e) (2*k) (-1) (2*l)) B=B := by
  apply SetLike.ext'; apply (coords e).injective.image_injective
  change coords e '' (affApply _ '' (B:Set Plan)) = coords e '' (B:Set Plan)
  calc _ = oblique k l '' (chartBody e B:Set Cart) := by
          rw [image_image,show (chartBody e B:Set Cart)=coords e '' (B:Set Plan) from rfl,image_image]
          congr 1; funext p; rw [tri_apply]; unfold oblique; ext <;> simp; ring
       _ = _ := h

/-- For an actual oblique affine midpoint reflection the midpoint determinant
hypothesis of `optimal_oblique_reflection_is_orthogonal` is now proved. -/
theorem minimizing_body_axis_symmetric {R:ℝ} (K:PlanBody) (ha:0<bodyVolume K) (P:AffParam)
    (hp:P∈orbitParams R K) (hmin:∀Q∈orbitParams R K,frameMoment K P≤frameMoment K Q)
    (e : Plan≃ₗᵢ[ℝ]Plan) (k l:ℝ)
    (hF:oblique k l '' (chartBody e (affImage P K):Set Cart)=(chartBody e (affImage P K):Set Cart)) :
    ∀ x∈affImage P K,chartReflect e x∈affImage P K := by
  let r:=chartReflect e; let F:=triParam (coords e) (2*k) (-1) (2*l)
  have hf:|F.1.det|=1:=by simp [F,tri_det]
  have he:=oblique_chart_symmetry e (affImage P K) k l hF
  have hm:|(midParam P (composeParam (orthParam r) (composeParam F P))).1.det|=1:=by
    rw [show midParam P (composeParam (orthParam r) (composeParam F P))=_ from half_reflection_shear e k l P,
      compose_det,tri_det,one_mul,hp.1]
  have h:=optimal_oblique_reflection_is_orthogonal K ha P hp hmin r F hf he hm
  intro x hx
  have hFx:affApply F x∈affImage P K:=he ▸ (show affApply F x∈affImage F (affImage P K) from ⟨x,hx,rfl⟩)
  have hrr (p:Plan) : r (r p)=p:=by
    apply (coords e).injective; simp [r,reflect_cart]
  have id:=congrArg r (h x hx)
  rw [hrr] at id
  exact id ▸ hFx

#print axioms minimizing_body_axis_symmetric
end
end KiwiLean.S0004.Global
