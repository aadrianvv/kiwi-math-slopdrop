import KiwiLean.Nill.Wave1_1TangentStep

open Set
namespace KiwiLean.Wave1_1

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

abbrev ActiveIndex (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) :=
  {i : I // l i x = b i}

def tangentLineality (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) : Submodule ℝ E :=
  ⨅ i : ActiveIndex l b x, (l i).ker

theorem tangentLineality_eq_direction (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    {x : E} (hx : x ∈ halfspacePolytope l b) :
    tangentLineality l b x = vectorSpan ℝ (activeFace l b (halfspacePolytope l b) x) := by
  have H := activeFace_vectorSpan_section l b (0 : E →ₗ[ℝ] ℝ) 0
    (show x ∈ halfspacePolytope l b ∩ {x | (0 : E →ₗ[ℝ] ℝ) x = 0} from ⟨hx,rfl⟩)
  simp [tangentLineality] at *
  exact H.symm

noncomputable def tangentHeight (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) (W : Submodule ℝ E) :
    W →ₗ[ℝ] ℝ :=
  open Classical in -∑ i : ActiveIndex l b x, (l i).comp W.subtype

def tangentCone (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) (W : Submodule ℝ E) : Set W :=
  {z | ∀ i : ActiveIndex l b x, l i (z:E) ≤ 0}

def faceFigure (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) (W : Submodule ℝ E) : Set W :=
  tangentCone l b x W ∩ {z | tangentHeight l b x W z = 1}

theorem tangentHeight_pos (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) (W : Submodule ℝ E)
    (hW : Disjoint (tangentLineality l b x) W) {z : W}
    (hz : z ∈ tangentCone l b x W) (hn : z ≠ 0) : 0 < tangentHeight l b x W z := by
  classical
  have hs : tangentHeight l b x W z = ∑ i : ActiveIndex l b x, -(l i (z:E)) := by
    simp [tangentHeight,LinearMap.sum_apply,Finset.sum_neg_distrib]
  rw [hs]
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => neg_nonneg.mpr (hz i)))
  intro H
  have hzero (i : ActiveIndex l b x) : l i (z:E) = 0 := by
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => neg_nonneg.mpr (hz j))).mp
      H.symm i (Finset.mem_univ _)
    exact neg_eq_zero.mp he
  have hL : (z:E) ∈ tangentLineality l b x := (Submodule.mem_iInf _).mpr hzero
  have hc : (z:E) ∈ tangentLineality l b x ⊓ W := ⟨hL,z.property⟩
  rw [hW.eq_bot,Submodule.mem_bot] at hc
  exact hn (Subtype.ext hc)

/-- The link slice of the transverse tangent cone is bounded, since its
height is strictly positive on the compact unit directions. -/
theorem faceFigure_bounded [FiniteDimensional ℝ E]
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) (W : Submodule ℝ E)
    (hW : Disjoint (tangentLineality l b x) W) :
    ∃ R : ℝ, ∀ z ∈ faceFigure l b x W, ‖z‖ ≤ R := by
  classical
  let h := tangentHeight l b x W
  let T := tangentCone l b x W
  let K := Metric.sphere (0 : W) 1 ∩ T
  have hclosed : IsClosed T := by
    rw [show T = ⋂ i : ActiveIndex l b x, {z : W | l i (z:E) ≤ 0} by ext; simp [T,tangentCone]]
    exact isClosed_iInter (fun i => isClosed_le ((l i).comp W.subtype).continuous_of_finiteDimensional continuous_const)
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right hclosed
  have normed_in_K (z : W) (hz : z ∈ T) (hn : z ≠ 0) : ‖z‖⁻¹ • z ∈ K := by
    refine ⟨?_,?_⟩
    · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
    · intro i
      change l i ((‖z‖⁻¹ : ℝ) • (z:E)) ≤ 0
      rw [map_smul,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hz i)
  by_cases hnK : K.Nonempty
  · obtain ⟨q,hq,hqmin⟩ := hK.exists_isMinOn hnK h.continuous_of_finiteDimensional.continuousOn
    have hq0 : q ≠ 0 := by
      intro he
      have H : q ∈ Metric.sphere (0 : W) 1 := hq.1
      simp [he] at H
    have hqp : 0 < h q := tangentHeight_pos l b x W hW hq.2 hq0
    refine ⟨(h q)⁻¹,fun z hz => ?_⟩
    have he : h z = 1 := hz.2
    have hz0 : z ≠ 0 := by intro hh; simp [hh] at he
    have hf : h q ≤ h ((‖z‖⁻¹ : ℝ) • z) := hqmin (normed_in_K z hz.1 hz0)
    rw [map_smul,smul_eq_mul,he,mul_one] at hf
    exact (le_inv_comm₀ (norm_pos_iff.mpr hz0) hqp).mpr hf
  · refine ⟨0,fun z hz => ?_⟩
    have he : h z = 1 := hz.2
    have hz0 : z ≠ 0 := by intro hh; simp [hh] at he
    exact (hnK ⟨_,normed_in_K z hz.1 hz0⟩).elim

theorem faceFigure_euler [FiniteDimensional ℝ E]
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) (W : Submodule ℝ E)
    (hW : Disjoint (tangentLineality l b x) W)
    (hn : (faceFigure l b x W).Nonempty) : faceEulerSum (faceFigure l b x W) = 1 := by
  let A := ActiveIndex l b x
  let ls (i : A) := (l i).comp W.subtype
  have he : tangentCone l b x W = halfspacePolytope ls 0 := rfl
  obtain ⟨l',b',h⟩ := section_Hrep ls 0 (tangentHeight l b x W) 1
  have hf : halfspacePolytope l' b' = faceFigure l b x W := by
    rw [h,faceFigure,he]
  rw [← hf]
  exact faceEulerSum_bounded_H_polytope _ l' b' (hf ▸ faceFigure_bounded l b x W hW) (hf ▸ hn) rfl

/-- Project a point outside the bottom face along its lineality, then
normalize its remaining direction to obtain a point of the face figure.
The projected point keeps precisely its old tight constraints among
those active at the bottom face. -/
theorem outside_face_projected_to_figure
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) {x : E} (_hx : x ∈ halfspacePolytope l b)
    (W : Submodule ℝ E) (hW : IsCompl (tangentLineality l b x) W)
    {y : E} (hy : y ∈ halfspacePolytope l b)
    (hyn : y ∉ activeFace l b (halfspacePolytope l b) x) :
    ∃ z ∈ faceFigure l b x W, ∀ i : ActiveIndex l b x, l i y = b i ↔ l i (z:E) = 0 := by
  let U := tangentLineality l b x
  have hw : y-x ∈ U ⊔ W := by rw [hW.sup_eq_top]; trivial
  obtain ⟨a,ha,z,hz,hEq⟩ := Submodule.mem_sup.mp hw
  have hLa (i : ActiveIndex l b x) : l i a = 0 := (Submodule.mem_iInf _).mp ha i
  have hΔ (i : ActiveIndex l b x) : l i z = l i y-b i := by
    have H := congrArg (l i) hEq
    rw [map_add,map_sub,hLa i,zero_add,i.property] at H
    exact H
  let q : W := ⟨z,hz⟩
  have hq : q ∈ tangentCone l b x W := fun i => by
    change l i z ≤ 0
    rw [hΔ]
    exact sub_nonpos.mpr (hy i)
  have hq0 : q ≠ 0 := by
    intro H
    apply hyn
    refine ⟨hy,fun i hi => ?_⟩
    have hz0 : z = 0 := congrArg (fun w : W => (w:E)) H
    have H' := hΔ ⟨i,hi⟩
    rwa [hz0,map_zero,eq_comm,sub_eq_zero] at H'
  let θ := tangentHeight l b x W q
  have hθ : 0 < θ := tangentHeight_pos l b x W hW.disjoint hq hq0
  refine ⟨θ⁻¹ • q,⟨?_,?_⟩,fun i => ?_⟩
  · intro i
    change l i (θ⁻¹ • z) ≤ 0
    rw [map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hθ.le) (hq i)
  · change tangentHeight l b x W (θ⁻¹ • q) = 1
    rw [map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hθ.ne'
  · change l i y = b i ↔ l i (θ⁻¹ • z) = 0
    rw [map_smul,smul_eq_mul,hΔ i,mul_eq_zero,or_iff_right (inv_ne_zero hθ.ne'),sub_eq_zero]

/-- Conversely, every direction in the face figure lifts back to a
nonbottom point of the original polytope without adding tight supports. -/
theorem figure_point_lifts_to_tight_signature
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) {x : E} (hx : x ∈ halfspacePolytope l b)
    (W : Submodule ℝ E) {z : W} (hz : z ∈ faceFigure l b x W) :
    ∃ y ∈ halfspacePolytope l b,
      y ∉ activeFace l b (halfspacePolytope l b) x ∧
      ∀ i : I, l i y = b i ↔ l i x = b i ∧ l i (z:E) = 0 := by
  obtain ⟨ε,_,hy,hEq⟩ := tangent_cone_exact_step l b hx (fun i hi => hz.1 ⟨i,hi⟩)
  refine ⟨x+ε • (z:E),hy,?_,hEq⟩
  intro H
  have H' (i : ActiveIndex l b x) : l i (z:E) = 0 :=
    ((hEq i).mp (H.2 i i.property)).2
  have h : tangentHeight l b x W z = 0 := by
    classical
    simp [tangentHeight,LinearMap.sum_apply,H']
  exact zero_ne_one (h.symm.trans hz.2)

#print axioms outside_face_projected_to_figure
#print axioms figure_point_lifts_to_tight_signature
#print axioms faceFigure_bounded
#print axioms faceFigure_euler
end KiwiLean.Wave1_1
