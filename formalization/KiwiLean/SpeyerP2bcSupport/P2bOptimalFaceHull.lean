module

public import KiwiLean.SpeyerP2bcSupport.P2bOptimalFaceMatroid
public import KiwiLean.SpeyerP2bcSupport.P2bActiveConvexSupport

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set Matroid
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

private theorem score_eq_coordinate (s : E→ℝ) (B : Set E) :
    baseScore s B=∑ i,s i*baseVector B i := by
  classical
  have K : (Set.toFinite B).toFinset=Finset.univ.filter (·∈B) := by ext i; simp
  unfold baseScore
  rw [K,Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _=>by by_cases h : i∈B <;> simp [h,baseVector]

private def scoreLinear (s : E → ℝ) : (E → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i,s i*x i
  map_add' u v := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_left_comm]

theorem maximizingFaceMatroid_polytope (M : Matroid E) (L : (E → ℝ) →ₗ[ℝ] ℝ)
    (x : E→ℝ) (B : Set E) (hB : M.IsBase B)
    (hmax : ∀ D,M.IsBase D→L (baseVector D)≤L (baseVector B)) :
    x∈matroidBasePolytope (maximizingFaceMatroid M (fun i=>L (directionAxis i))) ↔
      x∈matroidBasePolytope M ∧ L x=L (baseVector B) := by
  classical
  let s (i : E) := L (directionAxis i)
  have lin (y : E→ℝ) : L y=scoreLinear s y := by
    have H : y=∑ i,y i • directionAxis i := by
      funext j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp [directionAxis]
      · intro i _ h; simp [directionAxis,Ne.symm h]
      · simp
    conv_lhs => rw [H,map_sum]
    simp only [map_smul,scoreLinear,LinearMap.coe_mk,AddHom.coe_mk,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _=>mul_comm _ _
  have fB (D : Set E) : L (baseVector D)=baseScore s D :=
    (lin _).trans (score_eq_coordinate s D).symm
  have target (D : Set E) :
      (maximizingFaceMatroid M s).IsBase D ↔ M.IsBase D ∧ L (baseVector D)=L (baseVector B) := by
    change (M.IsBase D ∧ ∀ A,M.IsBase A→baseScore s A≤baseScore s D) ↔ _
    simp_rw [←fB]
    exact ⟨fun h=>⟨h.1,le_antisymm (hmax D h.1) (h.2 B hB)⟩,
      fun h=>⟨h.1,fun A hA=>h.2 ▸ hmax A hA⟩⟩
  change x∈matroidBasePolytope (maximizingFaceMatroid M s) ↔ _
  constructor
  · intro hx
    obtain ⟨I,_,w,v,hw,sw,hv,eq⟩ := mem_convexHull_iff_exists_fintype.mp hx
    have H (i : I) : v i∈matroidBaseVertices M ∧ L (v i)=L (baseVector B) := by
      obtain ⟨D,hD,e⟩ := hv i
      have hh := (target D).mp hD
      exact ⟨⟨D,hh.1,e⟩,e ▸ hh.2⟩
    refine ⟨mem_convexHull_of_exists_fintype w v hw sw (fun i=>(H i).1) eq,?_⟩
    rw [←eq,map_sum]
    simp only [map_smul,smul_eq_mul,fun i=>(H i).2,←Finset.sum_mul,sw,one_mul]
  · rintro ⟨hx,hxe⟩
    obtain ⟨I,_,w,v,hw,sw,hv,eq⟩ := mem_convexHull_iff_exists_fintype.mp hx
    have H (i : I) : L (v i)≤L (baseVector B) := by
      obtain ⟨D,hD,e⟩ := hv i
      exact e ▸ hmax D hD
    have E₀ : ∑ i,w i*L (v i)=L (baseVector B) := by
      rw [←hxe,←eq,map_sum]; simp
    have H' := (affine_active_convex_support Finset.univ w (fun i=>L (v i)) _
      (fun i _=>hw i) sw (fun i _=>H i)).mp E₀
    let u (i : I) := if 0<w i then v i else baseVector B
    refine mem_convexHull_of_exists_fintype w u hw sw ?_ ?_
    · intro i
      by_cases h : 0<w i
      · obtain ⟨D,hD,e⟩ := hv i
        exact ⟨D,(target D).mpr ⟨hD,e.symm ▸ H' i (Finset.mem_univ _) h⟩,by simp [u,h,e]⟩
      · exact ⟨B,(target B).mpr ⟨hB,rfl⟩,by simp [u,h]⟩
    · rw [←eq]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : 0<w i
      · simp [u,h]
      · have hz : w i=0 := by linarith [hw i]
        simp [hz]

#print axioms maximizingFaceMatroid_polytope
end KiwiLean.Speyer.Structure.Penultimate
