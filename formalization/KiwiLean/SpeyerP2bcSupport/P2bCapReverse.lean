module

public import KiwiLean.SpeyerP2bcSupport.P2bCapZero

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type*}

theorem mem_eligible_cap_hull_iff (F : Set E) (S : Matroid (Option F))
    (T : Matroid (Option (Fᶜ : Set E))) (z : Option E → ℝ) :
    z ∈ convexHull ℝ (eligibleCapVertices F S T) ↔
      ∃ (u : Option F→ℝ) (v : Option (Fᶜ : Set E)→ℝ),
        u∈matroidBasePolytope S ∧ v∈matroidBasePolytope T ∧
        u none+v none≤1 ∧ capCoordinateInclusion F u + capCoordinateInclusion Fᶜ v=z := by
  classical
  constructor
  · intro hz
    obtain ⟨I,_,w,a,hw,sw,ha,eq⟩ := mem_convexHull_iff_exists_fintype.mp hz
    choose X Y hX hY noBoth ea using ha
    let u : Option F→ℝ := ∑ i,w i • baseVector (X i)
    let v : Option (Fᶜ : Set E)→ℝ := ∑ i,w i • baseVector (Y i)
    refine ⟨u,v,?_,?_,?_,?_⟩
    · exact mem_convexHull_of_exists_fintype w (fun i=>baseVector (X i)) hw sw
        (fun i=>⟨X i,hX i,rfl⟩) rfl
    · exact mem_convexHull_of_exists_fintype w (fun i=>baseVector (Y i)) hw sw
        (fun i=>⟨Y i,hY i,rfl⟩) rfl
    · simp only [u,v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,←Finset.sum_add_distrib,←mul_add]
      calc
        _ ≤ ∑ i,w i*1 := Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (by
          by_cases h : none∈X i <;> by_cases k : none∈Y i <;> simp_all [baseVector]) (hw i)
        _ = 1 := by simpa using sw
    · simp only [u,v,map_sum,map_smul,←Finset.sum_add_distrib,←smul_add,←ea,eq]
  · rintro ⟨u,v,hu,hv,hm,rfl⟩
    exact matroidCap_mem_eligible_hull F S T u v hu hv hm

theorem basePolytope_coordinate_nonneg {E : Type*} {N : Matroid E} {x : E→ℝ}
    (hx : x∈matroidBasePolytope N) (e : E) : 0 ≤ x e := by
  classical
  obtain ⟨I,_,w,v,hw,_,hv,eq⟩ := mem_convexHull_iff_exists_fintype.mp hx
  rw [←eq,Finset.sum_apply]
  apply Finset.sum_nonneg
  intro i _
  obtain ⟨B,hB,eB⟩ := hv i
  rw [←eB,Pi.smul_apply,smul_eq_mul]
  exact mul_nonneg (hw i) (by unfold baseVector; split <;> norm_num)

theorem basePolytope_mass_ground {E : Type*} [Fintype E] {N : Matroid E} {x : E→ℝ}
    (hx : x∈matroidBasePolytope N) :
    subsetMass x univ = zRank N N.E := by
  classical
  obtain ⟨I,_,w,v,_,sw,hv,eq⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have H (i : I) : subsetMass (v i) univ=zRank N N.E := by
    obtain ⟨B,hB,e⟩ := hv i
    change N.IsBase B at hB
    rw [←e,subsetMass_baseVector,inter_univ, zRank_eq_zCard_of_basis hB.isBasis_ground]
  rw [←eq]
  calc
    _ = ∑ i,w i * subsetMass (v i) univ := by
      simp only [subsetMass,mem_univ,ite_true,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by simp only [H,←Finset.sum_mul,sw,one_mul]

#print axioms mem_eligible_cap_hull_iff
#print axioms basePolytope_mass_ground
end KiwiLean.Speyer.Structure.Penultimate
