module

public import KiwiLean.SpeyerP2bcSupport.P2bFreeMarkedFaces
public import KiwiLean.SpeyerP2bcSupport.P2bGValuation

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set Polynomial
open scoped Classical BigOperators Polynomial
variable {E : Type} [Fintype E]

def basisChartLinear {F : Type} (e : F ≃ E) : (E→ℝ)→ₗ[ℝ](F→ℝ) where
  toFun x := x ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype E] in
theorem basePolytope_equiv_comap {F : Type} (e : F≃E) (M : Matroid E) (hg : M.E=univ) :
    basisChartLinear e '' matroidBasePolytope M=matroidBasePolytope (M.comap e) := by
  classical
  unfold matroidBasePolytope
  rw [LinearMap.image_convexHull]
  congr 1
  have B (D : Set F) : (M.comap e).IsBase D ↔ M.IsBase (e '' D) := by
    rw [comap_isBase_iff,hg,preimage_univ,image_univ,e.range_eq_univ]
    simp [e.injective.injOn,←hg,isBasis_ground_iff]
  have v (U : Set E) : basisChartLinear e (baseVector U)=baseVector (e ⁻¹' U) := by
    funext j
    rfl
  ext x
  constructor
  · rintro ⟨_,⟨D,hD,rfl⟩,rfl⟩
    rw [v]
    refine ⟨e ⁻¹' D,(B _).mpr ?_,rfl⟩
    simpa [e.surjective.image_preimage]
  · rintro ⟨D,hD,rfl⟩
    refine ⟨baseVector (e '' D),⟨_,(B _).mp hD,rfl⟩,?_⟩
    rw [v,e.injective.preimage_image]

theorem actualG_signed_indicator_valuation_general {I : Type*} [Fintype I]
    (M : Matroid E) (hM : M.E=univ) (N : I→Matroid E)
    (hN : ∀ i,(N i).E=univ) (hsize : 2≤Fintype.card E)
    (hc : cleanGround M) (hcn : ∀ i,cleanGround (N i))
    (h : ∀ x, indicator (matroidBasePolytope M) x=
      ∑ i,(-1:ℚ)^(circuitComponentCount M+circuitComponentCount (N i)) *
        indicator (matroidBasePolytope (N i)) x) :
    actualG M=∑ i,actualG (N i) := by
  classical
  let n := Fintype.card E-2
  have hs : n+2=Fintype.card E := by omega
  let e : Fin (n+2)≃E := Fintype.equivOfCardEq (by simpa using hs)
  let T := standardCharacters (n+2)
  have ht := standardCharacters_injective (n+2)
  have er (Q : Matroid E) (hQ : Q.E=univ) : Set.range e=Q.E := by rw [hQ,e.range_eq_univ]
  have cl (Q : Matroid E) (hQ : Q.E=univ) (hQc : cleanGround Q) :
      ∀ i, ¬(Q.comap e).IsColoop i := fun i=>
    (chart_coloop Q e e.injective (er Q hQ) i).not.mpr (hQc _ (hQ ▸ mem_univ _)).2
  have hI (Q : Matroid E) (hQ : Q.E=univ) (x : Fin (n+2)→ℝ) :
      indicator (matroidBasePolytope (Q.comap e)) x =
        indicator (matroidBasePolytope Q) (x ∘ e.symm) := by
    have H : x∈matroidBasePolytope (Q.comap e) ↔ x ∘ e.symm ∈ matroidBasePolytope Q := by
      rw [←basePolytope_equiv_comap e Q hQ]
      constructor
      · rintro ⟨y,hy,rfl⟩
        have E' : basisChartLinear e y ∘ e.symm=y := by ext j; simp [basisChartLinear,Function.comp_def]
        rwa [E']
      · intro hx
        refine ⟨_,hx,?_⟩
        ext j; simp [basisChartLinear,Function.comp_def]
    simp only [indicator,H]
  have hH := classicalH_indicator_valuation T ht (M.comap e) (chart_ground M e (er M hM))
    (fun i=>(N i).comap e) (fun i=>chart_ground (N i) e (er (N i) (hN i))) _
    (cl M hM hc) (fun i=>cl (N i) (hN i) (hcn i))
    (fun x=>by simp_rw [hI M hM,fun i=>hI (N i) (hN i)]; exact h (x ∘ e.symm))
  simp_rw [←actualH_eq_chart M e e.injective (er M hM) hc T ht,
    ←fun i=>actualH_eq_chart (N i) e e.injective (er (N i) (hN i)) (hcn i) T ht] at hH
  have norm (Q : Matroid E) (hQ : Q.E=univ) (hQclean : cleanGround Q) :
      actualG Q=gFromH (circuitComponentCount Q) (actualH Q) := by
    have inst : Nonempty E := Fintype.card_pos_iff.mp (by omega)
    rw [actualG,ite_eq_right (hQ.symm ▸ Set.univ_nonempty.ne_empty),ite_eq_left hQclean]
  ext j
  simp only [finsetSum_coeff,norm M hM hc,fun i=>norm (N i) (hN i) (hcn i),gFromH_coeff]
  have Cj := congrArg (fun u : ℝ[X]=>u.coeff j) hH
  simp only [finsetSum_coeff,coeff_C_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one] at Cj
  rw [Cj,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_assoc,←pow_add]
  have H (k : ℕ) : (-1:ℝ)^(k+k)=1 := by rw [←two_mul,pow_mul]; norm_num
  have eq : circuitComponentCount M+j+(circuitComponentCount M+circuitComponentCount (N i))=
      (circuitComponentCount M+circuitComponentCount M)+(circuitComponentCount (N i)+j) := by omega
  rw [eq,pow_add,H,one_mul]

#print axioms actualG_signed_indicator_valuation_general
end KiwiLean.Speyer.Structure.Penultimate
