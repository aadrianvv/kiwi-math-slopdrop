module

public import KiwiLean.SpeyerP2bcSupport.P2bCapSubdivision
public import KiwiLean.SpeyerP2aFullSupport.SpeyerComponents

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Fintype E]

noncomputable def directionAxis (i : E) (x : E) : ℝ := if x=i then 1 else 0

def basePolyDirection (M : Matroid E) : Submodule ℝ (E→ℝ) :=
  (affineSpan ℝ (matroidBasePolytope M)).direction

omit [Fintype E] in
theorem circuit_axis_difference_in_basePolyDirection (M : Matroid E) {C : Set E}
    (hC : M.IsCircuit C) {i j : E} (hi : i∈C) (hj : j∈C) :
    directionAxis i-directionAxis j ∈ basePolyDirection M := by
  classical
  by_cases eq : i=j
  · simp [eq]
  obtain ⟨B,hB,hinc⟩ := (hC.sdiff_singleton_indep hi).exists_isBase_superset
  have E' : C⊆insert i B := by
    intro x hx
    by_cases h : x=i
    · simp [h]
    · exact mem_insert_of_mem _ (hinc ⟨hx,h⟩)
  have ni : i∉B := by
    intro hiB
    exact hC.not_indep (hB.indep.subset (by simpa [hiB] using E'))
  have hjB : j∈B := hinc ⟨hj,fun hj1=>eq (mem_singleton_iff.mp hj1).symm⟩
  have hCeq := hC.eq_fundCircuit_of_subset hB.indep E'
  have hc : i∈M.closure B := hB.closure_eq.symm ▸ hC.subset_ground hi
  have hin := (hB.indep.mem_fundCircuit_iff hc ni).mp (hCeq ▸ hj)
  have hU : M.IsBase (insert i (B\{j})) :=
    by rw [insert_sdiff_singleton_comm (show i≠j from eq)]; exact hB.exchange_isBase_of_indep' hjB ni hin
  have mb : baseVector B ∈ affineSpan ℝ (matroidBasePolytope M) :=
    subset_affineSpan ℝ _ (subset_convexHull ℝ _ ⟨B,hB,rfl⟩)
  have mu : baseVector (insert i (B\{j})) ∈ affineSpan ℝ (matroidBasePolytope M) :=
    subset_affineSpan ℝ _ (subset_convexHull ℝ _ ⟨_,hU,rfl⟩)
  have K := AffineSubspace.vsub_mem_direction mu mb
  have eqv : baseVector (insert i (B\{j}))-baseVector B=directionAxis i-directionAxis j := by
    funext x
    by_cases iE : x=i
    · subst x; simp [baseVector,directionAxis,ni,eq]
    by_cases jE : x=j
    · subst x; simp [baseVector,directionAxis,hjB,iE]
    · simp [baseVector,directionAxis,iE,jE]
  rw [←eqv]
  exact K

def circuitQuot (M : Matroid E) := Quotient (circuitSetoid M)

noncomputable def circuitLabel (M : Matroid E) (hg : M.E=univ) (e : E) : circuitQuot M :=
  Quotient.mk _ ⟨e,hg ▸ mem_univ e⟩

theorem circuitLabel_surjective (M : Matroid E) (hg : M.E=univ) :
    Function.Surjective (circuitLabel M hg) := by
  intro q
  induction q using Quotient.inductionOn
  rename_i x
  exact ⟨x.val,rfl⟩

theorem circuitLabel_axis_difference (M : Matroid E) (hg : M.E=univ) {i j : E}
    (h : circuitLabel M hg i=circuitLabel M hg j) :
    directionAxis i-directionAxis j ∈ basePolyDirection M := by
  change Quotient.mk (circuitSetoid M) (⟨i,hg ▸ mem_univ i⟩ : M.E) =
    Quotient.mk (circuitSetoid M) (⟨j,hg ▸ mem_univ j⟩ : M.E) at h
  rcases Quotient.exact h with e|⟨C,hC,hi,hj⟩
  · have eq := congrArg Subtype.val e
    change i=j at eq
    simp [eq]
  · exact circuit_axis_difference_in_basePolyDirection M hC hi hj

theorem base_inter_circuitComponent (M : Matroid E) (hg : M.E=univ) {B : Set E}
    (hB : M.IsBase B) (q : circuitQuot M) :
    M.IsBasis (B∩circuitLabel M hg ⁻¹' {q}) (circuitLabel M hg ⁻¹' {q}) := by
  apply (hB.indep.inter_right _).isBasis_of_subset_of_subset_closure inter_subset_right
  intro i hi
  by_cases h : i∈B
  · exact M.subset_closure (X:=B∩circuitLabel M hg ⁻¹' {q}) (inter_subset_left.trans hB.subset_ground) ⟨h,hi⟩
  let C := M.fundCircuit i B
  have hc : M.IsCircuit C := hB.fundCircuit_isCircuit (hg ▸ mem_univ i) h
  have ci : i∈C := M.mem_fundCircuit i B
  refine M.closure_subset_closure (show C\{i}⊆B∩circuitLabel M hg ⁻¹' {q} from ?_)
    (hc.mem_closure_sdiff_singleton_of_mem ci)
  rintro j ⟨hj,hn⟩
  have H := M.fundCircuit_subset_insert i B hj
  refine ⟨(mem_insert_iff.mp H).resolve_left (by simpa using hn),?_⟩
  have eq : circuitLabel M hg j=circuitLabel M hg i := by
    apply Quotient.sound
    exact Or.inr ⟨C,hc,hj,ci⟩
  simpa only [mem_preimage,mem_singleton_iff,eq] using hi

theorem polytope_circuitComponent_mass (M : Matroid E) (hg : M.E=univ)
    {x : E→ℝ} (hx : x∈matroidBasePolytope M) (q : circuitQuot M) :
    subsetMass x (circuitLabel M hg ⁻¹' {q})=zRank M (circuitLabel M hg ⁻¹' {q}) := by
  classical
  let F := circuitLabel M hg ⁻¹' {q}
  obtain ⟨I,_,w,v,_,sw,hv,eq⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have H (i : I) : subsetMass (v i) F=zRank M F := by
    obtain ⟨B,hB,e⟩ := hv i
    rw [←e,subsetMass_baseVector,zRank_eq_zCard_of_basis (base_inter_circuitComponent M hg hB q)]
  change subsetMass x F=zRank M F
  rw [←eq]
  calc
    _ = ∑ i,w i * subsetMass (v i) F := by
      unfold subsetMass
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i∈F <;> simp [h]
    _ = _ := by simp only [H,←Finset.sum_mul,sw,one_mul]

noncomputable def componentMassLinear (M : Matroid E) (hg : M.E=univ) :
    (E→ℝ) →ₗ[ℝ] (circuitQuot M→ℝ) where
  toFun x q := subsetMass x (circuitLabel M hg ⁻¹' {q})
  map_add' u v := by
    funext q
    simp only [subsetMass,Pi.add_apply,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : circuitLabel M hg i=q <;> simp [h]
  map_smul' c v := by
    funext q
    simp only [subsetMass,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : circuitLabel M hg i=q <;> simp [h]

theorem componentMassLinear_surjective (M : Matroid E) (hg : M.E=univ) :
    Function.Surjective (componentMassLinear M hg) := by
  classical
  let L := circuitLabel M hg
  let r (q : circuitQuot M) := (circuitLabel_surjective M hg q).choose
  have hr (q : circuitQuot M) : L (r q)=q := (circuitLabel_surjective M hg q).choose_spec
  intro u
  let x (i : E) := if i=r (L i) then u (L i) else 0
  refine ⟨x,?_⟩
  funext q
  change (∑ i, if i∈L ⁻¹' {q} then x i else 0)=u q
  refine (Finset.sum_eq_single (r q) ?_ ?_).trans ?_
  · intro j _ hj
    by_cases h : L j=q
    · simp [x,h,hj]
    · simp [h]
  · simp
  · simp [hr,x]

theorem basePolyDirection_eq_ker (M : Matroid E) (hg : M.E=univ) :
    basePolyDirection M = LinearMap.ker (componentMassLinear M hg) := by
  classical
  let L := circuitLabel M hg
  let r (q : circuitQuot M) := (circuitLabel_surjective M hg q).choose
  have hr (q : circuitQuot M) : L (r q)=q := (circuitLabel_surjective M hg q).choose_spec
  apply le_antisymm
  · rw [basePolyDirection,direction_affineSpan,vectorSpan_def,Submodule.span_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change x - y ∈ (componentMassLinear M hg).ker
    rw [LinearMap.mem_ker, map_sub]
    funext q
    have H := polytope_circuitComponent_mass M hg hx q
    have J := polytope_circuitComponent_mass M hg hy q
    simp [componentMassLinear,H,J]
  · intro x hx
    have hsum (q : circuitQuot M) : (∑ i,if L i=q then x i else 0)=0 := by
      have H := congrFun (LinearMap.mem_ker.mp hx) q
      simpa [componentMassLinear,subsetMass,L] using H
    have e : (∑ i,x i • (directionAxis i-directionAxis (r (L i)))) = x := by
      funext j
      simp only [Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
      have e1 : ∑ i,x i * directionAxis i j = x j := by
        rw [Finset.sum_eq_single j]
        · simp [directionAxis]
        · intro i _ h; simp [directionAxis,Ne.symm h]
        · simp
      have e2 : ∑ i,x i * directionAxis (r (L i)) j = 0 := by
        by_cases k : j=r (L j)
        · rw [←hsum (L j)]
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : L i=L j
          · rw [show directionAxis (r (L i)) j=1 from by rw [h]; exact ite_eq_left k,ite_eq_left h,mul_one]
          · have hn : j≠r (L i) := fun h' => h ((congrArg L h').trans (hr _)).symm
            simp [directionAxis,h,hn]
        · apply Finset.sum_eq_zero
          intro i _
          have hn : j≠r (L i) := fun h' => k (h'.trans (congrArg r ((congrArg L h').trans (hr _))).symm)
          simp [directionAxis,hn]
      rw [e1,e2,sub_zero]
    rw [←e]
    exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _
      (circuitLabel_axis_difference M hg (hr (L i)).symm)

theorem basePolyDirection_finrank (M : Matroid E) (hg : M.E=univ) :
    Module.finrank ℝ (basePolyDirection M)+circuitComponentCount M=Fintype.card E := by
  have h := (componentMassLinear M hg).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (componentMassLinear_surjective M hg),
    finrank_top,←basePolyDirection_eq_ker M hg] at h
  let finite : Finite (circuitQuot M) := Finite.of_surjective _ (circuitLabel_surjective M hg)
  let ft : Fintype (circuitQuot M) := Fintype.ofFinite _
  rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card] at h
  have eq : Fintype.card (circuitQuot M)=circuitComponentCount M := Nat.card_eq_fintype_card.symm
  rw [eq] at h
  omega

#print axioms basePolyDirection_finrank
#print axioms polytope_circuitComponent_mass
#print axioms circuitLabel_axis_difference
end KiwiLean.Speyer.Structure.Penultimate
