module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverAllocation

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Finite E]

theorem baseScore_union_disjoint (s : E→ℝ) {A B : Set E} (h : Disjoint A B) :
    baseScore s (A∪B)=baseScore s A+baseScore s B := by
  classical
  have E' : (Set.toFinite (A∪B)).toFinset=(Set.toFinite A).toFinset∪(Set.toFinite B).toFinset := by
    ext x; simp
  have hd : Disjoint (Set.toFinite A).toFinset (Set.toFinite B).toFinset := by
    simpa using h
  unfold baseScore
  rw [E',Finset.sum_union hd]

omit [Finite E] in
theorem base_disjointSum_union_explicit (L R : Matroid E) (hd : Disjoint L.E R.E)
    {U V : Set E} (hu : L.IsBase U) (hv : R.IsBase V) :
    (L.disjointSum R hd).IsBase (U∪V) := by
  have hu' : (U∪V)∩L.E=U := by
    ext x
    have H := (Set.disjoint_left.mp hd) (a:=x)
    have h₁ : x∈U→x∈L.E := fun h=>hu.subset_ground h
    have h₂ : x∈V→x∈R.E := fun h=>hv.subset_ground h
    simp only [mem_union,mem_inter_iff]
    tauto
  have hv' : (U∪V)∩R.E=V := by
    ext x
    have H := (Set.disjoint_left.mp hd) (a:=x)
    have h₁ : x∈U→x∈L.E := fun h=>hu.subset_ground h
    have h₂ : x∈V→x∈R.E := fun h=>hv.subset_ground h
    simp only [mem_union,mem_inter_iff]
    tauto
  exact disjointSum_isBase_iff.mpr ⟨hu'.symm ▸ hu,hv'.symm ▸ hv,
    union_subset_union hu.subset_ground hv.subset_ground⟩

theorem maximizing_disjointSum_iff (L R : Matroid E) (hd : Disjoint L.E R.E) (s : E→ℝ)
    {U V : Set E} (hu : L.IsBase U) (hv : R.IsBase V) :
    (maximizingFaceMatroid (L.disjointSum R hd) s).IsBase (U∪V) ↔
      (maximizingFaceMatroid L s).IsBase U ∧ (maximizingFaceMatroid R s).IsBase V := by
  have d : Disjoint U V := hd.mono hu.subset_ground hv.subset_ground
  have Hu := base_disjointSum_union_explicit L R hd hu hv
  change ((L.disjointSum R hd).IsBase (U∪V) ∧ ∀ B,(L.disjointSum R hd).IsBase B→
    baseScore s B≤baseScore s (U∪V)) ↔ _
  constructor
  · intro H
    constructor
    · refine ⟨hu,fun U' hu'=>?_⟩
      have K := H.2 _ (base_disjointSum_union_explicit L R hd hu' hv)
      rw [baseScore_union_disjoint s (hd.mono hu'.subset_ground hv.subset_ground),baseScore_union_disjoint s d] at K
      exact le_of_add_le_add_right K
    · refine ⟨hv,fun V' hv'=>?_⟩
      have K := H.2 _ (base_disjointSum_union_explicit L R hd hu hv')
      rw [baseScore_union_disjoint s (hd.mono hu.subset_ground hv'.subset_ground),baseScore_union_disjoint s d] at K
      exact le_of_add_le_add_left K
  · rintro ⟨hU,hV⟩
    refine ⟨Hu,fun W hW=>?_⟩
    obtain ⟨U',V',hu',hv',hd',rfl⟩ := hW.eq_union_image_of_disjointSum
    rw [baseScore_union_disjoint s hd',baseScore_union_disjoint s d]
    exact add_le_add (hU.2 _ hu') (hV.2 _ hv')

theorem expose_saturated_then_maximum (M : Matroid E) (D : Set E) (hD : D⊆M.E)
    (s : E→ℝ) :
    ∃ t : E→ℝ, ∀ U,(maximizingFaceMatroid M t).IsBase U ↔
      M.IsBase U ∧ M.IsBasis (U∩D) D ∧
        ∀ V,M.IsBase V → M.IsBasis (V∩D) D → baseScore s V≤baseScore s U := by
  classical
  obtain ⟨B,hB,hmax⟩ := optimal_base_exists M s
  obtain ⟨A,hA,hmax'⟩ := optimal_base_exists M (-s)
  have fneg (U : Set E) : baseScore (-s) U= -baseScore s U := by
    simp [baseScore,Finset.sum_neg_distrib]
  have hmin (U : Set E) (hU : M.IsBase U) : baseScore s A≤baseScore s U := by
    have H := hmax' U hU
    rw [fneg,fneg] at H
    linarith
  let k := 1+baseScore s B-baseScore s A
  let t (i : E) := s i+if i∈D then k else 0
  have pos : 0<k := by unfold k; linarith [hmax A hA]
  have L (U : Set E) : baseScore t U=baseScore s U+k*zCard (U∩D) := by
    unfold baseScore
    simp only [t,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero]
    rw [Finset.sum_const,nsmul_eq_mul]
    have K : (Set.toFinite (U∩D)).toFinset = (Set.toFinite U).toFinset.filter (·∈D) := by ext i; simp
    rw [←K,zCard_ncard,Set.ncard_eq_toFinset_card (U∩D) (Set.toFinite _)]
    push_cast
    ring
  have bound (U : Set E) (hU : M.IsBase U) : zCard (U∩D)≤zRank M D :=
    indep_card_le_rank (hU.indep.inter_right D) inter_subset_right
  have eq (U : Set E) (hU : M.IsBase U) : M.IsBasis (U∩D) D ↔ zCard (U∩D)=zRank M D :=
    ⟨fun h=>(zRank_eq_zCard_of_basis h).symm,
      basis_of_indep_card_eq (hU.indep.inter_right D) inter_subset_right hD⟩
  have cmp (U V : Set E) (hU : M.IsBase U) (hV : M.IsBase V)
      (u : M.IsBasis (U∩D) D) (v : ¬M.IsBasis (V∩D) D) :
      baseScore t V<baseScore t U := by
    have he := (eq U hU).mp u
    have lt : zCard (V∩D)+1≤zRank M D := by
      have K := bound V hV
      have hl := mt (eq V hV).mpr v
      omega
    have c : (zCard (V∩D):ℝ)+1≤zRank M D := by exact_mod_cast lt
    have H := mul_le_mul_of_nonneg_left c pos.le
    rw [L,L,he]
    have J := hmax V hV
    have O := hmin U hU
    unfold k at H pos ⊢
    linarith
  obtain ⟨D₀,hD₀⟩ := M.exists_isBasis D hD
  obtain ⟨V,hV,hDV⟩ := hD₀.indep.exists_isBase_superset
  have satV : M.IsBasis (V∩D) D := by
    apply (eq V hV).mpr
    have H := bound V hV
    have L : zCard D₀≤zCard (V∩D) :=
      Int.ofNat_le.mpr (ENat.toNat_le_toNat (encard_le_encard (subset_inter hDV hD₀.subset)) (finite_encard _))
    rw [←zRank_eq_zCard_of_basis hD₀] at L
    omega
  refine ⟨t,fun U=>?_⟩
  change (M.IsBase U ∧ ∀ V,M.IsBase V→baseScore t V≤baseScore t U) ↔ _
  constructor
  · intro ⟨hU,best⟩
    have su : M.IsBasis (U∩D) D := by
      by_contra hn
      exact (not_lt_of_ge (best V hV)) (cmp V U hV hU satV hn)
    refine ⟨hU,su,fun V' hV' sv=>?_⟩
    have H := best V' hV'
    rw [L,L,(eq U hU).mp su,(eq V' hV').mp sv] at H
    linarith
  · rintro ⟨hU,su,best⟩
    refine ⟨hU,fun V' hV'=>?_⟩
    by_cases sv : M.IsBasis (V'∩D) D
    · rw [L,L,(eq U hU).mp su,(eq V' hV').mp sv]
      linarith [best V' hV' sv]
    · exact (cmp U V' hU hV' su sv).le

#print axioms expose_saturated_then_maximum
#print axioms maximizing_disjointSum_iff
end KiwiLean.Speyer.Structure.Penultimate
