module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerChartNaturality
public import KiwiLean.SpeyerP2aFullSupport.SpeyerSeriesActualClean

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped Classical
variable {E : Type*} [Finite E] {m n : ℕ}

set_option maxHeartbeats 800000 in
theorem actual_seriesH_chart (L R : Matroid E) (f : Fin (m+n+1) → E)
    (hf : Function.Injective f) (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (hL : L.E = range (f ∘ pivotIndexLeft p r)) (hR : R.E = range (f ∘ pivotIndexRight q r))
    (H : L.E ∩ R.E = {f r}) (hp : ¬L.IsColoop (f r)) (hq : ¬R.IsColoop (f r))
    (hm : 1 ≤ m) (hn : 1 ≤ n) (cL : cleanGround L) (cR : cleanGround R)
    (cK : cleanGround ((seriesJoin L R (f r) H hp hq) ／ {f r})) :
    let S := seriesJoin L R (f r) H hp hq
    actualH S = actualH (S ／ {f r}) := by
  intro S
  let j := f ∘ pivotIndexLeft p r
  let k := f ∘ pivotIndexRight q r
  let M := L.comap j
  let N := R.comap k
  have hj := hf.comp (pivotIndexLeft_inj p r)
  have hk := hf.comp (pivotIndexRight_inj q r)
  have gM := chart_ground L j hL.symm
  have gN := chart_ground R k hR.symm
  have cM := chart_clean L j hj hL.symm cL
  have cN := chart_clean R k hk hR.symm cR
  have u := cM p (gM ▸ mem_univ p)
  have v := cN q (gN ▸ mem_univ q)
  have LH : pivotMatLeft M p r = L.comap f := chart_factor_map L f hf ⟨_,pivotIndexLeft_inj p r⟩ hL
  have RH : pivotMatRight N q r = R.comap f := chart_factor_map R f hf ⟨_,pivotIndexRight_inj q r⟩ hR
  let S₀ := gluedSeries M N gM gN p q r u.2 v.2
  let P₀ := gluedParallel M N gM gN p q r u.1 v.1
  have HL : L.E ⊆ range f := hL ▸ range_comp_subset_range _ _
  have HR : R.E ⊆ range f := hR ▸ range_comp_subset_range _ _
  have H0 : S₀ = S.comap f := by
    have hh := pivotMat_inter M N gM gN p q r
    have np := pivotMatLeft_notColoop M p r u.2
    have nq := pivotMatRight_notColoop N q r v.2
    change seriesJoin (pivotMatLeft M p r) (pivotMatRight N q r) r hh np nq = _
    revert hh np nq
    rw [LH,RH]
    intro hh np nq
    exact (comap_series_cut L R f hf HL HR r H hp hq hh np nq).symm
  have hS : range f = S.E := by
    rw [seriesJoin_ground,hL,hR,range_comp,range_comp,←image_union,pivot_index_range_union,image_univ]
  have hNS : S.IsNonloop (f r) := by
    apply (chart_nonloop S f r).mp
    rw [←H0]
    exact gluedSeries_nonloop M N gM gN p q r u.2 v.2 u.1
  have CK : S₀ ／ {r} = (S ／ {f r}).comap f := by
    rw [H0,comap_contract_pivot S f hf hS.ge r hNS]
  have cS := seriesJoin_clean L R (f r) H cL cR hp hq
  have cS₀ : cleanGround S₀ := H0 ▸ chart_clean S f hf hS cS
  have cP₀ : cleanGround P₀ :=
    parallelJoin_clean _ _ r _ (clean_mapEmbedding M ⟨_,pivotIndexLeft_inj p r⟩ cM)
      (clean_mapEmbedding N ⟨_,pivotIndexRight_inj q r⟩ cN) _ _
  let f₀ := f ∘ r.succAbove
  have hf₀ := hf.comp (Fin.succAbove_right_injective (p:=r))
  have hK : range f₀ = (S ／ {f r}).E := by
    change range (f ∘ r.succAbove) = _
    rw [range_comp, Fin.range_succAbove, contract_ground, ←hS, ←image_univ]
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,mem_univ _,rfl⟩,fun e => hi (hf e)⟩
    · rintro ⟨⟨i,_,rfl⟩,hne⟩
      exact ⟨i,fun e => hne (congrArg f e),rfl⟩
  have cD : cleanGround (S₀ ／ {r}) := by
    intro i hi
    rw [CK] at hi ⊢
    have e : f i∈(S ／ {f r}).E := hi
    have c := cK _ e
    refine ⟨(chart_nonloop _ f i).mpr c.1,?_⟩
    intro hcol
    obtain ⟨X,hX,hx⟩ := exists_base_avoiding c.2
    have hxE := image_preimage_eq_of_subset (hX.subset_ground.trans (hK.symm ▸ range_comp_subset_range _ _))
    exact hx (hcol.mem_of_isBase ((comap_base_range_iff _ _ hf
      (hK.symm ▸ range_comp_subset_range _ _) _).mpr (hxE.symm ▸ hX)))
  have F := (pivot_actualH_identity p q r M N gM gN u.2 v.2 u.1 v.1 hm hn cM cN cS₀ cP₀ cD).1
  have Hs : actualH S₀ = actualH S := by
    let T := standardCharacters (m+n+1)
    apply pvToBi_injective
    rw [←axisBi_eq_actualH (by omega) S₀ (gluedSeries_ground M N gM gN p q r u.2 v.2)
      cS₀ T (standardCharacters_injective _),H0,
      axisBi_eq_actualH_chart (by omega) S f hf hS cS T (standardCharacters_injective _)]
  have Hd : actualH (S₀ ／ {r}) = actualH (S ／ {f r}) := by
    let T := pivotCharacter r ∘ r.succAbove
    have ht := (pivotCharacter_inj r).comp (Fin.succAbove_right_injective (p:=r))
    have hg := glued_contraction_ground p q r M N gM gN u.2 v.2
    apply pvToBi_injective
    rw [←axisBi_eq_actualH_chart (by omega) (S₀ ／ {r}) r.succAbove
      Fin.succAbove_right_injective hg.symm cD T ht,CK]
    have J : ((S ／ {f r}).comap f).comap r.succAbove = (S ／ {f r}).comap f₀ := by
      apply Matroid.ext_indep (by rfl)
      intro X _
      simp only [comap_indep_iff, hf.injOn, Fin.succAbove_right_injective.injOn, and_true]
      rw [←image_comp]
      exact (and_iff_left (show InjOn f₀ X from hf₀.injOn)).symm
    rw [J]
    exact axisBi_eq_actualH_chart (by omega) _ f₀ hf₀ hK cK T ht
  exact Hs.symm.trans (F.trans Hd)

#print axioms actual_seriesH_chart
end KiwiLean.Speyer.Structure
