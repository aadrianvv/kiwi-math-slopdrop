module

public import KiwiLean.SpeyerP2bcSupport.P2bTropicalFacetRealization
public import KiwiLean.SpeyerP2bcSupport.P2bChartExterior

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

theorem bool_tag_card {E : Type*} [Fintype E] (T : Finset (Bool×E)) :
    T.card = (Finset.univ.filter (fun i=>(true,i)∈T ∨ (false,i)∈T)).card +
      (Finset.univ.filter (fun i=>(true,i)∈T ∧ (false,i)∈T)).card := by
  let A : Finset E := Finset.univ.filter (fun i=>(true,i)∈T)
  let B : Finset E := Finset.univ.filter (fun i=>(false,i)∈T)
  let ft : E ↪ Bool×E := ⟨fun i=>(true,i),fun _ _ h=>congrArg Prod.snd h⟩
  let ff : E ↪ Bool×E := ⟨fun i=>(false,i),fun _ _ h=>congrArg Prod.snd h⟩
  have E' : T=A.map ft∪B.map ff := by
    ext ⟨b,i⟩
    simp only [Finset.mem_union,Finset.mem_map]
    change (b,i)∈T ↔ (∃ j∈A,(true,j)=(b,i)) ∨ ∃ j∈B,(false,j)=(b,i)
    cases b <;> simp [A,B]
  have D : Disjoint (A.map ft) (B.map ff) := by
    rw [Finset.disjoint_left]
    rintro ⟨b,i⟩ ha hb
    rcases Finset.mem_map.mp ha with ⟨p,hp,e⟩
    rcases Finset.mem_map.mp hb with ⟨q,hq,f⟩
    have H := congrArg Prod.fst (e.trans f.symm)
    change true=false at H
    cases H
  have U : (Finset.univ.filter (fun i=>(true,i)∈T ∨ (false,i)∈T))=A∪B := by
    ext i; simp [A,B]
  have I : (Finset.univ.filter (fun i=>(true,i)∈T ∧ (false,i)∈T))=A∩B := by
    ext i; simp [A,B]
  rw [U,I,Finset.card_union_add_card_inter,E',Finset.card_union_of_disjoint D,
    Finset.card_map,Finset.card_map]

theorem rawChart_profile_covers_and_basis {n : ℕ} (M : Matroid (Fin n)) (hg : M.E=univ)
    (hN : ∀ i∈M.E,M.IsNonloop i) (w₁ w₂ l u : Fin n→ℝ)
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i)) (i : RawTropicalProfiles w₁ w₂ l u) :
    let D := diagonalDilworth M hN
    let T := rawChartTag M w₁ w₂ l u i
    T.card≤n+D.eRank.toNat ∧
      (T.card=n+D.eRank.toNat →
        ∃ B, D.IsBase B ∧ (T : Set (Bool×Fin n))=activityFacet M hN
          (baseScore (fun i=>w₁ i-w₂ i)) B) := by
  intro D T
  let p := i.property.1.choose
  let A := tropicalLabel M w₁ p
  let B := tropicalLabel M w₂ p
  have EQ (x : Bool×Fin n) : x∈T ↔ x.2∈tropicalLabel M (if x.1 then w₁ else w₂) p :=
    rawChartTag_exact M w₁ w₂ l u i i.property.1.choose_spec x
  have U : (Finset.univ.filter (fun j=>(true,j)∈T ∨ (false,j)∈T) : Set (Fin n)) = A∪B := by
    ext j; simp [EQ,A,B]
  have I : (Finset.univ.filter (fun j=>(true,j)∈T ∧ (false,j)∈T) : Set (Fin n)) = A∩B := by
    ext j; simp [EQ,A,B]
  have c := bool_tag_card T
  have cU : (Finset.univ.filter (fun j=>(true,j)∈T ∨ (false,j)∈T)).card=(A∪B).ncard := by
    rw [←Set.ncard_coe_finset,U]
  have cI : (Finset.univ.filter (fun j=>(true,j)∈T ∧ (false,j)∈T)).card=(A∩B).ncard := by
    rw [←Set.ncard_coe_finset,I]
  have c' : T.card = (Finset.univ.filter (fun j=>(true,j)∈T ∨ (false,j)∈T)).card +
      (Finset.univ.filter (fun j=>(true,j)∈T ∧ (false,j)∈T)).card := by
    convert c using 3 <;> (ext j; simp)
  have cc := c'.trans (congrArg₂ (·+·) cU cI)
  have ind : D.Indep (A∩B) := (diagonalDilworth_indep _ _ _).mpr
    (tropical_double_is_dilworth_independent M w₁ w₂ p hgen)
  have bdU : (A∪B).ncard≤n := by simpa using ncard_le_ncard (subset_univ (A∪B))
  have bdI : (A∩B).ncard≤D.eRank.toNat := by
    obtain ⟨J,hJ,hSub⟩ := ind.exists_isBase_superset
    have h : D.eRank.toNat=J.ncard := by rw [←hJ.encard_eq_eRank]; rfl
    rw [h]
    exact ncard_le_ncard hSub
  refine ⟨by omega,fun he=>?_⟩
  have full : A∪B=M.E := by
    rw [hg]
    by_contra hn
    have H := Set.ncard_lt_ncard ((subset_univ (A∪B)).ssubset_of_ne hn)
    rw [ncard_univ, Nat.card_fin] at H
    omega
  have base : D.IsBase (A∩B) := by
    rw [←isBasis_ground_iff]
    apply basis_of_indep_card_eq ind ind.subset_ground Subset.rfl
    simp only [zRank,zCard_ncard,eRk_ground]
    exact_mod_cast (show (A∩B).ncard=D.eRank.toNat by omega)
  refine ⟨A∩B,base,?_⟩
  have H := realized_basis_flag_eq_facet M hN w₁ w₂ p hgen base rfl full
  rw [←H]
  ext ⟨b,j⟩
  cases b <;> exact EQ (_,j)

#print axioms rawChart_profile_covers_and_basis
end KiwiLean.Speyer.Structure.Cells
