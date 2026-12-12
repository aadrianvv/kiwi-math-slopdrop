module

public import KiwiLean.SpeyerP2bcSupport.P2bFreeMarkedClean

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators
variable {E : Type} [Fintype E]

def oldActiveLabels (N : Matroid E) (C : Set E→Prop) (y : Option E→ℝ) : Set (Set E) :=
  {F | C F ∧ freeCapRegion (zRank N) C (subsetMass (fun i=>y (some i))) (y none) F}

theorem oldActiveLabels_nonempty (N : Matroid E) (C : Set E→Prop) (hAll : C (univ : Set E))
    (y : Option E→ℝ) : (oldActiveLabels N C y).Nonempty := by
  classical
  let S := (Finset.univ : Finset (Set E)).filter C
  have h : S.Nonempty := ⟨univ,by simp [S,hAll]⟩
  obtain ⟨F,hF,hmax⟩ := Finset.exists_max_image S (capValue (zRank N) (subsetMass (fun i=>y (some i))) (y none)) h
  exact ⟨F,(Finset.mem_filter.mp hF).2,fun G hG=>hmax G (by simp [S,hG])⟩

theorem oldActiveLabels_closed (N : Matroid E) (C : Set E→Prop) (hAll : C (univ : Set E))
    (cut : ModularCutAxioms (zRank N) C)
    (y : Option E→ℝ) (hy : y∈matroidBasePolytope (freeMarked N)) (hp : y none<1)
    {F G : Set E} (hF : F∈oldActiveLabels N C y) (hG : G∈oldActiveLabels N C y) :
    F∩G∈oldActiveLabels N C y ∧ F∪G∈oldActiveLabels N C y ∧
      zRank N F+zRank N G=zRank N (F∩G)+zRank N (F∪G) := by
  obtain ⟨_,hr,_,ht⟩ := freeMarked_point_conditions N y hy
  let x (i : E) := y (some i)
  let p := y none
  let v (X : Set E) := capValue (zRank N) (subsetMass x) p X
  have h0 : v univ=0 := by unfold v capValue; linarith
  have h0' : 0≤v F := h0 ▸ hF.2 univ hAll
  have e : v G=v F := le_antisymm (hF.2 G hG.1) (hG.2 F hF.1)
  obtain ⟨hi,hu,hm,hvi,hvu⟩ := active_cut_closed (zRank_submod N) cut (subsetMass x) p (v F)
    hp h0' (fun A B=>by rw [add_comm (subsetMass x (A∪B)) (subsetMass x (A∩B))]; exact subsetMass_modular x A B)
    hr hF.2 hF.1 hG.1 rfl e
  exact ⟨⟨hi,fun A hA=>hvi ▸ hF.2 A hA⟩,⟨hu,fun A hA=>hvu ▸ hF.2 A hA⟩,hm⟩

theorem oldActiveLabels_extrema (N : Matroid E) (C : Set E→Prop) (hAll : C (univ : Set E))
    (cut : ModularCutAxioms (zRank N) C)
    (y : Option E→ℝ) (hy : y∈matroidBasePolytope (freeMarked N)) (hp : y none<1) :
    ∃ F U, IsLeast (oldActiveLabels N C y) F ∧ IsGreatest (oldActiveLabels N C y) U := by
  classical
  let A := oldActiveLabels N C y
  let S := A.toFinite.toFinset
  have hS : S.Nonempty := by
    obtain ⟨X,hX⟩ := oldActiveLabels_nonempty N C hAll y
    exact ⟨X,(Set.Finite.mem_toFinset _).mpr hX⟩
  let f := S.inf' hS id
  let g := S.sup' hS id
  have hf : f∈A := Finset.inf'_mem A
    (fun X hX Y hY=>(oldActiveLabels_closed N C hAll cut y hy hp hX hY).1)
    S hS id (fun X hX=>(Set.Finite.mem_toFinset _).mp hX)
  have hg : g∈A := Finset.sup'_mem A
    (fun X hX Y hY=>(oldActiveLabels_closed N C hAll cut y hy hp hX hY).2.1)
    S hS id (fun X hX=>(Set.Finite.mem_toFinset _).mp hX)
  exact ⟨f,g,⟨hf,fun _ h=>Finset.inf'_le id ((Set.Finite.mem_toFinset _).mpr h)⟩,
    ⟨hg,fun _ h=>Finset.le_sup' id ((Set.Finite.mem_toFinset _).mpr h)⟩⟩

theorem oldActive_isFlat_of_positive_coordinates (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hg : N.E=univ)
    (y : Option E→ℝ) (hy : ∀ i,0<y (some i))
    {F : Set E} (hF : F∈oldActiveLabels N C y) : N.IsFlat F := by
  classical
  rw [isFlat_iff_closure_eq]
  have sub : F⊆N.closure F := N.subset_closure _ (hg ▸ subset_univ _)
  have he : zRank N (N.closure F)=zRank N F := by simp [zRank]
  have K := hF.2 (N.closure F) (cut.up sub hF.1)
  unfold capValue at K
  rw [he] at K
  apply subset_antisymm _ sub
  intro i hi
  by_contra hn
  let x (j : E) := y (some j)
  have U : insert i F⊆N.closure F := insert_subset hi sub
  have H := subsetMass_mono x (fun j=>(hy j).le) U
  have eq : subsetMass x (insert i F)=subsetMass x F+x i := by
    have J := subsetMass_modular x F {i}
    rw [Set.disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hn),union_singleton] at J
    have sn : subsetMass x {i}=x i := by unfold subsetMass; simp [eq_comm]
    rw [sn,show subsetMass x ∅=0 by simp [subsetMass],zero_add] at J
    exact J.symm
  rw [eq] at H
  linarith [hy i]

theorem active_nested_mass_diff (N : Matroid E) (C : Set E→Prop)
    (y : Option E→ℝ) {F G : Set E} (hF : F∈oldActiveLabels N C y)
    (hG : G∈oldActiveLabels N C y) (hFG : F⊆G) :
    subsetMass (fun i=>y (some i)) (G\F)=(zRank N G:ℝ)-zRank N F := by
  have eq := le_antisymm (hF.2 G hG.1) (hG.2 F hF.1)
  unfold capValue at eq
  have h := subsetMass_modular (fun i=>y (some i)) F (G\F)
  have u : F∪(G\F)=G := by
    ext x; simp only [mem_union,mem_sdiff]
    constructor
    · rintro (a|a)
      · exact hFG a
      · exact a.1
    · intro a
      by_cases k : x∈F
      · exact Or.inl k
      · exact Or.inr ⟨a,k⟩
  rw [Set.disjoint_iff_inter_eq_empty.mp disjoint_sdiff_right,u,
    show subsetMass (fun i=>y (some i)) ∅=0 by simp [subsetMass],zero_add] at h
  linarith

#print axioms oldActive_isFlat_of_positive_coordinates
#print axioms active_nested_mass_diff
#print axioms oldActiveLabels_extrema
end KiwiLean.Speyer.Structure.Penultimate
