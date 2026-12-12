module

public import KiwiLean.SpeyerP2bcSupport.P2bTropicalConvex
public import KiwiLean.SpeyerP2bcSupport.P2bDilworthTight
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

theorem tropical_injective_labels_indep (M : Matroid E) (w p : E→ℝ) {S : Set E}
    (hs : S⊆tropicalLabel M w p) (hin : InjOn (fun i=>p i+w i) S) :
    M.Indep S := by
  by_contra hn
  obtain ⟨C,hCS,hC⟩ := ((not_indep_iff (hs.trans (fun _ h=>h.1))).mp hn).exists_isCircuit_subset
  let F := (Set.toFinite C).toFinset
  have H (i : E) : i∈F ↔ i∈C := Set.Finite.mem_toFinset _
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image F (fun i=>p i+w i)
    (by simpa only [F,Set.Finite.toFinset_nonempty] using hC.nonempty)
  have he := (H i).mp hi
  have Hspan := (hC.sdiff_singleton_isBasis he).subset_closure he
  have Hsubset : C\{i}⊆higherCoordinates M w p i := by
    intro j hj
    have Hle := hm j ((H j).mpr hj.1)
    have Hne : p i+w i≠p j+w j :=
      fun q => hj.2 ((hin (hCS he) (hCS hj.1) q).symm)
    exact ⟨hC.subset_ground hj.1,lt_of_le_of_ne Hle Hne⟩
  exact (hs (hCS he)).2 (M.closure_subset_closure Hsubset Hspan)

theorem tropical_label_values_bound (M : Matroid E) (w p : E→ℝ) {S : Set E}
    (hs : S⊆tropicalLabel M w p) :
    zCard ((fun i=>p i+w i) '' S)≤zRank M S := by
  let f := fun i=>p i+w i
  obtain ⟨U,hU,hbij⟩ := exists_subset_bijOn S f
  change zCard (f '' S)≤zRank M S
  rw [←hbij.image_eq,zCard_ncard,hbij.injOn.ncard_image]
  change zCard U≤zRank M S
  exact indep_card_le_rank (tropical_injective_labels_indep M w p (hU.trans hs) hbij.injOn) hU

/-- Use a spanning tree's dimension bound without constructing that tree.
Subtract one common anchor from both levels of every labelled edge. -/
theorem tropical_two_levels_card_bound (a b : E→ℝ) {X : Set E} (hX : X.Nonempty)
    (hd : LinearIndependent ℚ (fun i : X=>a i.val-b i.val)) :
    zCard X+1≤zCard (a '' X)+zCard (b '' X) := by
  let U := a '' X∪b '' X
  obtain ⟨i,hi⟩ := hX
  let v := a i
  have hv : v∈U := Or.inl (mem_image_of_mem a hi)
  let V := (fun x : ℝ=>x-v) '' (U\{v})
  have hfinite : V.Finite := ((Set.toFinite (a '' X)).union (Set.toFinite (b '' X))).sdiff.image _
  let N := Submodule.span ℚ V
  have hN (x : ℝ) (hx : x∈U) : x-v∈N := by
    by_cases h : x=v
    · simp [h]
    · exact Submodule.subset_span (mem_image_of_mem _ ⟨hx,h⟩)
  let f : X→ℝ := fun i=>a i.val-b i.val
  have H : Set.range f⊆N := by
    rintro _ ⟨j,rfl⟩
    have H₁ := hN (a j.val) (Or.inl (mem_image_of_mem a j.property))
    have H₂ := hN (b j.val) (Or.inr (mem_image_of_mem b j.property))
    have J := N.sub_mem H₁ H₂
    change a j.val-b j.val∈N
    exact (show (a j.val-v)-(b j.val-v)=a j.val-b j.val by ring) ▸ J
  let : Fintype X := Fintype.ofFinite X
  have dim := finrank_span_eq_card (R:=ℚ) hd
  have hsub : Submodule.span ℚ (Set.range f) ≤ N := Submodule.span_le.mpr H
  let : Module.Finite ℚ N := FiniteDimensional.span_of_finite ℚ hfinite
  have bound := (Submodule.finrank_mono hsub).trans (finrank_span_le_ncard (R:=ℚ) V hfinite)
  have card : Fintype.card X=X.ncard := by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  change Module.finrank ℚ (Submodule.span ℚ (Set.range f)) ≤ V.ncard at bound
  rw [show Module.finrank ℚ (Submodule.span ℚ (Set.range f)) = Fintype.card X from dim,card] at bound
  have hV : V.ncard≤(U\{v}).ncard := Set.ncard_image_le (((Set.toFinite (a '' X)).union (Set.toFinite (b '' X))).sdiff)
  have hxU := ncard_sdiff_singleton_add_one hv
  have hUn : U.ncard≤(a '' X).ncard+(b '' X).ncard := Set.ncard_union_le _ _
  simp only [zCard_ncard]
  omega

theorem tropical_double_is_dilworth_independent (M : Matroid E) (w₁ w₂ p : E→ℝ)
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i)) :
    diagonalDilworthIndep M (tropicalLabel M w₁ p∩tropicalLabel M w₂ p) := by
  refine ⟨fun _ h=>h.1.1,?_⟩
  intro X hx hNon
  let a := fun i=>p i+w₁ i
  let b := fun i=>p i+w₂ i
  have eq : (fun i : X=>a i.val-b i.val)=(fun i : X=>w₁ i.val-w₂ i.val) := by funext i; dsimp [a,b]; ring
  have H := tropical_two_levels_card_bound a b hNon (eq.symm ▸ hgen.comp Subtype.val Subtype.val_injective)
  have V := tropical_label_values_bound M w₁ p (hx.trans inter_subset_left)
  have W := tropical_label_values_bound M w₂ p (hx.trans inter_subset_right)
  change zCard (a '' X)≤zRank M X at V
  change zCard (b '' X)≤zRank M X at W
  omega

#print axioms tropical_double_is_dilworth_independent
end KiwiLean.Speyer.Structure.Penultimate
