import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! Continuum rather than path clipping. In a compact Hausdorff connected
space, a continuous height spanning two levels admits a compact connected
subcontinuum inside the closed strip meeting both levels. This is the
input for robust *compact* quad comparisons; path connectivity is never
assumed for the percolation crossing witness. -/
noncomputable section
open Set TopologicalSpace
namespace KiwiLean.R404.GPSContinuum

theorem clopen_separation {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A B : Set X} (ca : IsClosed A) (cb : IsClosed B)
    (no : ∀ a ∈ A, ∀ b ∈ B, b ∉ connectedComponent a) :
    ∃ C : Set X, IsClopen C ∧ A ⊆ C ∧ Disjoint C B := by
  let q : X → ConnectedComponents X := ConnectedComponents.mk
  have cq : Continuous q := ConnectedComponents.continuous_coe
  have ad : q '' A ⊆ (q '' B)ᶜ := by
    rintro z ⟨a,ha,rfl⟩ ⟨b,hb,e⟩
    exact no a ha b hb (ConnectedComponents.coe_eq_coe'.mp e)
  obtain ⟨C,cC,hA,hB⟩ := exists_clopen_of_closed_subset_open
    (ca.isCompact.image cq).isClosed (cb.isCompact.image cq).isClosed.isOpen_compl ad
  exact ⟨q ⁻¹' C,cC.preimage cq, fun a ha => hA (mem_image_of_mem q ha),
    Set.disjoint_left.mpr (fun x hx hb => (hB hx) (mem_image_of_mem q hb))⟩

theorem strip_component {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PreconnectedSpace X] {f : X → ℝ} (hf : Continuous f) {a b : ℝ} (ab : a < b)
    (lo : ∃ x, f x ≤ a) (hi : ∃ x, b ≤ f x) :
    ∃ K : Set X, IsCompact K ∧ IsConnected K ∧ K ⊆ f ⁻¹' Icc a b ∧
      (∃ x ∈ K, f x = a) ∧ (∃ x ∈ K, f x = b) := by
  let band : Set X := f ⁻¹' Icc a b
  have closedBand : IsClosed band := isClosed_Icc.preimage hf
  let : CompactSpace band := isCompact_iff_compactSpace.mp closedBand.isCompact
  let A : Set band := {x | f x.val = a}
  let B : Set band := {x | f x.val = b}
  have cA : IsClosed A := isClosed_eq (hf.comp continuous_subtype_val) continuous_const
  have cB : IsClosed B := isClosed_eq (hf.comp continuous_subtype_val) continuous_const
  have across : ∃ u ∈ A, ∃ v ∈ B, v ∈ connectedComponent u := by
    by_contra! h
    obtain ⟨C,hC,AC,DB⟩ := clopen_separation cA cB h
    let L : Set X := {x | f x ≤ a} ∪ (Subtype.val '' C)
    let H : Set X := {x | b ≤ f x} ∪ (Subtype.val '' Cᶜ)
    have cL : IsClosed L := (isClosed_le hf continuous_const).union
      (hC.isClosed.isCompact.image continuous_subtype_val).isClosed
    have cH : IsClosed H := (isClosed_le continuous_const hf).union
      (hC.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
    have dis : Disjoint L H := by
      apply Set.disjoint_left.mpr
      rintro x (le|⟨u,hu,rfl⟩) (ge|⟨v,hv,ev⟩)
      · exact ab.not_ge (ge.trans le)
      · subst x
        exact hv (AC (le.antisymm v.property.1))
      · exact Set.disjoint_left.mp DB hu (u.property.2.antisymm ge)
      · exact hv ((Subtype.ext ev : v = u).symm ▸ hu)
    have cover (x : X) : x ∈ L ∨ x ∈ H := by
      by_cases l : f x ≤ a
      · exact Or.inl (Or.inl l)
      by_cases h : b ≤ f x
      · exact Or.inr (Or.inl h)
      let u : band := ⟨x,(not_le.mp l).le,(not_le.mp h).le⟩
      by_cases s : u ∈ C
      · exact Or.inl (Or.inr ⟨u,s,rfl⟩)
      · exact Or.inr (Or.inr ⟨u,s,rfl⟩)
    have compl : Lᶜ = H := by
      ext x
      exact ⟨fun hl => (cover x).resolve_left hl,fun hh hl => Set.disjoint_left.mp dis hl hh⟩
    have opL : IsOpen L := isClosed_compl_iff.mp (compl ▸ cH)
    obtain ⟨l,hl⟩ := lo
    obtain ⟨u,hu⟩ := hi
    have eq := IsClopen.eq_univ (s:=L) ⟨cL,opL⟩ ⟨l,Or.inl hl⟩
    exact Set.disjoint_left.mp dis (eq ▸ mem_univ u) (Or.inl hu)
  obtain ⟨u,hu,v,hv,comp⟩ := across
  exact ⟨Subtype.val '' connectedComponent u,isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
    fun _ ⟨k,_,e⟩ => e ▸ k.property, ⟨u.val,mem_image_of_mem _ mem_connectedComponent,hu⟩,
    ⟨v.val,mem_image_of_mem _ comp,hv⟩⟩

#print axioms clopen_separation
#print axioms strip_component
end KiwiLean.R404.GPSContinuum
