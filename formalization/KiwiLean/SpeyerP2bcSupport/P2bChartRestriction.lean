module

public import KiwiLean.SpeyerP2bcSupport.P2bTropicalRestrict
public import KiwiLean.SpeyerP2aFullSupport.SpeyerGroundChart

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical

theorem tropical_label_comap_chart {E : Type*} {n : ℕ} (M : Matroid E) (f : Fin n→E)
    (hg : range f=M.E) (p w : E→ℝ) (i : Fin n) :
    i∈tropicalLabel (M.comap f) (w∘f) (p∘f) ↔ f i∈tropicalLabel M w p := by
  have H : f '' higherCoordinates (M.comap f) (w∘f) (p∘f) i =
      higherCoordinates M w p (f i) := by
    ext x
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨by rw [←hg]; exact mem_range_self j,hj.2⟩
    · intro h
      have hx : x∈range f := hg.symm ▸ h.1
      obtain ⟨j,rfl⟩ := hx
      exact ⟨j,⟨by rw [chart_ground M f hg]; trivial,h.2⟩,rfl⟩
  change (i∈(M.comap f).E ∧ i∉(M.comap f).closure _) ↔
    (f i∈M.E ∧ f i∉M.closure _)
  rw [comap_closure_eq,H,chart_ground M f hg,mem_preimage]
  have hi : f i∈M.E := hg ▸ mem_range_self i
  simp [hi]

theorem chart_extend_scores {E : Type*} {n : ℕ} (f : Fin n→E)
    (hf : Function.Injective f) (p : Fin n→ℝ) :
    ∃ q : E→ℝ, q∘f=p := by
  refine ⟨fun x=>if hx : x∈range f then p hx.choose else 0,?_⟩
  funext i
  have hi : f i∈range f := mem_range_self i
  rw [Function.comp_apply,dite_eq_left hi]
  exact congrArg p (hf hi.choose_spec)

#print axioms tropical_label_comap_chart
end KiwiLean.Speyer.Structure.Penultimate
