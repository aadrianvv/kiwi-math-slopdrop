module

public import KiwiLean.SpeyerP2bcSupport.P2cRankSixElevenReduction

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped Classical ENat BigOperators
variable {E : Type} [Fintype E]

structure FiveShore (M : Matroid E) (C D : Set E) where
  S : Set E
  sc : S⊆C
  card : S.ncard=2
  short : M.IsCircuit (D∪S)
  long : M.IsCircuit (D∪(C\S))
  all : ∀ J,M.IsCircuit J→J⊆C∪D→J=C ∨ J=D∪S ∨ J=D∪(C\S)

theorem fiveShore_exists {M : Matroid E} {C D : Set E}
    (hC : M.IsCircuit C) (hD : (M ／ C).IsCircuit D) (hI : M.Indep D)
    (hMax : ∀ J,M.IsCircuit J→J.ncard≤ C.ncard) (h5 : C.ncard=5) (d2 : D.ncard=2) :
    Nonempty (FiveShore M C D) := by
  obtain ⟨S,T,hd,hU,hs,_,h₁,h₂,H⟩ :=
    five_circuit_crossing_split M hC hD (fun h=> h.not_indep hI) hMax h5 d2
  have E₀ : C\S=T := by rw [←hU,union_sdiff_cancel_left hd.inter_eq.subset]
  exact ⟨⟨S,hU ▸ subset_union_left,hs,h₁,E₀.symm ▸ h₂,fun J hJ hj=> by rw [E₀]; exact H J hJ hj⟩⟩

omit [Fintype E] in
theorem FiveShore.isCircuit_options {M : Matroid E} {C D X : Set E} (s : FiveShore M C D)
    (h : X=s.S ∨ X=C\s.S) : M.IsCircuit (D∪X) := h.elim (fun h=> h.symm ▸ s.short) (fun h=> h.symm ▸ s.long)

omit [Fintype E] in
theorem FiveShore.options_subset {M : Matroid E} {C D X : Set E} (s : FiveShore M C D)
    (h : X=s.S ∨ X=C\s.S) : X⊆C := h.elim (fun h=> h.symm ▸ s.sc) (fun h=> h.symm ▸ sdiff_subset)

end KiwiLean.Speyer.Structure.Cells
