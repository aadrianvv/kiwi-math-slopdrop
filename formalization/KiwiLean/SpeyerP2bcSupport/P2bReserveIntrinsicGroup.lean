module

public import KiwiLean.SpeyerP2bcSupport.P2bReserveIntrinsic
public import KiwiLean.SpeyerP2bcSupport.P2bReserveBalancedInvariant

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem nonempty_ground_chart (X : Set E) (hX : X.Nonempty) :
    ∃ (n : ℕ) (f : Fin (n+1) ↪ E),range f=X := by
  classical
  let : Fintype X := Fintype.ofFinite _
  let n := Fintype.card X-1
  let : Nonempty X := hX.to_subtype
  have H : 0<Fintype.card X := Fintype.card_pos
  have nX : n+1=Fintype.card X := by dsimp [n]; omega
  let q : Fin (n+1) ≃ X := (finCongr nX).trans (Fintype.equivFin X).symm
  let f : Fin (n+1) ↪ E := q.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have rg : range f=X := by
    change range (Subtype.val ∘ q)=X
    rw [range_comp,q.surjective.range_eq,image_univ,Subtype.range_coe]
  exact ⟨n,f,rg⟩

theorem intrinsicReserve_nonzero_expected (M : Matroid E) (hM : M.E.Nonempty)
    (hn : ∀ i∈M.E,M.IsNonloop i) (hp : intrinsicReserve M ≠ 0) :
    zRank (diagonalDilworth M hn) M.E=2*zRank M M.E-1 := by
  obtain ⟨n,f,hf⟩ := nonempty_ground_chart M.E hM
  rw [intrinsicReserve_eq_chart M f hf hn] at hp
  exact chart_nonzero_reserve_expected M f hf hn hp

theorem intrinsicReserve_tight_eq (M : Matroid E) {X : Set E}
    (hX : X⊆M.E) (hXn : X.Nonempty)
    (hn : ∀ i∈M.E,M.IsNonloop i) (hp : intrinsicReserve M≠0)
    (hT : rankDeficit M X=rankDeficit M M.E) :
    intrinsicReserve M=intrinsicReserve (M ↾ X) := by
  obtain ⟨n,f,hf⟩ := nonempty_ground_chart M.E (hXn.mono hX)
  obtain ⟨m,g,hg⟩ := nonempty_ground_chart X hXn
  have hD := intrinsicReserve_nonzero_expected M (hXn.mono hX) hn hp
  have hNX : ∀ i∈(M ↾ X).E,(M ↾ X).IsNonloop i :=
    fun i hi=>restrict_isNonloop_iff.mpr ⟨hn _ (hX hi),hi⟩
  rw [intrinsicReserve_eq_chart M f hf hn,intrinsicReserve_eq_chart (M ↾ X) g hg hNX]
  exact reserve_tight_restrict_eq M f hf hX hXn g hg hn hD hT

theorem intrinsicReserve_balanced_eq (M : Matroid E) (hm : CircuitConnected M)
    {F H : Set E} (hFn : F.Nonempty) (hFH : F⊆H) (hHE : H⊆M.E)
    (hNL : ∀ e∈(M ↾ H).E,(M ↾ H).IsNonloop e)
    (hBal : ∀ X ⊆ H\F,zCard X≤2*zRank ((M ↾ H) ／ F) X)
    (hBalEq : ∀ X ⊆ H\F,zCard X=2*zRank ((M ↾ H) ／ F) X →
      zRank ((M ↾ H) ／ F) X + zRank ((M ↾ H) ／ F) ((H\F)\X) =
        zRank ((M ↾ H) ／ F) (H\F))
    (hSpl : zRank (M ／ F) (H\F)+zRank (M ／ F) (M.E\H)=zRank (M ／ F) (M ／ F).E)
    (hTot : zCard (H\F)=2*zRank ((M ↾ H) ／ F) (H\F))
    (hp : intrinsicReserve (M ↾ F)≠0) :
    intrinsicReserve (M ↾ H)=intrinsicReserve (M ↾ F) := by
  obtain ⟨n,f,hf⟩ := nonempty_ground_chart H (hFn.mono hFH)
  obtain ⟨m,g,hg⟩ := nonempty_ground_chart F hFn
  have hh (i : E) (hi : i∈(M ↾ F).E) : (M ↾ F).IsNonloop i :=
    restrict_isNonloop_iff.mpr ⟨(restrict_isNonloop_iff.mp (hNL i (hFH hi))).1,hi⟩
  rw [intrinsicReserve_eq_chart (M ↾ F) g hg hh] at hp
  rw [intrinsicReserve_eq_chart (M ↾ H) f hf hNL,intrinsicReserve_eq_chart (M ↾ F) g hg hh]
  exact balanced_extension_reserve_eq M hm hFn hFH hHE f hf g hg hNL hBal hBalEq hSpl hTot hp

#print axioms intrinsicReserve_tight_eq
#print axioms intrinsicReserve_balanced_eq
end KiwiLean.Speyer.Structure.Cells
