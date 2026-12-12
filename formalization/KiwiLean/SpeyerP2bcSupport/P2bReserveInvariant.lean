module

public import KiwiLean.SpeyerP2bcSupport.P2bReserveSingleton
public import KiwiLean.SpeyerP2bcSupport.P2bReserveFreeChart
public import KiwiLean.SpeyerP2bcSupport.P2bTightReserveColoops

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem reserve_activity_chart_of_expected {n : ℕ} (M : Matroid E) (f : Fin (n+1) ↪ E)
    (hf : range f=M.E) (hn : ∀ i∈M.E,M.IsNonloop i)
    (w : E→ℝ) (hw : LinearIndependent ℚ w)
    (hexp : zRank (diagonalDilworth M hn) M.E=2*zRank M M.E-1) :
    rankTop (addFreePoint (M.comap f)) =
      Nat.card (oneSideBases M (diagonalDilworth M hn) (baseScore w) false) := by
  let L := M.comap f
  let D := diagonalDilworth M hn
  have lg : L.E=univ := chart_ground M f hf
  have hl (i : Fin (n+1)) : L.IsNonloop i :=
    (chart_nonloop M f i).mpr (hn (f i) (hf ▸ mem_range_self i))
  have hr : 1≤L.eRank.toNat := by
    have H := eRk_le_eRank L ({0} : Set (Fin (n+1)))
    rw [(hl 0).eRk_eq] at H
    exact ENat.toNat_le_toNat H (by rw [←eRk_ground]; exact finite_eRk _ _)
  let hnL : ∀ i∈L.E,L.IsNonloop i := fun i _=>hl i
  have dl : diagonalDilworth L hnL = D.comap f := chart_dilworth_eq_comap M f hf hn hnL
  have db : (diagonalDilworth L hnL).eRank.toNat = 2*L.eRank.toNat-1 := by
    rw [dl,chart_rank D f hf,chart_rank M f hf]
    have K : zRank D M.E=(D.eRank.toNat:ℤ) := by change zRank D D.E=_; simp [zRank,eRk_ground]
    have N : zRank M M.E=(M.eRank.toNat:ℤ) := by simp [zRank,eRk_ground]
    change zRank D M.E=2*zRank M M.E-1 at hexp
    rw [K,N] at hexp
    omega
  have base : rankTop (addFreePoint L) =
      Nat.card (oneSideBases L (diagonalDilworth L hnL) (baseScore (w ∘ f)) false) := by
    cases n with
    | zero => exact reserve_activity_fin_singleton L lg hnL _
    | succ n =>
      have h' : LinearIndependent ℚ (fun i=> (w ∘ f) i - (0 : Fin (n+2)→ℝ) i) := by
        simpa only [Pi.zero_apply,sub_zero] using hw.comp f f.injective
      simpa only [Pi.zero_apply,sub_zero] using
        reserve_activity_fin_of_expected L lg hnL (w ∘ f) 0 h' hr db
  rw [base]
  exact_mod_cast Nat.card_congr (chartOneSideEquiv M f hf hn hnL w
    (baseScore_injective_linIndependent w hw) false)

theorem reserve_eq_of_Dilworth_coloops {n m : ℕ} (M : Matroid E)
    (f : Fin (n+1) ↪ E) (hf : range f=M.E)
    {X : Set E} (hX : X⊆M.E) (g : Fin (m+1) ↪ E) (hg : range g=X)
    (hn : ∀ i∈M.E,M.IsNonloop i)
    (hexp : zRank (diagonalDilworth M hn) M.E=2*zRank M M.E-1)
    (hXexp : zRank (diagonalDilworth M hn) X=2*zRank M X-1)
    (hCo : M.E\X⊆(diagonalDilworth M hn).coloops) :
    rankTop (addFreePoint (M.comap f)) = rankTop (addFreePoint ((M ↾ X).comap g)) := by
  obtain ⟨u,v,_,h⟩ := chart_generic_shifts (Fintype.card E)
  let w (i : E) := u (Fintype.equivFin E i)-v (Fintype.equivFin E i)
  have hw : LinearIndependent ℚ w := h.comp _ (Fintype.equivFin E).injective
  let N := M ↾ X
  have hN : ∀ i∈N.E,N.IsNonloop i := by
    intro i hi
    have h := show i∈X from hi
    exact restrict_isNonloop_iff.mpr ⟨hn _ (hX h),h⟩
  have he : zRank (diagonalDilworth N hN) N.E=2*zRank N N.E-1 := by
    have eq := diagonalDilworth_restrict M hX hn hN
    rw [←eq]
    change zRank ((diagonalDilworth M hn) ↾ X) X=2*zRank N X-1
    have eqR : zRank N X=zRank M X := by
      change zRank (M ↾ X) X=_
      simp only [zRank,M.restrict_eRk_eq Subset.rfl]
    rw [eqR]
    simpa only [zRank,(diagonalDilworth M hn).restrict_eRk_eq Subset.rfl] using hXexp
  have a := reserve_activity_chart_of_expected M f hf hn w hw hexp
  have b := reserve_activity_chart_of_expected N g hg hN w hw he
  rw [a,b]
  exact_mod_cast activityOneSide_card_same M (baseScore w) (baseScore_injective_linIndependent w hw)
    false hX hn hN hCo

#print axioms reserve_eq_of_Dilworth_coloops
end KiwiLean.Speyer.Structure.Cells
