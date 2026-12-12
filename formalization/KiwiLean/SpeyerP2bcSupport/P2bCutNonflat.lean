module

public import KiwiLean.SpeyerP2bcSupport.P2bCutProduct
public import KiwiLean.SpeyerP2bcSupport.P2bTerminalActual

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Polynomial Set
open scoped Classical BigOperators Polynomial

theorem cutQWeight_zero_nonflat {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hn : ∀ i, M.IsNonloop i) (hc : ∀ i, ¬M.IsColoop i) (hr : 2 ≤ M.eRank.toNat)
    (F : Set (Fin (n+2))) (hne : F.Nonempty) (hp : F ≠ univ) (hf : ¬M.IsFlat F)
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) : cutQWeight M F z = 0 := by
  obtain ⟨e,he,hF⟩ : ∃ e, e∈M.closure F ∧ e∉F := by
    by_contra! h
    apply hf
    apply isFlat_iff_closure_eq.mpr
    apply subset_antisymm h
    exact M.subset_closure F (by rw [hg]; exact subset_univ _)
  obtain ⟨s,hs⟩ := exists_order_refines_centeredCut F
  let x := centeredCutPoint F
  let b := levelAt s x (Fin.last (n+1))
  let T := canonicalBlock M s x hs b
  let f := blockEnumeration s s x hs b
  rw [cutQWeight_exact_product M hg hn hc hr F hne hp s hs z hz]
  change (if T.eRank.toNat=0 then 0 else _) = _
  split_ifs with hT
  · rfl
  · have H := blockEnumeration_range M s s x hs hs b
    change range f = (blockMatroid M x (x.val (s (Fin.last (n+1))))).E at H
    rw [blockMatroid_last_cut M hg F hp s hs] at H
    have hgT : e∈(M ／ F).E := by simp [contract_ground,hg,hF]
    obtain ⟨i,hi⟩ := (show e∈range f from H ▸ hgT)
    have hloop : (M ／ F).IsLoop e := contract_isLoop_iff_mem_closure.mpr ⟨he,hF⟩
    have neLoop : ¬T.IsNonloop i := by
      change ¬((blockMatroid M x (x.val (s (Fin.last (n+1))))).comap f).IsNonloop i
      rw [blockMatroid_last_cut M hg F hp s hs,chart_nonloop,hi]
      exact hloop.not_isNonloop
    have HGT := canonicalBlock_ground M s x hs b
    have nt : ¬cleanGround T := fun ht => neLoop (ht i (HGT ▸ mem_univ i)).1
    have nh : T.E ≠ ∅ := by rw [HGT]; exact univ_nonempty.ne_empty
    change _ * (localQuotientPoly T (z ∘ f) true).coeff (T.eRank.toNat-1) = 0
    rw [local_terminal_top_actual T HGT (centeredCut_last_chart_no_coloops M hg hc F hp s hs)
      (Nat.pos_of_ne_zero hT) _ (hz.comp (blockEnumeration_injective s s x hs b))]
    rw [actualG,ite_eq_right nh,ite_eq_right nt,coeff_zero,mul_zero,mul_zero]

#print axioms cutQWeight_zero_nonflat
end KiwiLean.Speyer.Structure.Cells
