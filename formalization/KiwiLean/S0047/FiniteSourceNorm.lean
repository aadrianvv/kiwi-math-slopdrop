import KiwiLean.S0047.FiniteFastCharacter
import KiwiLean.S0047.FiniteClassListEnergy
import KiwiLean.S0047.SupportCatalogue
import KiwiLean.S0047.FiniteSources

/-! A sparse certificate for an entire source character. Once its
nonzero values account for the full irreducible norm, every omitted
value vanishes by positivity of the class sizes. -/
namespace KiwiLean.S0047
open OAI.Saxl YoungDiagram Finset
noncomputable section

def sourceTerm (n : ℕ) (X : Multiset ℕ → ℤ) (v : List ℕ) : ℤ :=
  (classSize n (rowCutType v) : ℤ) * (X (rowCutType v))^2

def sourceHint (X : Multiset ℕ → ℤ) (u v : List ℕ) : Bool :=
  let x := X (rowCutType v)
  decide (x=0) || decide (x=directEndpoint u v)

theorem sparse_source {n : ℕ} {α : YoungDiagram} (a : Tableau n α)
    (X : Multiset ℕ → ℤ)
    (norm : ((quickPartitionRows n n).map (sourceTerm n X)).sum = (n.factorial:ℤ))
    (ok : (quickPartitionRows n n).all (sourceHint X α.rowLens) = true) :
    ∀ c ∈ quickClassCatalogue n, X c = directEndpoint α.rowLens (quickFullRows n c) := by
  let _ := specht_irreducible a
  let Y (c : Multiset ℕ) := directEndpoint α.rowLens (quickFullRows n c)
  have ex : energy (quickClassCatalogue n) (classSize n) X = n.factorial := by
    unfold energy quickClassCatalogue
    rw [List.sum_toFinset _ (quickCut_nodup n),List.map_map]
    exact norm
  have ey : energy (quickClassCatalogue n) (classSize n) Y = n.factorial := by
    rw [quickClassCatalogue_eq]
    apply irreducible_integer_energy (spechtRep a)
    intro c hc
    let g := cycleRep n c
    have H := (directEndpoint_correct n).genuine le_rfl a g
    rw [←fullCycleRows_perm,show g.cycleType = c from cycleRep_realizes hc] at H
    simpa only [Y,quickFullRows_eq] using H
  have h (c : Multiset ℕ) (hc : c ∈ quickClassCatalogue n) : X c = 0 ∨ X c = Y c := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    have H := List.all_eq_true.mp ok v hv
    have V := hv
    rw [quickPartitionRows_eq] at V
    simp only [sourceHint,Bool.or_eq_true,decide_eq_true_eq] at H
    simpa only [Y,quickFullRows_cut n v ((mem_partitionRows _ _ _).mp V)] using H
  have bound (c : Multiset ℕ) (hc : c ∈ quickClassCatalogue n) :
      (classSize n c:ℤ) * (X c)^2 ≤ (classSize n c:ℤ) * (Y c)^2 := by
    rcases h c hc with H|H
    · rw [H,zero_pow (by decide : 2 ≠ 0),mul_zero]
      positivity
    · rw [H]
  intro c hc
  change X c = Y c
  rcases h c hc with H|H
  · have K := (sum_eq_sum_iff_of_le bound).mp (ex.trans ey.symm) c hc
    have W : (classSize n c:ℤ) ≠ 0 := by
      exact_mod_cast left_ne_zero_of_mul
        (show classSize n c * centralizerDen n c ≠ 0 from
          (weight_mul_centralizerDen (quickClassCatalogue_eq n ▸ hc)).trans_ne (Nat.factorial_ne_zero n))
    have R := mul_left_cancel₀ W K
    rw [H] at R ⊢
    exact (sq_eq_zero_iff.mp (by simpa using R.symm)).symm
  · exact H

#print axioms sparse_source
end
end KiwiLean.S0047
