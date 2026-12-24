module

public import KiwiLean.SpeyerP2bcSupport.P2bAbelFormula
public import KiwiLean.SpeyerP2bcSupport.P2bCutNonflat
public import KiwiLean.SpeyerP2bcSupport.SignedCutChart

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Penultimate Matroid Polynomial Set
open scoped BigOperators Classical Polynomial

noncomputable def cutOrderChoice {n : ℕ} (F : Set (Fin (n+1))) : FinOrder (n+1) :=
  Classical.choose (exists_order_refines_centeredCut F)

theorem cutOrderChoice_refines {n : ℕ} (F : Set (Fin (n+1))) :
    refinesPoint (cutOrderChoice F) (centeredCutPoint F) := Classical.choose_spec (exists_order_refines_centeredCut F)

noncomputable def flatWeightViaMinors {n : ℕ} (M : Matroid (Fin (n+2))) (F : Set (Fin (n+2))) : ℝ :=
  let x := centeredCutPoint F
  let s := cutOrderChoice F
  let hs := cutOrderChoice_refines F
  let R := canonicalBlock M s x hs (levelAt s x 0)
  let C := canonicalBlock M s x hs (levelAt s x (Fin.last (n+1)))
  (-1:ℝ)^(1+circuitComponentCount C) *
    (actualG (addFreePoint R)).coeff R.eRank.toNat * (actualG C).coeff C.eRank.toNat

/-- The actual penultimate coefficient is a signed sum of free-extension and
contraction top coefficients. This proves the localization identity, not
positivity of the signed sum. -/
theorem actualG_penultimate_signed_flats {n : ℕ} (M : Matroid (Fin (n+2))) (hG : M.E=univ)
    (hM : CircuitConnected M) (hr : 2 ≤ M.eRank.toNat) (I : Set (Fin (n+2))) (hI : M.IsBase I) :
    (actualG M).coeff (M.eRank.toNat-1) =
      ∑ F : Set (Fin (n+2)), if F.Nonempty ∧ F ≠ univ ∧ M.IsFlat F then
        flatWeightViaMinors M F * ((zRank M F-zCard (I ∩ F) : ℤ) : ℝ) else 0 := by
  let z (i : Fin (n+2)) : ℝ := i.val
  have hz : Function.Injective z := fun i j h => Fin.ext (by change (i.val:ℝ) = (j.val:ℝ) at h; exact_mod_cast h)
  have hcard : 1 < M.E.ncard := by simp [hG]
  have C (i : Fin (n+2)) := connected_nonloop_and_noncoloop M hM hcard (by simp [hG] : i∈M.E)
  have hN (i : Fin (n+2)) : M.IsNonloop i := (C i).1
  have hC (i : Fin (n+2)) : ¬M.IsColoop i := (C i).2
  rw [actualG_penultimate_with_cut_weights M hG hM hC hr I hI z hz,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hp : F.Nonempty ∧ F ≠ univ
  · rw [ite_eq_left hp]
    by_cases hflat : M.IsFlat F
    · have hp' : F.Nonempty ∧ F ≠ univ ∧ M.IsFlat F := ⟨hp.1,hp.2,hflat⟩
      rw [ite_eq_left hp',←mul_assoc]
      have S := cutQWeight_signed_top_chart M hG hN hC hr F hp.1 hp.2 hflat
        (cutOrderChoice F) (cutOrderChoice_refines F) z hz
      exact congrArg (fun v => v * ((zRank M F-zCard (I ∩ F) : ℤ) : ℝ)) S
    · have hp' : ¬(F.Nonempty ∧ F ≠ univ ∧ M.IsFlat F) := fun h => hflat h.2.2
      rw [ite_eq_right hp',cutQWeight_zero_nonflat M hG hN hC hr F hp.1 hp.2 hflat z hz,zero_mul,mul_zero]
  · have hp' : ¬(F.Nonempty ∧ F ≠ univ ∧ M.IsFlat F) := fun h => hp ⟨h.1,h.2.1⟩
    rw [ite_eq_right hp,ite_eq_right hp',mul_zero]

theorem actualG_penultimate_two_bases_signed_flats {n : ℕ}
    (M : Matroid (Fin (n+2))) (hG : M.E=univ) (hM : CircuitConnected M) (hr : 2 ≤ M.eRank.toNat)
    (I J : Set (Fin (n+2))) (hI : M.IsBase I) (hJ : M.IsBase J) :
    2 * (actualG M).coeff (M.eRank.toNat-1) =
      ∑ F : Set (Fin (n+2)), if F.Nonempty ∧ F ≠ univ ∧ M.IsFlat F then
        flatWeightViaMinors M F * ((2*zRank M F-zCard (I ∩ F)-zCard (J ∩ F) : ℤ) : ℝ) else 0 := by
  rw [two_mul]
  nth_rw 1 [actualG_penultimate_signed_flats M hG hM hr I hI]
  rw [actualG_penultimate_signed_flats M hG hM hr J hJ,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro F _
  split_ifs with h
  · push_cast
    ring
  · simp

#print axioms actualG_penultimate_signed_flats
#print axioms actualG_penultimate_two_bases_signed_flats
end KiwiLean.Speyer.Structure.Cells
