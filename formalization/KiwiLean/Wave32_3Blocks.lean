module

public import KiwiLean.Wave32_3CertificateCommon
public import KiwiLean.Wave32_3B26aCertificate
public import KiwiLean.Wave32_3B26sCertificate
public import KiwiLean.Wave32_3B39aCertificate
public import KiwiLean.Wave32_3B39sCertificate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists

/-! Exact finite witnesses for the upper bound. Encode each intersection
profile as a base-four integer, sort the codes, and check adjacent strict
inequalities. All concrete decisions reduce in the kernel. -/
public section

namespace KiwiLean.Wave32_3
open Finset

private theorem b6_test : passes b6 [3] := by rw [passes,wordsCode_eq,b6_codes]; decide +kernel
private theorem b13_test : passes b13 [3] := by rw [passes,wordsCode_eq,b13_codes]; decide +kernel


private theorem resolves_block {n : ℕ} (L : List (Finset (Fin n)))
    (test : passes L [3]) : Resolves L.toFinset := by
  intro A B hA hB h
  exact resolves_of_passes L [3] test (by simp [hA]) (by simp [hB]) h

private theorem robust_block {n : ℕ} (L : List (Finset (Fin n)))
    (test : passes L [3]) (test₂ : passes L [0,1,2]) :
    Robust L.toFinset := by
  refine ⟨resolves_block L test,?_⟩
  intro A B hA hB h
  have hm (r : ℕ) (hr : r ≤ 2) : r ∈ ([0,1,2] : List ℕ) := by
    simp
    omega
  exact resolves_of_passes L [0,1,2] test₂ (hm _ hA) (hm _ hB) h

private theorem triple_block {n : ℕ} (L : List (Finset (Fin n)))
    (test : (L.all fun r => decide (r.card=3)) = true) : TripleFamily L.toFinset := by
  intro l hl
  exact of_decide_eq_true (List.all_eq_true.mp test _ (List.mem_toFinset.mp hl))

set_option maxRecDepth 20000
theorem block6 : ∃ L : Finset (Finset (Fin 6)), TripleFamily L ∧ L.card = 4 ∧ Resolves L :=
  ⟨b6.toFinset,triple_block _ (by decide +kernel),by decide,resolves_block _ b6_test⟩

theorem block13 : ∃ L : Finset (Finset (Fin 13)), TripleFamily L ∧ L.card = 8 ∧ Resolves L :=
  ⟨b13.toFinset,triple_block _ (by decide +kernel),by decide,resolves_block _ b13_test⟩

theorem block26 : ∃ L : Finset (Finset (Fin 26)), TripleFamily L ∧ L.card = 16 ∧ Robust L :=
  ⟨b26.toFinset,triple_block _ (by decide +kernel),by decide,robust_block _ b26_test b26_small_test⟩

theorem block39 : ∃ L : Finset (Finset (Fin 39)), TripleFamily L ∧ L.card = 24 ∧ Robust L :=
  ⟨b39.toFinset,triple_block _ (by decide +kernel),by decide,robust_block _ b39_test b39_small_test⟩

#print axioms block6
#print axioms block13
#print axioms block26
#print axioms block39
end KiwiLean.Wave32_3
