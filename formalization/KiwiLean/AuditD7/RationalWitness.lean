import KiwiLean.AuditD7.Counterexample
import Mathlib.Data.Rat.Cast.Order

namespace KiwiLean.AuditD7

noncomputable section
open Classical

theorem map_minor_iff {m c R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (M : Matrix m c R) (A : Finset m) (B : Finset c) :
    IsNonzeroMinor (M.map f) A B ↔ IsNonzeroMinor M A B := by
  unfold IsNonzeroMinor
  refine exists_congr fun er => exists_congr fun ec => ?_
  let N := Matrix.of (fun i j => M (er i) (ec j))
  change (f.mapMatrix N).det ≠ 0 ↔ N.det ≠ 0
  rw [← f.map_det, ← f.map_zero]
  exact hf.ne_iff

def rationalMat (L : ℕ) : Matrix (Fin 15) (Col L) ℚ :=
  (mat L).map (Int.castRingHom ℚ)

theorem rational_minor_iff (L : ℕ) (u : Pair L) :
    IsNonzeroMinor (rationalMat L) u.1 u.2 ↔ IsMinor u.1 u.2 :=
  map_minor_iff (Int.castRingHom ℚ) (Int.cast_injective) (mat L) _ _

/-- The antichain exceeds each unweighted layer of the rational matrix. Each
minor index is a pair of finite sets, independent of any way of ordering them. -/
theorem rational_determinant_minor_not_sperner (L : ℕ) (hL : 2^23 ≤ L) :
    (∀ n, Nat.card {u : Pair L // IsNonzeroMinor (rationalMat L) u.1 u.2 ∧ u.1.card = n} <
      Nat.card {u : Pair L // Cross u}) ∧
    (∀ u v : Pair L, Cross u → Cross v → u.1 ⊆ v.1 → u.2 ⊆ v.2 → u = v) ∧
    (∀ u : Pair L, Cross u → IsNonzeroMinor (rationalMat L) u.1 u.2) := by
  obtain ⟨hb, ha, hm⟩ := determinant_minor_not_sperner L hL
  refine ⟨fun n => ?_, ha, fun u hu => (rational_minor_iff L u).2 (hm u hu)⟩
  let e : {u : Pair L // IsNonzeroMinor (rationalMat L) u.1 u.2 ∧ u.1.card = n} ≃ Layer L n :=
    Equiv.subtypeEquivRight (fun u => and_congr_left' (rational_minor_iff L u))
  rw [Nat.card_congr e]
  exact hb n

#print axioms rational_determinant_minor_not_sperner
end
end KiwiLean.AuditD7
