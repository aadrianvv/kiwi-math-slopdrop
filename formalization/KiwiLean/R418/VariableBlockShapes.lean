import KiwiLean.R418.ShufflePositions
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Sigma.Basic
import Mathlib.Logic.Equiv.Sum

/-! Unequal occupancy sizes in the labelled assembly. The missing
product of interior factorials is obtained by an actual injection into
permutations of all n original positions; no estimate on typical sizes
nor an independent-choice assumption on components is used. -/
namespace KiwiLean.R418
open Finset

def OccupancyShapes (n : ℕ) {k : ℕ} (size : Fin k → ℕ) :=
  {f : Fin n → Fin k // ∀ i, Fintype.card {j // f j=i}=size i}

namespace OccupancyShapes
variable {n k : ℕ} {size : Fin k → ℕ}

noncomputable def orient (p : OccupancyShapes n size) : Fin n ≃ (Σ i, Fin (size i)) :=
  (Equiv.sigmaFiberEquiv p.val).symm.trans (Equiv.sigmaCongrRight (fun i=>Fintype.equivFinOfCardEq (p.property i)))

@[simp] theorem orient_fst (p : OccupancyShapes n size) (i : Fin n) : (orient p i).1=p.val i := rfl

/-- The arithmetic form needed in the EGF majorization; unlike a crude
`k^n` bound, this retains every local factorial at its original arity. -/
theorem card_mul_fiber_factorials_le (n : ℕ) {k : ℕ} (size : Fin k → ℕ) (total : ∑ i,size i=n) :
    Nat.card (OccupancyShapes n size) * (∏ i,(size i).factorial) ≤ n.factorial := by
  classical
  let E := Fintype.equivFinOfCardEq (show Fintype.card (Σ i,Fin (size i))=n by simpa only [Fintype.card_sigma,Fintype.card_fin] using total)
  let C := OccupancyShapes n size × ((i : Fin k) → Equiv.Perm (Fin (size i)))
  let code (r : C) : Equiv.Perm (Fin n) := ((orient r.1).trans (Equiv.sigmaCongrRight r.2)).trans E
  have inject : Function.Injective code := by
    rintro ⟨p,f⟩ ⟨q,h⟩ same
    have rel (z : Fin n) : (Equiv.sigmaCongrRight f) (orient p z) = (Equiv.sigmaCongrRight h) (orient q z) :=
      E.injective (congrArg (fun e : Equiv.Perm (Fin n) => e z) same)
    obtain rfl : p=q := Subtype.ext (funext (fun z=>congrArg Sigma.fst (rel z)))
    have fEq : f=h := by
      funext i
      apply Equiv.ext
      intro j
      have H := rel ((orient p).symm ⟨i,j⟩)
      rw [Equiv.apply_symm_apply] at H
      exact Fin.ext (congrArg (fun z : Σ i : Fin k, Fin (size i) => z.2.val) H)
    rw [fEq]
  have cap := Nat.card_le_card_of_injective code inject
  change Nat.card (OccupancyShapes n size × ((i : Fin k) → Equiv.Perm (Fin (size i))))≤Nat.card (Equiv.Perm (Fin n)) at cap
  simpa only [Nat.card_prod,Nat.card_pi,Nat.card_eq_fintype_card (α:=Equiv.Perm (Fin _)),Fintype.card_perm,Fintype.card_fin] using cap

#print axioms card_mul_fiber_factorials_le
end OccupancyShapes
end KiwiLean.R418
