import KiwiLean.R001.DivisorAssembly
import KiwiLean.R001.WeightedCaps

/-! The matching theorem with actual cube-fiber lattice-point counts. -/

namespace KiwiLean.R001
open KiwiLean.Wave3_7
open Polynomial

/-- The full residue polynomial of a weighted cap, including its count. The unit fiber slope is chosen to reuse the existing geometric grafts. -/
def ActualCapData (n i N : ℕ) (E : ℕ → ℚ[X]) : Prop :=
  ∃ (p U a : ℕ) (b : Bool) (S : ℚ[X]),
    2 ≤ p ∧ p ∣ N ∧ 0 < U ∧ 0 < a ∧ a.Coprime p ∧
    (∀ k, E (k+p)=E k) ∧ (∀ k j, i < j → (E k).coeff j = 0) ∧
    (∀ k, (Nat.card (Wedge (n+1) (if b then p*U-1 else 1) p U (a*k)
      (fun _ : Fin i ↦ 1) (fun _ ↦ 1)) : ℚ) = S.eval (k : ℚ) + (E k).eval (k : ℚ))

/-- A centered coefficient of a genuine weighted cap count. -/
def actualCapCoefficients (n i N : ℕ) : Set (ℕ → ℚ) :=
  {v | ∃ E, ActualCapData n i N E ∧ v = fun k ↦ (E k).coeff i - (E 0).coeff i}

private theorem raw_is_actual_cone (n i N : ℕ) {v : ℕ → ℚ} (hv : v ∈ divisorCaps n N) :
    NonnegGenerated (actualCapCoefficients n i N) v := by
  obtain ⟨p,hp,hd,f,hf,he⟩ := hv
  have : NeZero p := ⟨by omega⟩
  obtain ⟨b,U,u,hU,rfl⟩ := hf
  obtain ⟨a,ha,haU,S,E,hep,hez,hec,hew⟩ := weightedCapTwist_split n i p U hp hU b u 1
  have hcop : a.Coprime p := (ZMod.isUnit_iff_coprime _ _).mp (haU.symm ▸ u.isUnit)
  let v' (k : ℕ) := (E k).coeff i - (E 0).coeff i
  have hmem : v' ∈ actualCapCoefficients n i N :=
    ⟨E,⟨p,U,a,b,S,hp,hd,hU,ha,hcop,hep,hez,hew⟩,rfl⟩
  let c : ℚ := (a : ℚ)^i
  have hc : 0 < c := pow_pos (by exact_mod_cast ha) _
  have hv' : v' = c • v := by
    funext k
    rw [← he]
    change (E k).coeff i - (E 0).coeff i = _
    rw [hec,hec]
    simp only [c, centerNat, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      Nat.cast_zero]
    ring
  have H := (NonnegGenerated.basic hmem).smul (inv_nonneg.mpr hc.le)
  simpa only [hv', smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using H

/-- The rational cone of actual caps contains all centered residue profiles. -/
theorem actualCaps_complete (n i N : ℕ) (hN : 0 < N) (f : ZMod N → ℚ) :
    NonnegGenerated (actualCapCoefficients n i N) (centerNat N f) := by
  have H := divisorCaps_complete n N hN f
  generalize centerNat N f = v at H ⊢
  induction H with
  | zero => exact .zero
  | basic hv => exact raw_is_actual_cone n i N hv
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | smul hq _ hh => exact hh.smul hq

/-- The arithmetic matches an arbitrary periodic target modulo constants
using nonnegative integer copies of actual lattice-point coefficients. -/
theorem actualCaps_integral (n i N : ℕ) (hN : 0 < N) (f : ZMod N → ℚ) :
    ∃ (D : ℕ) (l : List (ℕ × (ℕ → ℚ))), 0 < D ∧
      (∀ t ∈ l, t.2 ∈ actualCapCoefficients n i N) ∧
      (l.map (fun t ↦ (t.1 : ℚ) • t.2)).sum = (D : ℚ) • centerNat N f :=
  NonnegGenerated.exists_integral_certificate (actualCaps_complete n i N hN f)

#print axioms actualCaps_integral
end KiwiLean.R001
