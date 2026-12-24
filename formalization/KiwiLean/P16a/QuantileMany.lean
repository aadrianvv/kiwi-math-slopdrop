module

public import KiwiLean.P16a.QuantileManyDensity

/-! The many-large-prime case of the upper quantile bound. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Real

/-- A common h-tuple of dyadic intervals containing a dense set of
choices gives a witness. There is no squarefreeness restriction. -/
theorem quantile_many {n h s R : ℕ} {A : Finset ℕ} {X δ : ℝ} (hn : 1 ≤ log n)
    (hA : A ⊆ Icc 1 n) (hx : 0 < X) (hδ : 0 < δ)
    (hp : ∀ x ∈ A, h ≤ (x.primeFactors.filter (fun p : ℕ => X < (p:ℝ))).card)
    (_hs : 1 ≤ s) (hR : R < s^h) (hc : ∀ x ∈ A, x.primeFactors.card + h*(s-1) ≤ R)
    (ha : δ * (4*log n)^h * n ≤ A.card)
    (hbox : (h:ℝ) * (s:ℝ)^2 < δ^(s^h) * (X/2)) :
    Witness A R := by
  choose! u p ht using fun x hx => QuantileMany.record (mem_Icc.mp (hA hx)).1 (hp x hx)
  obtain ⟨B,v,S,hB,hv,hS,hl,hsub,he⟩ := QuantileMany.density hn hA hδ ha ht
  have hh := hbox.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hδ.le he (s^h)) (half_pos hx).le)
  obtain ⟨T,hT,hE⟩ := quantile_box hS hsub (half_pos hx) hl hh
  exact QuantileMany.witness hB hv hc hR (fun i => (hT i).2) hE

end KiwiLean.P16a
