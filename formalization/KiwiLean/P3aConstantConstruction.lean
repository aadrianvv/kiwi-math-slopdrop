module
public import KiwiLean.P3aConstructive
public import KiwiLean.P3aMixedCount
public import KiwiLean.P3aMixedPacking
/-! Simultaneous realization of the constants from independent digit covers and two multipliers. -/
@[expose] public section
namespace KiwiLean.P3a
open Finset

theorem achieves_mixed_product {σ : Type*} [Fintype σ] {b : ℕ} (hb : 1 < b)
    {B : Finset ℕ} (hz : 0 ∈ B) (hd : 2 ≤ B.card)
    (q k : σ → ℕ) (hq : ∀ s, 1 < q s) (R : RadixCoding q b)
    (hk : ∀ s, IsCoverExcess B (k s)) {m Q : ℕ} (hm : 0 < m) (hQ : 0 < Q) :
    Achieves (fun i : B => b^i.val) ((∏ s, q s ^ k s) * m^B.card * Q^(B.card-1)) := by
  classical
  choose T N hcov huni hex using hk
  let C (s : σ) := digitCoverWithCutoff (N s) (hcov s) (huni s)
  have hcard (s : σ) : Fintype.card (ExtraSlot (C s)) = k s :=
    (card_extraSlot_eq_excess _).trans (by rw [hex s, show (C s).cutoff = N s from
      digitCoverWithCutoff_cutoff _ _ _])
  let mix := mixNumerals R hb hq
  have hdata := mixed_count_of_radix hq R.place mix (mixNumerals_eq_sum R hb hq) C
  obtain ⟨L,hL⟩ := hdata
  obtain ⟨sh,hsh⟩ := exists_disjoint_mixedSet_translates R hb hq hz hd
    (fun s => ⟨hcov s, N s, huni s⟩) m
  let w (i : B) := b^i.val
  have hw (i : B) : 0 < w i := pow_pos (by omega) _
  have ht := repCount_translateUnion (w := w) hsh hw hL
  have hu : w ⟨0,hz⟩ = 1 := pow_zero b
  have hfinal := repCount_residueDilation hQ hu hw ht
  have hprod : 0 < ∏ s, q s ^ k s := Finset.prod_pos fun s _ => pow_pos (Nat.zero_lt_of_lt (hq s)) _
  apply achieves_of_normalized (mul_pos (mul_pos hprod (pow_pos hm _)) (pow_pos hQ _))
  intro n hn
  specialize hfinal n hn
  simpa only [Fintype.card_coe, hcard, mul_comm, mul_left_comm, mul_assoc] using hfinal

#print axioms achieves_mixed_product
end KiwiLean.P3a
