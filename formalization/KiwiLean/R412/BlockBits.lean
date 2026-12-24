import KiwiLean.R412.ShortRows
import KiwiLean.R412.GaugeExtension

/-!
# R412: the bit bound for the full rational base block

If the label count, mass denominator, load budget and scales have
b-bit data, 65+30b bits suffice for every rational entry of the
matrix. The block can coexist with extra columns. The row and
column counts are the polynomials rowSize and packSize.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Tests
open Threshold

variable {X I : Type*} {m L N b : ℕ} (G : SimpleGraph X) {A : Family I X}
  (z : I → X) (d : Coordinates X m) (u : GaugeSlots X I N m) {s : ℕ → ℚ} {K : ℚ}

def blockBits (b : ℕ) := 65+30*b

theorem short_blocks (ha : A.labels.card ≤ 2^b) (hL : L ≤ 2^b)
    (hK : Short b K) (hs : ∀ j ≤ N, Short b (s j)) :
    (blocks G A z d u s K L).ShortRows (blockBits b) := by
  have hb : 3 ≤ 2^blockBits b := le_trans (show 3 ≤ (2:ℕ)^2 by decide)
    (pow_le_pow_right₀ (by norm_num) (by unfold blockBits; omega))
  have hl : b ≤ blockBits b := by unfold blockBits; omega
  have ha' := ha.trans (pow_le_pow_right₀ (by norm_num) hl)
  have hc : Short 4 10 := by simpa using Short.nat (b := 4) (n := 10) (by decide)
  have hc' : Short 2 4 := by simpa using Short.nat (b := 2) (n := 4) (by decide)
  have hm (j : Fin (N+1)) :
      Short (blockBits b) ((L:ℚ)*(10*K*s j)-A.labels.card) :=
    (((Short.nat hL).times ((hc.times hK).times (hs j (Nat.le_of_lt_succ j.isLt)))).minus
      (Short.nat ha)).mono (by unfold blockBits; omega)
  have hd (j : Fin (N+1)) (i : ℕ) (hi : i ≤ N) :
      Short (blockBits b) ((L:ℚ)*(4*K*s i/s j)) :=
    ((Short.nat hL).times (((hc'.times hK).times (hs i hi)).divide
      (hs j (Nat.le_of_lt_succ j.isLt)))).mono (by unfold blockBits; omega)
  rw [blocks]
  apply ShortRows.merge (short_box hb)
  apply ShortRows.merge
  · apply short_each
    intro j
    rw [current]
    exact (short_metric _ hb).merge ((short_edges _ _
      ((hs j (Nat.le_of_lt_succ j.isLt)).mono hl)).merge
        ((short_measures _ _ ha' (hm j)).merge (short_diam _ _ ha' hb (hd j 0 (Nat.zero_le _)))))
  · apply short_each
    rintro ⟨j,i,c⟩
    exact ((short_metric _ hb).merge ((short_dominates _ _ hb).merge
      (short_diam _ _ ha' hb (hd j i (Nat.le_of_lt_succ i.isLt))))).protect (i < j)

theorem block_bits (ha : A.labels.card ≤ 2^b) (hL : L ≤ 2^b)
    (hK : Short b K) (hs : ∀ j ≤ N, Short b (s j)) :
    (blocks G A z d u s K L).matrix.bits (blockBits b) :=
  bits _ (short_blocks G z d u ha hL hK hs)

end KiwiLean.R412.Adaptive.Tests
