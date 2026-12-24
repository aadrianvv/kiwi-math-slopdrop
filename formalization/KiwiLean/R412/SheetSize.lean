import KiwiLean.R412.Sheet
import Mathlib.Data.Fintype.BigOperators

/-!
# R412: the exact dimensions of the coupled matrix

The counts are polynomial in the actual level, vertex, label,
edge, link and site counts. They contain no route-enumeration
factor. Use the resulting canonical finite column enumeration.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet

variable {X I B L E : Type*} [Fintype X] [Fintype I] [Fintype E] {N m : ℕ}
  (S : Sheet X I B L E N)

def size := packSize (Fintype.card X) (Fintype.card I) N +
  (N+1) * ∑ e, rulerSize (Fintype.card X) (Fintype.card I) (S.steps e)

def height [Fintype L] (m : ℕ) := rowSize (Fintype.card X) (Fintype.card I) N m +
  (N+1) * ((∑ e, rulerRows (Fintype.card X) (Fintype.card I) (S.steps e)) +
    Fintype.card X * (Fintype.card X * (Fintype.card L+1)))

theorem columns_card : Fintype.card S.Columns = S.size := by
  unfold Columns
  rw [Fintype.card_sum,pack_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
  simp only [ruler_size,size]

theorem rows_card [Fintype L] : Fintype.card (S.Rows (m := m)) = S.height m := by
  unfold Rows
  rw [Fintype.card_sum,row_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,
    Fintype.card_sigma]
  simp only [ruler_rows,height,Fintype.card_prod,Fintype.card_option]

def indices : S.Columns ↪ Fin S.size :=
  (Fintype.equivFinOfCardEq S.columns_card).toEmbedding

theorem size_pos [Nonempty X] : 0 < S.size := by
  unfold size packSize coreSize
  positivity

end KiwiLean.R412.Adaptive.Sheet
