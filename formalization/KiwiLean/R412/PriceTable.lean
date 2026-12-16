import KiwiLean.R412.PriceLedger
import KiwiLean.R412.PriceShape

/-!
# R412: the ledger returns exact distances and has polynomial size

For a positive candidate the least total at the last layer equals
network distance. When unreachable the result is zero, consistently
with the infimum convention; such a missing distance on a distinct
source pair will fail the noncontraction test. The gap cap bounds
the actual size of each layer even when the candidate is invalid
as an embedding.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 450000
open Finset
namespace KiwiLean.R412.Routing.Frame

variable {X F : Type*} [Fintype F] [Fintype X] [DecidableEq X] (Z : Frame X F)

def totals (x y : X) :=
  ((Z.layer y (Fintype.card X)).filter fun p => p.1 = x).image Prod.snd

def price (x y : X) := if h : (Z.totals x y).Nonempty then (Z.totals x y).min' h else 0

theorem mem_totals (x y : X) (n : ℕ) :
    n ∈ Z.totals x y ↔ (x,n) ∈ Z.layer y (Fintype.card X) := by
  constructor
  · intro hn
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨hg,rfl⟩ := mem_filter.mp hp
    exact hg
  intro hn
  exact mem_image.mpr ⟨(x,n),mem_filter.mpr ⟨hn,rfl⟩,rfl⟩

theorem exact_price (hp : Positive Z.net) (x y : X) :
    Z.price x y = distance Z.net x y := by
  have hh {n} (hw : Walk Z.net x y n) : distance Z.net x y ∈ Z.totals x y :=
    (Z.mem_totals _ _ _).mpr (Z.reaches hp hw (card_le_univ _))
  rw [price]
  split
  · next h =>
    have hw := Z.sound ((Z.mem_totals _ _ _).mp (min'_mem _ h))
    exact le_antisymm (min'_le _ _ (hh hw)) hw.price_le
  next h =>
    have he : {n | Walk Z.net x y n} = ∅ := by
      ext n
      exact iff_of_false (fun hw => h ⟨_,hh hw⟩) (by simp)
    rw [distance,he,Nat.sInf_empty]

theorem cap {N j : ℕ} (h : Z.Fees N) {x y : X} {n : ℕ}
    (hn : (x,n) ∈ Z.layer y j) : n ≤ j*N := by
  induction j generalizing x n with
  | zero =>
    rw [layer,mem_singleton] at hn
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hn
    exact Nat.zero_le _
  | succ j ih =>
    rw [Nat.succ_mul]
    rcases Z.mem_layer.mp hn with hg|⟨_,_,_,ha,hb,rfl⟩
    · exact (ih hg).trans (Nat.le_add_right ..)
    rw [add_comm]
    exact Nat.add_le_add (ih hb) (ha.elim (fun h₀ => h.2 h₀) (fun h₀ => h.2 h₀))

theorem ledger_size {N : ℕ} (h : Z.Fees N) (y : X) (j : ℕ) :
    (Z.layer y j).card ≤ Fintype.card X * (j*N+1) := by
  let A : Finset (X × ℕ) := univ ×ˢ range (j*N+1)
  have he : Z.layer y j ⊆ A := by
    rintro ⟨x,n⟩ hx
    exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le (Z.cap h hx))⟩
  exact (card_le_card he).trans_eq (by simp [A])

#print axioms exact_price
#print axioms ledger_size
end KiwiLean.R412.Routing.Frame
