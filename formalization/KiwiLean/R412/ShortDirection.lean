import KiwiLean.R412.ShortNet
import KiwiLean.R412.RationalDirection

/-! # R412: the bit size of a normalized directional peak on a selected net -/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Bump.Exact.Strip
open Adaptive
open Adaptive.Short

variable {X I : Type*} {n a r : ℕ} {Q : Strip X n} {B : Weights I X} {s ε K : ℚ}

def coordBits (a l r : ℕ) :=
  dyeBits a l + 2*(totalBits (diffBits (dyeBits a l)) (r+1) + a)

theorem beta_sum (hf : ∀ i x, Short a (Q.value i x)) (hs : Short a s)
    (he : Short a (ε/10)) (hr : n ≤ r) (S : Finset (Fin (n+1))) {F : Finset S} (x : X) :
    Short (totalBits (diffBits (dyeBits a B.labels.card)) (r+1))
      (∑ i ∈ F, (Q.beta B s ε K i x - Q.beta B s ε K i Q.left)) := by
  refine Short.total ?_ (fun i _ =>
    (dyed B Q.left (hf i) hs he x).minus (dyed B Q.left (hf i) hs he Q.left))
  have hh : S.card ≤ n+1 := by simpa using card_le_univ S
  exact (card_le_univ F).trans (by rw [Fintype.card_coe]; omega)

theorem coord_short (hf : ∀ i x, Short a (Q.value i x)) (hs : Short a s)
    (he : Short a (ε/10)) (hn : Short a Q.norm) (hr : n ≤ r) (S : Finset (Fin (n+1)))
    (i : Option S) (x : X) :
    Short (coordBits a B.labels.card r) (Q.coord B s ε K S i x) := by
  rcases i with _|i
  · have hh := beta_sum (B := B) (K := K) hf hs he hr S (F := univ) x
    exact (hh.divide hn).mono (by rw [coordBits,two_mul]; exact Nat.le_add_left ..)
  exact (dyed B Q.left (K := K) (hf i) hs he x).mono (Nat.le_add_right ..)

theorem peak_short (hf : ∀ i x, Short a (Q.value i x)) (hs : Short a s)
    (he : Short a (ε/10)) (hn : Short a Q.norm) (hr : n ≤ r) (x y : X) :
    Short (diffBits (coordBits a B.labels.card r)) (Q.peak B s ε K x y) := by
  have hh := coord_short (B := B) (K := K) hf hs he hn hr (Q.chosen ε)
  exact Short.greatest univ_nonempty fun i _ => ((hh i x).minus (hh i y)).abs

theorem eta_short (hf : ∀ i x, Short a (Q.value i x)) (hs : Short a s)
    {lam b : ℚ} (he : Short a (lam/(10*b)/10)) (he' : Short a (1000*lam/10))
    (hn : Short a Q.norm) (hr : n ≤ r) (x y : X) :
    Short (diffBits (coordBits a B.labels.card r)) (Q.eta B s lam b K x y) :=
  (peak_short (B := B) (K := K) hf hs he hn hr x y).larger
    (peak_short hf hs he' hn hr x y)

#print axioms beta_sum
#print axioms eta_short
end KiwiLean.R412.Bump.Exact.Strip
