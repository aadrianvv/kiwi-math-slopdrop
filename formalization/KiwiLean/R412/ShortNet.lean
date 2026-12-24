import KiwiLean.R412.ClockTrimBits
import KiwiLean.R412.RationalColour

/-!
# R412: the bit budget of a signed mesh

No shared denominator is required in this calculation. Every finite
sum and every partial sum admits a bound by the size of its index set
times the input bit count, even when its terms repeat.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Adaptive.Short
open Bump.Exact Threshold

variable {X I : Type*} {a b k : ℕ} {u v : ℚ} {S : Finset X} {f : X → ℚ}

def totalBits (a k : ℕ) := a*k + (a+k)
def diffBits (a : ℕ) := a+a+(a+a+1)

theorem total (hs : S.card ≤ k) (hf : ∀ i ∈ S, Short a (f i)) :
    Short (totalBits a k) (∑ i ∈ S, f i) := by
  obtain ⟨d,hd,hb,he⟩ := MeshRat.clear S f hf
  exact (MeshRat.sum hs he).short hd
    (hb.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hs)))

lemma abs (hu : Short a u) : Short a |u| := by
  rcases abs_choice u with h|h
  · rwa [h]
  rw [h]
  exact hu.neg

lemma smaller (hu : Short a u) (hv : Short a v) : Short a (min u v) := by
  rcases le_total u v with h|h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

lemma larger (hu : Short a u) (hv : Short a v) : Short a (max u v) := by
  rcases le_total u v with h|h
  · rwa [max_eq_right h]
  rwa [max_eq_left h]

lemma least (hs : S.Nonempty) (hf : ∀ i ∈ S, Short a (f i)) : Short a (S.inf' hs f) := by
  obtain ⟨i,hi,he⟩ := S.exists_mem_eq_inf' hs f
  rw [he]
  exact hf i hi

lemma greatest (hs : S.Nonempty) (hf : ∀ i ∈ S, Short a (f i)) : Short a (S.sup' hs f) := by
  obtain ⟨i,hi,he⟩ := S.exists_mem_eq_sup' hs f
  rw [he]
  exact hf i hi

lemma low (hf : ∀ i, Short a (f i)) (z : X) (F : Finset X) :
    Short a (lowQ z F f) := by
  rw [lowQ]
  split
  · exact least _ (fun i _ => hf i)
  exact hf z

lemma high (hf : ∀ i, Short a (f i)) (z : X) (F : Finset X) :
    Short a (highQ z F f) := by
  rw [highQ]
  split
  · exact greatest _ (fun i _ => hf i)
  exact hf z

theorem trim (D : Marking I ℚ) (hu : Short a u) (hv : Short a v)
    (hl : ∀ i ∈ D.labels, Short a (D.lo i)) (hr : ∀ i ∈ D.labels, Short a (D.hi i))
    {x : ℚ} (hx : Short a x) {F : Finset ℚ} (hF : F ⊆ D.grid u v) (B : ℚ) :
    Short (totalBits (diffBits a) (2*D.labels.card+1))
      (∑ t ∈ F, cell (D.grid u v) u B D.load t x) := by
  have he (t : ℚ) (ht : t ∈ D.grid u v) : Short a t := by
    rcases mem_insert.mp ht with h|h
    · rwa [h]
    rcases mem_union.mp (mem_filter.mp h).1 with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact hl i hi
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hr i hi
  refine total ((card_le_card hF).trans (D.grid_size u v)) ?_
  intro t ht
  have hp : Short a (prev (D.grid u v) u t) := by
    have hh : prev (D.grid u v) u t ∈ insert u ((D.grid u v).filter (· < t)) :=
      max'_mem _ (insert_nonempty _ _)
    rcases mem_insert.mp hh with h|h
    · rwa [h]
    exact he _ (mem_filter.mp h).1
  rw [cell]
  split
  · exact (hx.smaller (he t (hF ht))).minus (hx.smaller hp)
  exact zero

def dyeBits (a l : ℕ) := 2*(a + totalBits (diffBits a) (2*l+1))

theorem dyed (B : Weights I X) (z : X) (hf : ∀ x, Short a (f x))
    {s ε K : ℚ} (hs : Short a s) (he : Short a (ε/10)) (x : X) :
    Short (dyeBits a B.labels.card) (B.colour z f s ε K x) := by
  have hn : Short a (-ε/10) := by rw [neg_div]; exact he.neg
  have hh := trim (B.marking z f) hn he (fun i _ => low hf z _)
    (fun i _ => high hf z _) (hf x) (Subset.refl _) (100*K/ε)
  rw [dyeBits,two_mul]
  exact hs.times hh

#print axioms total
#print axioms dyed
end KiwiLean.R412.Adaptive.Short
