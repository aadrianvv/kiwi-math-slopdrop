import KiwiLean.P25b.ForwardPool
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

/-! R408 §6. Find the four starts used for duplication. A displayed
interval may contain many hidden hops. We need *all* their values to
have appeared earlier, including those not visible after suppression. -/
noncomputable section
namespace KiwiLean.P25b.Surgery
open Finset
open scoped Classical
set_option autoImplicit false

variable {M : Type*}

def Old (hops : ℕ → Finset M) (l r : ℕ) :=
  ∀ i, l ≤ i → i < r → ∀ x ∈ hops i, ∃ j, j < l ∧ x ∈ hops j

theorem clean (H : Finset M) (hops : ℕ → Finset M) (w : ℕ)
    (sub : ∀ i, i < (H.card+1)*w → hops i ⊆ H) :
    ∃ b, b ≤ H.card ∧ Old hops (b*w) ((b+1)*w) := by
  by_contra! h
  have bad (b : ℕ) (hb : b ∈ range (H.card+1)) :
      ∃ x ∈ H, (∃ i, i < (b+1)*w ∧ x ∈ hops i) ∧ ∀ j, j < b*w → x ∉ hops j := by
    have no := h b (by simpa only [mem_range,Nat.lt_succ_iff] using hb)
    unfold Old at no
    push Not at no
    obtain ⟨i,_,hi,x,hx,miss⟩ := no
    exact ⟨x,sub i (hi.trans_le (Nat.mul_le_mul_right w (mem_range.mp hb))) hx,⟨i,hi,hx⟩,miss⟩
  have nz : Nonempty M := ⟨(bad 0 (mem_range.mpr (by omega))).choose⟩
  choose! f hf using bad
  have apart (a b) (ha : a ∈ range (H.card+1)) (hb : b ∈ range (H.card+1))
      (ab : a < b) : f a ≠ f b := by
    obtain ⟨i,hi,mem⟩ := (hf a ha).2.1
    intro eq
    exact (hf b hb).2.2 i (hi.trans_le (Nat.mul_le_mul_right w ab)) (eq ▸ mem)
  have size := card_le_card_of_injOn (s := range (H.card+1)) (t := H) f
    (fun b hb => (hf b hb).1) (by
      intro a ha b hb eq
      exact le_antisymm (le_of_not_gt fun lt => apart b a hb ha lt eq.symm)
        (le_of_not_gt fun lt => apart a b ha hb lt eq))
  rw [card_range] at size
  omega

/-- Only every third position is sampled, to leave a nonempty
side block between consecutive selected starts. -/
theorem four (H : Finset M) (g : ℕ → M) (hg : ∀ i, i < H.card*3+1 → g i ∈ H) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < H.card*3+1 ∧
      g a = g b ∧ g b = g c ∧ g c = g d := by
  obtain ⟨x,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := range (H.card*3+1)) (t := H) (f := g) (n := 3)
    (fun i hi => hg i (mem_range.mp hi)) (by rw [card_range]; omega)
  let S := (range (H.card*3+1)).filter (fun i => g i = x)
  change 3 < S.card at many
  let e := S.orderEmbOfFin rfl
  have hit (i) : e i < H.card*3+1 ∧ g (e i) = x := by
    have h := mem_filter.mp (S.orderEmbOfFin_mem rfl i)
    exact ⟨mem_range.mp h.1,h.2⟩
  let a : Fin S.card := ⟨0,by omega⟩
  let b : Fin S.card := ⟨1,by omega⟩
  let c : Fin S.card := ⟨2,by omega⟩
  let d : Fin S.card := ⟨3,many⟩
  exact ⟨e a,e b,e c,e d,e.strictMono (show a < b from Nat.lt_succ_self _),
    e.strictMono (show b < c from Nat.lt_succ_self _),
    e.strictMono (show c < d from Nat.lt_succ_self _),(hit d).1,
    (hit a).2.trans (hit b).2.symm,(hit b).2.trans (hit c).2.symm,(hit c).2.trans (hit d).2.symm⟩


def lengthBound (m : ℕ) := (m+1)*((m*3+1)*3)

/-- The repeated starts have three gaps of length at least three,
and every hidden hop between them is already present before a. -/
theorem select (H : Finset M) (hops : ℕ → Finset M) (g : ℕ → M)
    (sub : ∀ i, i < lengthBound H.card → hops i ⊆ H)
    (first : ∀ i, i < lengthBound H.card → g i ∈ hops i) :
    ∃ a b c d, a+3 ≤ b ∧ b+3 ≤ c ∧ c+3 ≤ d ∧ d < lengthBound H.card ∧
      g a = g b ∧ g b = g c ∧ g c = g d ∧ Old hops a (d+1) := by
  let w := (H.card*3+1)*3
  obtain ⟨k,le,old⟩ := clean H hops w sub
  let f (i : ℕ) := k*w + i*3
  have bound : (k+1)*w ≤ lengthBound H.card := Nat.mul_le_mul_right w (by omega)
  have inside (i) (hi : i < H.card*3+1) : f i < (k+1)*w := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left (show i*3 < w by unfold w; omega) _
  have mem (i) (hi : i < H.card*3+1) : g (f i) ∈ H :=
    sub _ ((inside i hi).trans_le bound) (first _ ((inside i hi).trans_le bound))
  obtain ⟨a,b,c,d,ab,bc,cd,dh,x,y,z⟩ := four H (fun i => g (f i)) mem
  have gap {i j} (ij : i < j) : f i + 3 ≤ f j := by unfold f; omega
  have end' := inside d dh
  refine ⟨f a,f b,f c,f d,gap ab,gap bc,gap cd,end'.trans_le bound,x,y,z,?_⟩
  intro i l r v hv
  have start : k*w ≤ f a := Nat.le_add_right _ _
  obtain ⟨j,hj,h⟩ := old i (start.trans l) (by omega) v hv
  exact ⟨j,hj.trans_le start,h⟩

#print axioms select
end KiwiLean.P25b.Surgery
