import KiwiLean.R412.PriceWalk
import KiwiLean.R412.PrintedSize

/-!
# R412: the executable integral distance ledger

For each root keep a finite set of pairs (vertex,total), starting
at (root,0). One layer extends by a single gap in either direction.
Histories with the same vertex and total are merged. In particular
the cost set does not expand with the number of walks.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 550000
open Finset
namespace KiwiLean.R412.Routing.Frame

variable {X F : Type*} [Fintype F] [DecidableEq X] (Z : Frame X F)

def links (x y : X) :=
  (univ.filter fun g => [x,y] <:+: Z.path g).image (fun g => Z.fee g x y)

def arcs (x y : X) := Z.links x y ∪ Z.links y x

lemma mem_links {x y : X} {n : ℕ} : n ∈ Z.links x y ↔ Z.net x y n := by
  simp [links,net]

lemma mem_arcs {x y : X} {n : ℕ} : n ∈ Z.arcs x y ↔ Arc Z.net x y n := by
  rw [arcs,mem_union,mem_links,mem_links]
  rfl

variable [Fintype X]

def extend (p : X × ℕ) :=
  univ.biUnion fun x => (Z.arcs x p.1).image (fun n => (x,n+p.2))

def layer (y : X) : ℕ → Finset (X × ℕ)
  | 0 => {(y,0)}
  | j+1 =>
    let T := layer y j
    T ∪ T.biUnion Z.extend

theorem mem_layer {x y : X} {n j : ℕ} : (x,n) ∈ Z.layer y (j+1) ↔
    (x,n) ∈ Z.layer y j ∨ ∃ z a b, Arc Z.net x z a ∧ (z,b) ∈ Z.layer y j ∧ n = a+b := by
  rw [layer,mem_union,mem_biUnion]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨z,b⟩,hb,h⟩
    obtain ⟨_,_,hh⟩ := mem_biUnion.mp h
    obtain ⟨a,ha,he⟩ := mem_image.mp hh
    obtain ⟨rfl,hn⟩ := Prod.mk.inj he
    exact ⟨z,a,b,Z.mem_arcs.mp ha,hb,hn.symm⟩
  rintro ⟨z,a,b,ha,hb,rfl⟩
  exact ⟨(z,b),hb,mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨a,Z.mem_arcs.mpr ha,rfl⟩⟩⟩

theorem sound {x y : X} {n j : ℕ} (h : (x,n) ∈ Z.layer y j) : Walk Z.net x y n := by
  induction j generalizing x n with
  | zero =>
    rw [layer,mem_singleton] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact .stay _
  | succ j ih =>
    rcases Z.mem_layer.mp h with hh|⟨_,_,_,ha,hb,rfl⟩
    · exact ih hh
    exact ha.walk.join (ih hb)

theorem start (x : X) (j : ℕ) : (x,0) ∈ Z.layer x j := by
  induction j with
  | zero => simp [layer]
  | succ _ ih => exact Z.mem_layer.mpr (.inl ih)

theorem reaches (hp : Positive Z.net) {x y : X} {n j : ℕ} (w : Walk Z.net x y n)
    (hj : (cheaper Z.net y x).card ≤ j) :
    (x,distance Z.net x y) ∈ Z.layer y j := by
  induction j generalizing x n with
  | zero =>
    by_cases h : x = y
    · subst y
      rw [Nat.eq_zero_of_le_zero ((Walk.stay x (H := Z.net)).price_le)]
      exact Z.start _ _
    obtain ⟨_,_,_,_,_,hd⟩ := w.priced hp h
    exact (Nat.not_lt_zero _ ((cheaper_drop hd).trans_le hj)).elim
  | succ j ih =>
    by_cases h : x = y
    · subst y
      rw [Nat.eq_zero_of_le_zero ((Walk.stay x (H := Z.net)).price_le)]
      exact Z.start _ _
    obtain ⟨z,a,ha,hw,he,hd⟩ := w.priced hp h
    exact Z.mem_layer.mpr (.inr ⟨z,a,_,ha,ih hw (Nat.le_of_lt_succ
      ((cheaper_drop hd).trans_le hj)),he⟩)

#print axioms sound
#print axioms reaches
end KiwiLean.R412.Routing.Frame
