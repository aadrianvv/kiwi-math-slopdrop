import KiwiLean.R412.TourOrder

/-!
# R412: the cut potential of a finite metric bin

At each integer threshold count the distinct components visited.
Components are represented by all closed cuts containing a vertex,
so we need neither a connectivity algorithm nor a spanning-tree
optimality theorem in the proof. Inserting a vertex next to a
closest pair across the current cut costs at most twice the increase
of this potential; any tour pays at least the increase itself.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Greedy
open Markers

variable {X : Type*} [DecidableEq X] (G : SimpleGraph X) (V S : Finset X)

def block (t : ℕ) (x : X) : Set (Finset X) :=
  {A | x ∈ A ∧ ∀ u ∈ A, ∀ v ∈ V, G.dist u v ≤ t → v ∈ A}

def mass (t : ℕ) : ℝ := (S.image (block G V t)).card

def potential (n : ℕ) := ∑ t ∈ range n, mass G V S t

private lemma levels {m n : ℕ} (hm : m ≤ n) :
    (∑ t ∈ range n, if t < m then (1:ℝ) else 0) = m := by
  have he : (range n).filter (· < m) = range m := by
    ext x
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun hx => ⟨hx.trans_le hm,hx⟩⟩
  rw [← sum_filter,he,sum_const,card_range,nsmul_eq_mul,mul_one]

omit [DecidableEq X] in
lemma potential_one (x : X) (n : ℕ) : potential G V {x} n = n := by
  simp [potential,mass]

lemma paid {x : X} {m n : ℕ} (_hx : x ∈ V) (hs : x ∉ S) (hm : m ≤ n)
    (h : ∀ u ∈ S, ∀ v ∈ V, v ∉ S → m ≤ G.dist u v) :
    potential G V S n + m ≤ potential G V (insert x S) n := by
  rw [potential,potential,← levels hm,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  rw [mass,mass,image_insert]
  split
  next ht =>
    have hz : block G V t x ∉ S.image (block G V t) := by
      intro hh
      obtain ⟨y,hy,he⟩ := mem_image.mp hh
      have hy' : S ∈ block G V t y :=
        ⟨hy,fun u hu v hv hd => by
          by_contra hn
          exact (lt_of_le_of_lt hd ht).not_ge (h u hu v hv hn)⟩
      rw [he] at hy'
      exact hs hy'.1
    rw [card_insert_of_notMem hz,Nat.cast_succ]
  rw [add_zero]
  exact_mod_cast card_le_card (subset_insert _ _)

lemma charged {x y : X} {n : ℕ} (hx : x ∈ V) (hy : y ∈ V) (hs : y ∈ S)
    (hn : G.dist x y ≤ n) :
    potential G V (insert x S) n ≤ potential G V S n + gd G x y := by
  rw [potential,potential,gd,← levels hn,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  rw [mass,mass,image_insert]
  split
  · exact_mod_cast card_insert_le _ _
  next ht =>
    have he : block G V t x = block G V t y := by
      ext A
      exact ⟨fun h => ⟨h.2 x h.1 y hy (not_lt.mp ht),h.2⟩,
        fun h => ⟨h.2 y h.1 x hx (by rw [SimpleGraph.dist_comm]; exact not_lt.mp ht),h.2⟩⟩
    rw [he,insert_eq_of_mem (mem_image_of_mem _ hs),add_zero]

lemma path_charge {n : ℕ} (hn : ∀ x y, G.dist x y ≤ n) (l : List X)
    (hv : ∀ x ∈ l, x ∈ V) : potential G V l.toFinset n ≤ n + variation G l := by
  induction l with
  | nil => simp [potential,mass,variation]
  | cons x l ih =>
    cases l with
    | nil => simp [potential_one,variation]
    | cons y l =>
      have hh := ih (fun z hz => hv z (List.mem_cons_of_mem _ hz))
      rw [List.toFinset_cons]
      have h := charged G V (y::l).toFinset (hv x (by simp)) (hv y (by simp))
        (by simp) (hn x y)
      rw [variation]
      linarith

#print axioms path_charge
#print axioms paid
end KiwiLean.R412.Routing.Greedy
