import KiwiLean.R412.RoutingMetric

/-!
# R412: the recursion for every finite positive network

A walk may use a stored link in either direction and the syntax
of its concatenations is unrestricted. In a shortest nonempty
walk the first gap strictly decreases the remaining distance.
This bounds the required number of relaxations by the number of
vertices, independently of numerical costs.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Routing

variable {X : Type*} {H : Net X} {x y z : X} {n m : ℕ}

def Arc (H : Net X) (x y : X) (n : ℕ) := H x y n ∨ H y x n

theorem Arc.walk (h : Arc H x y n) : Walk H x y n :=
  h.elim Walk.step (fun hg => (Walk.step hg).rev)

def Peels (H : Net X) (x y : X) (n : ℕ) :=
  x = y ∧ n = 0 ∨ ∃ z a b, Arc H x z a ∧ Walk H z y b ∧ n = a+b

theorem Peels.join (h : Peels H x y n) (w : Walk H y z m) (g : Peels H y z m) :
    Peels H x z (n+m) := by
  rcases h with ⟨rfl,rfl⟩|⟨t,a,b,ha,hb,rfl⟩
  · simpa using g
  exact .inr ⟨t,a,b+m,ha,hb.join w,add_assoc ..⟩

theorem Walk.both_ends (w : Walk H x y n) : Peels H x y n ∧ Peels H y x n := by
  induction w with
  | stay => exact ⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩
  | step h => exact ⟨.inr ⟨_,_,_,.inl h,.stay _,(add_zero _).symm⟩,
      .inr ⟨_,_,_,.inr h,.stay _,(add_zero _).symm⟩⟩
  | rev _ ih => exact ih.symm
  | @join x t y a b w v ih jh =>
    exact ⟨ih.1.join v jh.1,add_comm b a ▸ jh.2.join w.rev ih.2⟩

theorem Walk.price_le (w : Walk H x y n) : distance H x y ≤ n :=
  Nat.sInf_le (s := {n | Walk H x y n}) w

theorem Walk.minimal (w : Walk H x y n) : Walk H x y (distance H x y) :=
  Nat.sInf_mem (s := {n | Walk H x y n}) ⟨n,w⟩

theorem Walk.priced (w : Walk H x y n) (h : Positive H) (hx : x ≠ y) :
    ∃ z a, Arc H x z a ∧ Walk H z y (distance H z y) ∧
      distance H x y = a + distance H z y ∧ distance H z y < distance H x y := by
  rcases w.minimal.both_ends.1 with ⟨he,_⟩|⟨z,a,b,ha,hb,he⟩
  · exact (hx he).elim
  have hp : 0 < a := ha.elim (fun h₀ => h h₀) (fun h₀ => h h₀)
  have hc := (ha.walk.join hb.minimal).price_le
  have hd := hb.price_le
  exact ⟨z,a,ha,hb.minimal,by omega,by omega⟩

section
open scoped Classical
noncomputable section

variable [Fintype X]

def cheaper (H : Net X) (y x : X) :=
  univ.filter (fun t => distance H t y < distance H x y)

theorem cheaper_drop (h : distance H z y < distance H x y) :
    (cheaper H y z).card < (cheaper H y x).card := by
  apply card_lt_card
  refine ⟨fun _ ht => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2.trans h⟩,?_⟩
  intro hi
  exact (lt_irrefl _) (mem_filter.mp (hi (mem_filter.mpr ⟨mem_univ z,h⟩))).2

end
end

#print axioms Walk.priced
#print axioms cheaper_drop
end KiwiLean.R412.Routing
