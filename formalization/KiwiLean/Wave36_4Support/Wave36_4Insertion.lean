module

public import KiwiLean.Wave36_4Support.Wave36_4FirstCandidates
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace KiwiLean.Wave36_4

/-- General finite-chain model of inserting a potential new minimum
value: the inserted point can precede only old positions allowed by Q. -/
def insertionRelation {A : Type*} (R : A → A → Prop) (Q : A → Prop) :
    Option A → Option A → Prop
  | none,some y => Q y
  | some x,some y => R x y
  | _,none => False

theorem optionChain_shape {A : Type*} {R : A → A → Prop} {Q : A → Prop}
    (xs : List (Option A)) (h : xs.Pairwise (insertionRelation R Q)) :
    (∃ p : List A, xs = p.map some ∧ p.Pairwise R) ∨
    (∃ p : List A, xs = none::p.map some ∧ p.Pairwise R ∧ ∀ x ∈ p, Q x) := by
  induction xs with
  | nil => exact Or.inl ⟨[],rfl,.nil⟩
  | cons x xs ih =>
    obtain ⟨H,hxs⟩ := List.pairwise_cons.mp h
    rcases ih hxs with ⟨p,hp,hR⟩ | ⟨p,hp,hR,hQ⟩
    · cases x with
      | none =>
        right
        refine ⟨p,congrArg (none::·) hp,hR,?_⟩
        intro a ha
        apply H (some a)
        rw [hp]
        exact List.mem_map.mpr ⟨a,ha,rfl⟩
      | some x =>
        left
        refine ⟨x::p,congrArg (some x::·) hp,List.pairwise_cons.mpr ⟨?_,hR⟩⟩
        intro a ha
        apply H (some a)
        rw [hp]
        exact List.mem_map.mpr ⟨a,ha,rfl⟩
    · exfalso
      have hh := H none (by rw [hp]; simp)
      cases x <;> exact hh

theorem lift_chain {A : Type*} {R : A → A → Prop} {Q : A → Prop}
    {p : List A} (h : p.Pairwise R) : (p.map some).Pairwise (insertionRelation R Q) := by
  rwa [List.pairwise_map]

theorem prepend_inserted_point {A : Type*} {R : A → A → Prop} {Q : A → Prop}
    {p : List A} (h : p.Pairwise R) (hQ : ∀ x ∈ p, Q x) :
    (none::p.map some).Pairwise (insertionRelation R Q) := by
  apply List.pairwise_cons.mpr
  refine ⟨?_,lift_chain h⟩
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact hQ a ha

/-- Adding the mark can never raise the maximum by more than one, and
raises it by one exactly when an old longest chain can follow it. -/
theorem insertion_increment_iff {A : Type*} (R : A → A → Prop) (Q : A → Prop)
    (l : ℕ) (hBound : ∀ p : List A, p.Pairwise R → p.length ≤ l) :
    (∀ xs : List (Option A), xs.Pairwise (insertionRelation R Q) → xs.length ≤ l+1) ∧
    ((∃ xs : List (Option A), xs.Pairwise (insertionRelation R Q) ∧ l < xs.length) ↔
      ∃ p : List A, p.Pairwise R ∧ p.length = l ∧ ∀ x ∈ p, Q x) := by
  constructor
  · intro xs hx
    rcases optionChain_shape xs hx with ⟨p,rfl,hp⟩ | ⟨p,rfl,hp,_⟩
    · simpa only [List.length_map] using (hBound p hp).trans (Nat.le_succ l)
    · simpa only [List.length_cons,List.length_map] using Nat.succ_le_succ (hBound p hp)
  · constructor
    · rintro ⟨xs,hx,hlen⟩
      rcases optionChain_shape xs hx with ⟨p,rfl,hp⟩ | ⟨p,rfl,hp,hQ⟩
      · exact False.elim ((not_lt_of_ge (hBound p hp)) (by simpa using hlen))
      · have := hBound p hp
        simp only [List.length_cons,List.length_map] at hlen
        exact ⟨p,hp,by omega,hQ⟩
    · rintro ⟨p,hp,hlen,hQ⟩
      exact ⟨none::p.map some,prepend_inserted_point hp hQ,by simp [hlen]⟩

#print axioms insertion_increment_iff
end KiwiLean.Wave36_4
