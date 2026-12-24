import KiwiLean.P25b.UniformSplit
import KiwiLean.P25b.RepeatHops
import Mathlib.Data.Fintype.Sets

/-! R408 §6. A finite record for each expanded node. Since the uniform
normalization controls all initial path products, we can store sets of
them at every level. Equal records at both ends of a context certify
that one may repeat that context and insert its product as a new edge.
The verification is local, with no global closure of the transfer
palette under multiplication. -/
noncomputable section
namespace KiwiLean.P25b.Surgery
open Forward
open scoped Classical
set_option autoImplicit false

variable {M : Type*} [Monoid M] {Q : Finset M} {N : ℕ}

structure Stamp (Q : Finset M) (N : ℕ) where
  level : Fin N
  all : Set M
  pending : Fin N → Set M
  history : Fin N → Set M
  self : 1 ∈ all
  all_mem : all ⊆ Q
  pending_mem : ∀ k, pending k ⊆ Q
  history_mem : ∀ k, history k ⊆ Q
  finish : pending level ⊆ history level
  absorbs : ∀ k, ∀ x ∈ history k, ∀ y ∈ history k, x*y = x

private def record (Q : Finset M) (s : Set M) : Set ↥Q := {x | x.val ∈ s}

omit [Monoid M] in
private theorem record_inj {s t : Set M} (hs : s ⊆ Q) (ht : t ⊆ Q)
    (eq : record Q s = record Q t) : s = t := by
  ext x
  by_cases h : x ∈ Q
  · exact Set.ext_iff.mp eq ⟨x,h⟩
  exact iff_of_false (fun a => h (hs a)) (fun a => h (ht a))

instance : Finite (Stamp Q N) := by
  let code (x : Stamp Q N) := (x.level,record Q x.all,
    fun k => (record Q (x.pending k),record Q (x.history k)))
  apply Finite.of_injective code
  intro x y e
  have level : x.level = y.level := congrArg Prod.fst e
  have all := record_inj x.all_mem y.all_mem (congrArg (fun z => z.2.1) e)
  have pd : x.pending = y.pending := funext fun k =>
    record_inj (x.pending_mem k) (y.pending_mem k) (congrArg (fun z => (z.2.2 k).1) e)
  have hd : x.history = y.history := funext fun k =>
    record_inj (x.history_mem k) (y.history_mem k) (congrArg (fun z => (z.2.2 k).2) e)
  cases x
  cases y
  simp_all only

/-- A nonempty interval with no intermediate level below k. -/
structure Span (a b : Stamp Q N) (k : Fin N) (e : M) : Prop where
  carry : ∀ x ∈ a.all, x*e ∈ b.all
  past : a.history k ⊆ b.history k
  run : ∀ x ∈ a.pending k, x*e ∈ b.pending k
  start : a.level = k → e ∈ b.pending k

def Step (a b : Stamp Q N) (e : M) :=
  ∀ k, k ≤ a.level → k ≤ b.level → Span a b k e

variable {a b c : Stamp Q N} {k : Fin N} {e f : M}

theorem Span.trans (p : Span a b k e) (q : Span b c k f) : Span a c k (e*f) where
  carry x h := by rw [← mul_assoc]; exact q.carry _ (p.carry x h)
  past := p.past.trans q.past
  run x h := by rw [← mul_assoc]; exact q.run _ (p.run x h)
  start h := q.run _ (p.start h)

theorem Span.mem (p : Span a b k e) : e ∈ Q :=
  b.all_mem (one_mul e ▸ p.carry 1 a.self)

theorem Span.hop (p : Span a b k e) (l : a.level = k) (r : b.level = k) :
    e ∈ b.history k := by
  subst k
  have h := p.start rfl
  rw [← r] at h ⊢
  exact b.finish h

theorem Span.idempotent (p : Span a b k e) (l : a.level = k) (r : b.level = k) : e*e = e :=
  b.absorbs k _ (p.hop l r) _ (p.hop l r)

theorem Span.absorb (p : Span a b k e) (q : Span b c k f)
    (l : a.level = k) (m : b.level = k) (r : c.level = k) : e*f = e :=
  c.absorbs k _ (q.past (p.hop l m)) _ (q.hop m r)

/-- Suppressing a unary node above the minimum of its neighbours
preserves the certificate, even after earlier suppressions. -/
theorem Step.suppress (p : Step a b e) (q : Step b c f)
    (high : min a.level c.level ≤ b.level) : Step a c (e*f) := by
  intro k l r
  have m := (le_min l r).trans high
  exact (p k l m).trans (q k m r)

theorem Step.mem (p : Step a b e) : e ∈ Q :=
  (p _ (min_le_left ..) (min_le_right ..)).mem

#print axioms Span.absorb
#print axioms Step.suppress
end KiwiLean.P25b.Surgery
