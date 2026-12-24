import KiwiLean.P25b.Prefix
import KiwiLean.P25b.Singles

/-! R408 §§2–4. Build the tree of operations indexed by possible
output units. Every normalized realization computes the actual
configuration, and every raw interval satisfies the path bound. -/

noncomputable section
namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a Normalize
set_option autoImplicit false

universe u
variable {α : Type u} [DecidableEq α] {P : Base α}
    {F E D V U W : Finset α} {f : α → α} {c : Chart P F V}

def machine (P : Base α) := Branch.inputs (action P)

inductive Issued : {F V : Finset α} → Chart P F V → Source P → Prop
  | empty {F : Finset α} (c : Chart P F ∅) : Issued c (.leaf (fun _ => none))
  | atom {F : Finset α} (z : α) (c : Chart P F {z}) :
      Issued c (.leaf (fun u => some (paint c.state
        (fun _ => ⟨(c.adjust u).g z,(c.adjust u).point (mem_singleton_self _)⟩),z)))
  | fork {F V E U D W : Finset α} (c : Chart P F V) (a : Chart P E U) (b : Chart P D W)
      {f : α → α} {kids : Bool → Source P}
      (partition : V = U ∪ W) (disjoint : Disjoint U W)
      (raw : Raw P.G F D f) (window : Window P.G F E U D f)
      (op : Joint P.G F V E U D W id f)
      (l : Issued a (kids true)) (r : Issued b (kids false)) :
      Issued c (.fork (fun u => (a.fork b (c.adjust u) op).code) kids)

theorem issue {k : ℕ} (charts : ∀ F V : Finset α, F.card ≤ k → Nonempty (Chart P F V))
    (h : Atomic P.G k F V) (c : Chart P F V) : ∃ t, Issued c t := by
  induction h with
  | @leaf F V _ one =>
    rcases V.eq_empty_or_nonempty with rfl|⟨z,hz⟩
    · exact ⟨_,.empty c⟩
    have eq : {z} = V := eq_of_subset_of_card_le (singleton_subset_iff.mpr hz) (by simpa using one)
    subst V
    exact ⟨_,.atom z c⟩
  | fork _ part dis raw win op l r il ir =>
    obtain ⟨a⟩ := charts _ _ l.bound
    obtain ⟨b⟩ := charts _ _ r.bound
    obtain ⟨t,ht⟩ := il a
    obtain ⟨s,hs⟩ := ir b
    exact ⟨_,.fork (kids := fun i => if i then t else s) c a b part dis raw win op ht hs⟩

namespace Issued
variable {t : Source P}

theorem correct (h : Issued c t) {u : Gauges P} {t' : Display P}
    (reb : (machine P).Rebase u t t') : Faithful t' c.state V (c.adjust u).g := by
  refine ⟨?_,(c.adjust u).g.injective.injOn⟩
  induction h generalizing t' u with
  | empty c =>
    cases reb
    exact .empty _ _
  | atom z c =>
    cases reb
    exact .atom _ _ _ _
  | @fork F V E U D W c a b f kids part dis raw win op l r il ir =>
    cases reb with
    | fork w below =>
      change Render (.fork (Branch.change (action P) _ w) _) _ _ _
      rw [← Fork.input,Chart.fork_twist]
      refine .fork _ (Chart.fork_real _ _ _ _) part dis
        (il (below true)) (ir (below false)) ?_ ?_
      · intro z _
        let x := a.adjust (w true)
        change _ = (c.adjust u).g (x.g.symm (x.g z))
        rw [x.g.symm_apply_apply]
      intro z hz
      let x := b.adjust (w false)
      change _ = (c.adjust u).g (f (x.g.symm (x.g z)))
      rw [x.g.symm_apply_apply,op.keepRight z hz]

theorem intervals [Countable α] (laws : RowLaws P.G) (h : Issued c t) {u : Gauges P}
    {x y : Products P} (p : Prefix (c.adjust u) x) (r : (machine P).Route u t y) :
    GoodProduct P (x*y) := by
  induction h generalizing u x y with
  | empty c =>
    cases r
    rw [mul_one]
    exact p.good laws
  | atom z c =>
    cases r
    rw [mul_one]
    exact p.good laws
  | @fork F V E U D W c a b f kids part dis raw win op l r il ir =>
    cases r with
    | stop =>
      rw [mul_one]
      exact p.good laws
    | @step _ _ _ v z i rest =>
      rw [← mul_assoc]
      have pair := p.descend (a := a) (b := b) laws raw op v
      cases i with
      | true => exact il pair.1 rest
      | false => exact ir pair.2 rest

theorem admissible [Countable α] (laws : RowLaws P.G) (h : Issued c t)
    {D : Finset (Products P)} {T : Finset (Branch (Colours P))}
    (norm : ∀ x, GoodProduct P x → ∃ u, x * action P u ∈ D)
    (ops : ∀ (A B C : State P) (a : Fork A B C), Simple a →
      ∃ w, Branch.change (action P) a.code w ∈ T) :
    (machine P).Admissible (orbitScale (action P) D) T t := by
  have safe {F V} {c : Chart P F V} {t : Source P} (a : Issued c t) (u : Gauges P) :
      (machine P).Safe (orbitScale (action P) D) u t 1 := by
    intro x walk
    exact norm _ (a.intervals laws .start walk)
  induction h with
  | empty c => exact .leaf (safe (.empty c))
  | atom z c => exact .leaf (safe (.atom z c))
  | @fork F V E U D W c a b f kids part dis raw win op l r il ir =>
    exact .fork (fun u => ops _ _ _ _ (a.simple b (c.adjust u) op win))
      (safe (.fork c a b part dis raw win op l r))
      (by intro i; cases i; exact ir; exact il)

end Issued
#print axioms Issued.correct
#print axioms Issued.admissible
end KiwiLean.P25b
