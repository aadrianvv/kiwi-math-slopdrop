import KiwiLean.R398.PeelPower

/-!
# A common binary tree for the physical exploration and both Cardy tests

Each internal node queries the same tile in all three pictures.
A leaf specifies the next physical position and the signed accumulated
tip motion. The index type of positions is arbitrary; no bound on
the number of possible marked domains is built in.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

structure Frame where
  sites : Set Site
  white : Set Site
  state : State

structure Frame.Sound (X : Frame) (U : Set Site) : Prop where
  zero : (0:Site) ∈ X.sites
  pos : 0 < radius X.sites
  clock : X.state.clock = log (radius U) - log (radius X.sites)

inductive Tree {ι : Type} (X : ι → Frame) :
    Set Site → Set Site → Quad → Quad → Type where
  | leaf {Q R : Quad} (i : ι) (w : ℝ) : Tree X (X i).sites (X i).white Q R
  | ask {V W : Set Site} {Q R : Quad} (p : Site) (a : available V W p)
      (q r : Bool → Quad) (hq : ∀ c, Reveal Q (q c) p c) (hr : ∀ c, Reveal R (r c) p c)
      (rest : ∀ c, Tree X (keep V p) (advance W p c) (q c) (r c)) : Tree X V W Q R

namespace Tree

variable {ι : Type} {X : ι → Frame} {V W : Set Site} {Q R : Quad}

def result {V W : Set Site} {Q R : Quad} : Tree X V W Q R → Config → ι × ℝ
  | .leaf i w,_ => (i,w)
  | .ask p _ _ _ _ _ rest,ω => (rest (ω p)).result ω

def first {V W : Set Site} {Q R : Quad} : Tree X V W Q R → Scan Q
  | .leaf _ _ => .done _
  | .ask p _ q _ hq _ rest => .ask p q hq (fun c => (rest c).first)

def second {V W : Set Site} {Q R : Quad} : Tree X V W Q R → Scan R
  | .leaf _ _ => .done _
  | .ask p _ _ r _ hr rest => .ask p r hr (fun c => (rest c).second)

def queries {V W : Set Site} {Q R : Quad} : Tree X V W Q R → Prop
  | .leaf _ _ => False
  | .ask _ _ _ _ _ _ _ => True

variable (T : Tree X V W Q R)

theorem subset (ω : Config) : (X (T.result ω).1).sites ⊆ V := by
  induction T with
  | leaf => exact Subset.rfl
  | ask p a q r hq hr rest ih => exact (ih (ω p)).trans (Strategy.reduces a).1

theorem smaller (h : T.queries) (ω : Config) : (X (T.result ω).1).sites ⊂ V := by
  cases T with
  | leaf => exact False.elim h
  | ask p a q r hq hr rest =>
    exact ssubset_of_subset_of_ssubset ((rest (ω p)).subset ω) (Strategy.reduces a)

theorem valid {U : Set Site} {ω : Config} (h : Valid U ω V W) :
    Valid U ω (X (T.result ω).1).sites (X (T.result ω).1).white := by
  induction T with
  | leaf => exact h
  | ask p a q r hq hr rest ih => exact ih (ω p) (h.update a)

theorem untouched (ω ν : Config)
    (same : ∀ x ∈ V, x ∉ (X (T.result ω).1).sites → ω x = ν x) :
    T.result ω = T.result ν := by
  induction T with
  | leaf => rfl
  | ask p a q r hq hr rest ih =>
    have gone : p ∉ (X ((rest (ω p)).result ω).1).sites :=
      fun h => (keep_mem ((rest (ω p)).subset ω h)).2 rfl
    have read := same p a.1 gone
    rw [result,result,← read]
    exact ih _ (fun x hx out => same x (keep_mem hx).1 out)

theorem finite : (range T.result).Finite := by
  induction T with
  | leaf i w => exact (finite_singleton (i,w)).subset (by rintro _ ⟨ω,rfl⟩;rfl)
  | ask p _ _ _ _ _ rest ih =>
    apply (finite_iUnion ih).subset
    rintro _ ⟨ω,rfl⟩
    exact mem_iUnion.mpr ⟨ω p,ω,rfl⟩

theorem integrable (fin : V.Finite) (f : ℝ → ℝ) :
    Integrable (fun ω => f (T.result ω).2) (siteLaw critical) := by
  have m : Measurable (fun ω => f (T.result ω).2) := by
    apply finite_local_measurable fin
    intro ω ν he
    rw [T.untouched ω ν fun x hx _ => he x hx]
  obtain ⟨C,b⟩ := (T.finite.image (fun z => ‖f z.2‖)).bddAbove
  exact Integrable.mono' (integrable_const C) m.aestronglyMeasurable
    (Eventually.of_forall (fun ω => b ⟨T.result ω,⟨ω,rfl⟩,rfl⟩))

end Tree

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
