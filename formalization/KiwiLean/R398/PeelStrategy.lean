import KiwiLean.R398.PeelInvariant

/-!
# Termination and correctness of a binary exploration strategy

Any adaptive choice of the next legal tile gives the same final core,
including when zero is removed. Existence of a finite strategy is proved
by decreasing the number of unqueried sites. This result is independent
of a conformal chart or estimates on the path.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Cardy
open scoped Topology
noncomputable section

inductive Strategy : Set Site → Set Site → Type where
  | done {V W : Set Site} (h : finished V W) : Strategy V W
  | ask {V W : Set Site} (p : Site) (h : available V W p)
      (rest : ∀ c : Bool, Strategy (keep V p) (advance W p c)) : Strategy V W

namespace Strategy

def result {V W : Set Site} : Strategy V W → Config → Set Site
  | .done _,_ => V
  | .ask p _ rest,ω => (rest (ω p)).result ω

def queries {V W : Set Site} : Strategy V W → Config → ℕ
  | .done _,_ => 0
  | .ask p _ rest,ω => (rest (ω p)).queries ω + 1

theorem reduces {V W : Set Site} {p : Site} (h : available V W p) :
    keep V p ⊂ V := by
  refine ⟨fun _ hx => (keep_mem hx).1,?_⟩
  intro sub
  exact (keep_mem (sub h.1)).2 rfl

theorem exists_strategy {V W : Set Site} (fin : V.Finite) : Nonempty (Strategy V W) := by
  classical
  by_cases done : finished V W
  · exact ⟨.done done⟩
  · obtain ⟨p,h⟩ := not_forall.mp done
    have a := not_not.mp h
    have lt := ncard_lt_ncard (reduces a) fin
    exact ⟨.ask p a fun c => Classical.choice
      (exists_strategy (W := advance W p c) (fin.subset (reduces a).1))⟩
termination_by V.ncard

theorem query_bound {V W : Set Site} (S : Strategy V W) (fin : V.Finite) (ω : Config) :
    S.queries ω ≤ V.ncard := by
  induction S with
  | done => exact Nat.zero_le _
  | ask p h rest ih =>
    exact (Nat.succ_le_succ (ih (ω p) (fin.subset (reduces h).1))).trans
      (ncard_lt_ncard (reduces h) fin)

theorem correct {V W U : Set Site} (S : Strategy V W) {ω : Config} (h : Valid U ω V W) :
    S.result ω = core U ω := by
  induction S with
  | done e => exact h.exact_core e
  | ask p a rest ih => exact ih (ω p) (h.update a)

theorem computes {U : Set Site} (dom : Domain U) :
    ∃ S : Strategy U Uᶜ, ∀ ω : Config,
      S.queries ω ≤ U.ncard ∧ S.result ω = core U ω := by
  obtain ⟨S⟩ := exists_strategy (W := Uᶜ) dom.1
  exact ⟨S,fun ω => ⟨S.query_bound dom.1 ω,S.correct (valid_initial dom ω)⟩⟩

end Strategy

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
