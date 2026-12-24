import KiwiLean.R398.PeelRound

/-!
# Local stopping rule and physical transitions

At a position one either stops with a clock cutoff or a thin white
arc, or performs one complete legal round. The stop check and round
are determined by the position, not by unrevealed bits.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

def Cut (U : Set Site) (x : Frame) (ε M b : ℝ) : Prop :=
  log (radius U)/2 ≤ x.state.clock ∨ (2*π-x.state.angle ≤ ε ∧
    ∃ f : Chart x.sites,
      (siteLaw critical).real (breach (f.image (1-3*ε^(1/2:ℝ))) x.sites x.white) ≤ M*ε^b)

inductive Decision {ι : Type} (U : Set Site) (X : ι → Frame) (i : ι)
    (ε K A M b : ℝ) where
  | halt (cut : Cut U (X i) ε M b)
  | go (early : (X i).state.clock ≤ log (radius U)/2) (r : Round X i ε K A)

namespace Decision

variable {ι : Type} {U : Set Site} {X : ι → Frame} {i : ι} {ε K A M b : ℝ}
  (d : Decision U X i ε K A M b)

def dest : Config → ι :=
  match d with
  | .halt _ => fun _ => i
  | .go _ r => r.dest

theorem valid {ω : Config} (h : Valid U ω (X i).sites (X i).white) :
    Valid U ω (X (d.dest ω)).sites (X (d.dest ω)).white := by
  cases d with
  | halt => exact h
  | go _ r => exact r.tree.valid h

theorem subset (ω : Config) : (X (d.dest ω)).sites ⊆ (X i).sites := by
  cases d with
  | halt => exact Subset.rfl
  | go _ r => exact r.tree.subset ω

theorem progress (ω : Config) : Cut U (X (d.dest ω)) ε M b ∧ d.dest ω = i ∨
    (X (d.dest ω)).sites ⊂ (X i).sites := by
  cases d with
  | halt h => exact Or.inl ⟨h,rfl⟩
  | go _ r => exact Or.inr (r.tree.smaller r.step ω)

theorem untouched (ω ν : Config)
    (same : ∀ x ∈ (X i).sites, x ∉ (X (d.dest ω)).sites → ω x = ν x) :
    d.dest ω = d.dest ν := by
  cases d with
  | halt => rfl
  | go _ r => exact congrArg Prod.fst (r.tree.untouched ω ν same)

theorem active {B : Block} (h : B.Active) (fresh : Fresh B.cell (X i).sites)
    (start : B.start = (X i).state)
    (last : ∀ ω ∈ B.cell, B.next ω = (X (d.dest ω)).state) :
    B.start.clock ≤ log (radius U)/2 ∧ Revealed B ε K A := by
  cases d with
  | halt =>
    obtain ⟨ω,mem,ne⟩ := h
    exact (ne ((last ω mem).trans start.symm)).elim
  | go early r =>
    exact ⟨by rwa [start],r.revealed fresh start last⟩

end Decision

structure Plan (U : Set Site) (ε K A M b : ℝ) where
  pos : Type
  view : pos → Frame
  first : pos
  sites : (view first).sites = U
  exterior : (view first).white = Uᶜ
  starts : (view first).state = initial
  sound : ∀ i, (view i).Sound U
  rule : ∀ i, Decision U view i ε K A M b

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
