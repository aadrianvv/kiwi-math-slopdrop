import KiwiLean.R404.DriveArcIterate

/-! Evaluate a finite list of tests in successively retained random
domains. Each new wiring depends on the mesh, the level and the actual
domain returned by the preceding level. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {V W B : Set Site} {ω ν : Config}

variable {g : ℕ → Set Site → Config → ℝ} {a L e : ℝ} {f : Config → ℝ}

abbrev Wiring := ℕ → Set Site → Set Site
abbrev Reading := ℕ → Set Site → Config → ℝ

def stack : ℕ → (ℕ → Wiring) → (ℕ → Reading) → Reading
  | 0,_,_ => fun _ _ _ => 1
  | m+1,Y,H => descend (Y 0) (H 0) (stack m (fun i => Y (i+1)) (fun i => H (i+1)))

theorem stack_law (m : ℕ) {Y : ℕ → Wiring} {H : ℕ → Reading} {b : ℕ → ℝ}
    (law : ∀ i, Continuation (H i) (b i))
    (sep : ∀ i n V, Domain V → Disjoint V (Y i n V))
    (ext : ∀ i n V, Domain V → Exterior V (Y i n V) (H i n V)) :
    Continuation (stack m Y H) (∏ i ∈ Finset.range m, b i) := by
  induction m generalizing H Y b with
  | zero =>
    rw [stack,Finset.range_zero,Finset.prod_empty]
    refine ⟨fun _ _ _ _ _ => rfl,fun _ _ _ => ⟨zero_le_one,le_rfl⟩,⟨zero_le_one,le_rfl⟩,?_⟩
    intro ε ep
    exact ⟨0,fun _ _ _ _ _ => by simpa using ep⟩
  | succ m ih =>
    rw [stack,Finset.prod_range_succ',mul_comm]
    exact (law 0).descend
      (ih (Y:=fun i => Y (i+1)) (H:=fun i => H (i+1)) (b:=fun i => b (i+1))
        (fun i => law _) (fun i => sep _) (fun i => ext _)) (sep 0) (ext 0)

#print axioms stack_law

end Shadow

end
end KiwiLean.R404.Triangular.Drive
