import KiwiLean.R404.DriveOne
import KiwiLean.R404.DriveFresh

/-! The compensated characteristic process along a single
peeling history. Each frequency may depend on the position
and remaining step count. All steps read one common field. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "μ" => siteLaw critical

variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b)
    (T : ℝ) (f : ℕ → P.pos → ℝ)

def run : ℕ → P.pos → Config → ℂ
  | 0,_,_ => 1
  | k+1,i,ω =>
    if (P.view i).state.clock < T then
      match P.rule i with
      | .halt _ => 1
      | .go _ r => turn r (f k i) ω * run k (r.dest ω) ω
    else 1

theorem read_run (k : ℕ) (i : P.pos) : Reads (P.view i).sites (run P T f k i) := by
  induction k generalizing i with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    intro ω ν he
    rw [run,run]
    split
    · cases P.rule i with
      | halt => rfl
      | go _ r =>
        have same := read_round r ω ν he
        have d : r.dest ω = r.dest ν := congrArg Prod.fst same
        have x := ih (r.dest ω) ω ν (fun s hs => he s (r.tree.subset ω hs))
        simp only [← d,x]
        simp only [turn,Round.dest,step,Function.comp_apply,Round.tip,same]
    rfl

theorem go {k : ℕ} {i : P.pos} {h} (before : (P.view i).state.clock < T)
    (r : Round P.view i ε K A) (active : P.rule i = .go h r) :
    (∫ ω, run P T f (k+1) i ω ∂μ) =
      ∫ ω, turn r (f k i) ω * (∫ ν, run P T f k (r.dest ω) ν ∂μ) ∂μ := by
  let g := fun z : P.pos × ℝ => fun ν =>
    factor (f k i) z.2 (dt (P.view i).state (P.view z.1).state) * run P T f k z.1 ν
  have eq := conditional r g fun z ω ν e =>
    congrArg (_ * ·) (read_run P T f k z.1 ω ν e)
  simp only [run,ite_eq_left before,active]
  unfold g at eq
  simp_rw [integral_const_mul] at eq
  exact eq

#print axioms go

end
end KiwiLean.R404.Triangular.Drive
