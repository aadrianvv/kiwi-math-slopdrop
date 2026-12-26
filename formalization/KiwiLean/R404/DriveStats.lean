import KiwiLean.R404.DriveMoments

/-! Record the weighted signed tip lift and the corresponding
conformal clock on one lattice exploration. The weights may
be selected at each position before the next reveal. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b)
    (T : ℝ) (f : ℕ → P.pos → ℝ)

def stats : ℕ → P.pos → Config → ℝ × ℝ
  | 0,_,_ => 0
  | k+1,i,ω =>
    if (P.view i).state.clock < T then
      match P.rule i with
      | .halt _ => 0
      | .go _ r => (f k i * r.tip ω, (f k i)^2 * step r ω) + stats k (r.dest ω) ω
    else 0

def sample := stats P T f U.ncard P.first

theorem read_stats (k : ℕ) (i : P.pos) : Reads (P.view i).sites (stats P T f k i) := by
  induction k generalizing i with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    intro ω ν he
    rw [stats,stats]
    split
    · cases P.rule i with
      | halt => rfl
      | go _ r =>
        have same := read_round r ω ν he
        have d : r.dest ω = r.dest ν := congrArg Prod.fst same
        have x := ih (r.dest ω) ω ν (fun s hs => he s (r.tree.subset ω hs))
        simp only [← d,x]
        simp only [Round.dest,step,Function.comp_apply,Round.tip,same]
    rfl

theorem sample_measurable (fin : U.Finite) : Measurable (sample P T f) :=
  finite_local_measurable (show (P.view P.first).sites.Finite by rwa [P.sites])
    (read_stats P T f _ _)

theorem spent (sm : ∀ k i, |f k i| ≤ 1) (k : ℕ) (i : P.pos) (ω : Config)
    (h : (P.view i).state.clock ≤ T+2*mesh ε^2) :
    (stats P T f k i ω).2 ≤ T+2*mesh ε^2 - (P.view i).state.clock := by
  induction k generalizing i with
  | zero => exact sub_nonneg.mpr h
  | succ k ih =>
    rw [stats]
    split
    · rename_i early
      cases P.rule i with
      | halt => exact sub_nonneg.mpr h
      | go _ r =>
        have d := (r.kinetic ω).jump
        have up : (P.view (r.dest ω)).state.clock - (P.view i).state.clock ≤ 2*mesh ε^2 :=
          d.tick
        have low : 0 ≤ (P.view (r.dest ω)).state.clock - (P.view i).state.clock := d.elapsed
        have a := ih (r.dest ω) (by linarith)
        have b := pow_le_pow_left₀ (abs_nonneg _) (sm k i) 2
        rw [sq_abs,one_pow] at b
        change (f k i)^2*((P.view (r.dest ω)).state.clock-(P.view i).state.clock) +
          (stats P T f k (r.dest ω) ω).2 ≤ _
        linarith only [a,mul_le_mul_of_nonneg_right b low]
    exact sub_nonneg.mpr h

#print axioms spent

end
end KiwiLean.R404.Triangular.Drive
