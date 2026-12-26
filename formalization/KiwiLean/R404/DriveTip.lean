import KiwiLean.R404.DrivePeak

/-! The actual cumulative lift sampled at a deterministic clock level.
For any two times in an interval its oscillation is bounded by the
two signed running maxima. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b)

def driver (ω : Config) (s : ℝ) := (sample P s (fun _ _ => 1) ω).1

theorem peak_nonneg (s t v : ℝ) (k : ℕ) (y : P.pos) (ω : Config) :
    0 ≤ peak P s t v k y ω := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [peak]
    cases P.rule y with
    | halt => exact le_rfl
    | go _ _ => exact le_max_left _ _

theorem lift_prefix {s t z : ℝ} (sz : s ≤ z) (zt : z ≤ t)
    (v : ℝ) (k : ℕ) (y : P.pos) (ω : Config) :
    v*((stats P z (fun _ _ => 1) k y ω).1 - (stats P s (fun _ _ => 1) k y ω).1)
      ≤ peak P s t v k y ω := by
  induction k generalizing y with
  | zero => simp [stats,peak]
  | succ k ih =>
    by_cases hz : (P.view y).state.clock < z
    · cases active : P.rule y with
      | halt =>
        by_cases hs : (P.view y).state.clock < s <;> simp [stats,hs,hz,active,peak]
      | go _ r =>
        rw [peak,active]
        refine le_trans ?_ (le_max_right _ _)
        have h := ih (r.dest ω)
        by_cases hs : (P.view y).state.clock < s
        · have miss : (P.view y).state.clock ∉ Ico s t := fun ht => hs.not_ge ht.1
          simp only [stats,ite_eq_left hs,ite_eq_left hz,active,Prod.fst_add,window,
            ite_eq_right miss,mul_zero,zero_mul,zero_add,add_sub_add_left_eq_sub]
          exact h
        have mem : (P.view y).state.clock ∈ Ico s t := ⟨le_of_not_gt hs,hz.trans_le zt⟩
        simp only [stats,ite_eq_right hs,ite_eq_left hz,active,Prod.fst_add,window,
          ite_eq_left mem,one_mul,mul_one,Prod.fst_zero,sub_zero,mul_add]
        have e : (stats P s (fun _ _ => 1) k (r.dest ω) ω).1 = 0 := by
          have later : ¬ (P.view (r.dest ω)).state.clock < s :=
            not_lt.mpr (mem.1.trans (sub_nonneg.mp (r.kinetic ω).jump.elapsed))
          cases k <;> simp [stats,later]
        rw [e,sub_zero] at h
        exact add_le_add le_rfl h
    have hs : ¬ (P.view y).state.clock < s := fun l => hz (l.trans_le sz)
    simp only [stats,ite_eq_right hs,ite_eq_right hz,sub_self,mul_zero]
    exact peak_nonneg P _ _ _ _ _ _

theorem excursion_or {s t z h : ℝ} {ω : Config} (sz : s ≤ z) (zt : z ≤ t)
    (high : h ≤ |driver P ω z - driver P ω s|) :
    ω ∈ excursion P s t 1 h ∪ excursion P s t (-1) h := by
  rcases le_abs.mp high with x|x
  · exact Or.inl (x.trans (by simpa only [driver,sample,one_mul] using lift_prefix P sz zt 1 U.ncard P.first ω))
  exact Or.inr (x.trans (by simpa only [driver,sample,neg_one_mul] using lift_prefix P sz zt (-1) U.ncard P.first ω))

#print axioms excursion_or

end
end KiwiLean.R404.Triangular.Drive
