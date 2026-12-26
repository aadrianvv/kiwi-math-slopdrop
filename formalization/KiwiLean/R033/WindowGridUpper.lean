import KiwiLean.R033.CompleteUpperEdge
import KiwiLean.R033.PhysicalNearTighten
import KiwiLean.P4b.FBMExistence

/-! A fixed fraction of finite-window survival pays for adding
the independent upper tail on every countable test grid. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem window_grid_upper (G : PathLaw stationary) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a b : ℝ}, 0 < a → 2*a ≤ b →
    ∀ (Q : PathLaw (windowKernel a b)) {ι : Type} [Countable ι] (t : ι → ℝ),
      (∀ i, a ≤ exp (t i) ∧ exp (t i) ≤ b) →
      c * Q.μ.real {z | ∀ i, Q.X (t i) z ≤ 0} ≤ G.μ.real {z | ∀ i, G.X (t i) z ≤ 0} := by
  obtain ⟨F⟩ := exists_fbm (1/2) (by constructor <;> norm_num)
  obtain ⟨p,hp,U⟩ := exterior_ou_cap F G
  obtain ⟨L,_,tighten⟩ := physical_near_tighten
  let e := fun j : ℕ => exp (-1/2)^j
  have ep : 0 < exp (-1/2) := exp_pos _
  have lt : exp (-1/2) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have he (j) : e j ∈ Icc 0 1 := ⟨pow_nonneg ep.le _,pow_le_one₀ ep.le lt.le⟩
  have es : Summable e := summable_geometric_of_lt_one ep.le lt
  let d := exp (-L*∑' j, e j)
  refine ⟨p*d,mul_pos hp (exp_pos _),?_⟩
  intro a b ap wide Q ι _ t band
  have bp : 0 < b := by linarith
  let c := log b
  let zone := fun i => nearZone (t i) c c
  have time (i) : t i ≤ c := (le_log_iff_exp_le bp).mpr (band i).2
  have cap (i) : exteriorWall c (t i) ≤ e (zone i) := by
    have le : (zone i : ℝ) ≤ |t i-c| := by
      simp only [zone,nearZone,min_self,distanceZone]
      exact Nat.floor_le (abs_nonneg _)
    rw [abs_of_nonpos (sub_nonpos.mpr (time i))] at le
    unfold exteriorWall e
    rw [←Real.exp_nat_mul]
    exact exp_le_exp.mpr (by linarith)
  let A := {z | ∀ i, Q.X (t i) z ≤ 0 - e (zone i)}
  let B := {z | ∀ i, exteriorWeight c (t i)*G.X (t i) z ≤ exteriorWall c (t i)}
  have low : d * Q.μ.real {z | ∀ i, Q.X (t i) z ≤ 0} ≤ Q.μ.real A :=
    tighten ap wide Q t (fun _ => 0) c c e he es band (fun _ => le_rfl)
  have tail : p ≤ G.μ.real B := U c t time
  apply le_trans _ (completed_window_countable G Q t)
  rw [mul_assoc]
  apply (mul_le_mul tail low (mul_nonneg (exp_pos _).le measureReal_nonneg)
    measureReal_nonneg).trans
  rw [mul_comm,←measureReal_prod_prod]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro z ⟨hz,hg⟩ i
  have e1 := hz i
  have e2 := (hg i).trans (cap i)
  rw [edge_at_clock bp]
  change Q.X (t i) z.1 + exteriorWeight c (t i)*G.X (t i) z.2 ≤ 0
  linarith only [e1,e2]

#print axioms window_grid_upper
end KiwiLean.R033
