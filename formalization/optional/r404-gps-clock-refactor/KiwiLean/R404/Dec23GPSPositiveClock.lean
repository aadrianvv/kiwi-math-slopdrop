import KiwiLean.R404.Dec23GPSFourRays
import KiwiLean.R404.TriangularClockSquare

/-! No sharp arm asymptotics or shape calibration are needed to rule out
the degenerate clock once the mesh denominator reaches one. Four alternating
coordinate rays supply an explicit positive-probability cylinder. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Clock
open GPSRays KiwiLean.R398.Arm

private def compass : Fin 4 → Fin 6 := ![0,1,3,4]

private theorem compass_mono : StrictMono compass := by decide

private theorem compass_ray (i : Fin 4) : neighbor (compass i) = ray i 0 := by
  fin_cases i <;> decide

theorem fourArm_pos {R : ℝ} (hR : 1 ≤ R) : 0 < fourArm R := by
  have yes : color ∈ alternating (unitRim R⁻¹) := by
    rw [alternating_unit hR]
    obtain ⟨k,hk⟩ := exists_nat_ge (2*R)
    refine ⟨⟨compass,compass_mono,true,fun i => range (ray i),rays_disjoint,?_,?_⟩⟩
    · rintro i x ⟨j,rfl⟩
      have hh := ray_colored i j
      refine ⟨hh.1,hh.2.trans ?_⟩
      fin_cases i <;> decide
    · intro i
      refine ⟨ray i k,(exterior_sandwich R).1 ?_,?_⟩
      · change 2*R ≤ euclideanRadius (ray i k)
        rw [ray_radius]
        linarith
      · rw [compass_ray]
        exact ray_walk i k
  apply finite_bias_support (p:=critical) (by norm_num [critical]) color
    ((finite_euclideanDisk (2*R+2)).subset (sdiff_subset (t:={0})))
  intro ν eq
  exact ((reads_unit hR) eq).mp yes

theorem fourArm_eventually_pos : ∀ᶠ R : ℝ in atTop, 0 < fourArm R :=
  (eventually_ge_atTop (1:ℝ)).mono fun _ => fourArm_pos

theorem fourArm_small_eq_zero {R : ℝ} (hp : 0 < R) (hR : R < 1/4) : fourArm R = 0 := by
  have no : alternating (rim R) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    rintro ω ⟨A⟩
    obtain ⟨t,⟨z,ht,hb⟩,w⟩ := A.reaches 0
    exact (A.colored 0 t w.target_mem).1 (only_center_tile ht (hb.trans_lt hR))
  simp [fourArm,unitRim_eq hp,weight,no]

#print axioms fourArm_pos
#print axioms fourArm_eventually_pos
#print axioms fourArm_small_eq_zero
end KiwiLean.R404.Triangular.Clock
