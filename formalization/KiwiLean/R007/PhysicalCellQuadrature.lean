import KiwiLean.R007.PhysicalCellWhiteLaw
/-! Exact quadrature on a physical integer cell. For an integer test k
the entire continuum correction at every k uses just one fixed Gaussian
load per cell; it is not a family of O(k) independent error events. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Set Real
open scoped ENNReal NNReal RealInnerProductSpace MeasureTheory ProbabilityTheory

def quadratureTail (i : ℕ) := (physicalCell i).indicator (fun x : ℝ => 1/(i:ℝ) - 1/x)
def quCoeff (i k : ℕ) : ℝ := if k ≤ i then k else 0

theorem quad_bound {i : ℕ} (hi : 0 < i) (x : ℝ) :
    |quadratureTail i x| ≤ (physicalCell i).indicator (fun _ : ℝ => 1/(i:ℝ)^2) x := by
  by_cases h : x ∈ physicalCell i
  · have a : (0:ℝ) < i := by exact_mod_cast hi
    have xi : (i:ℝ) < x := h.1
    have ix : x ≤ (i:ℝ)+1 := h.2
    have xp := a.trans xi
    rw [quadratureTail,indicator_of_mem h,indicator_of_mem h,
      abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le a xi.le))]
    rw [show 1/(i:ℝ)-1/x = (x-i)/((i:ℝ)*x) by field_simp]
    exact (div_le_div_of_nonneg_right (by linarith : x-(i:ℝ) ≤ 1) (mul_pos a xp).le).trans
      (one_div_le_one_div_of_le (sq_pos_of_pos a)
        (by simpa only [sq] using mul_le_mul_of_nonneg_left xi.le a.le))
  · simp [quadratureTail,h]

theorem quadrature_meas (i : ℕ) : Measurable (quadratureTail i) := by
  unfold quadratureTail physicalCell
  exact ((measurable_const.sub (measurable_const.div measurable_id)).indicator measurableSet_Ioc)

theorem quad_cell_mem {i : ℕ} (hi : 0 < i) : MemLp (quadratureTail i) 2 (volume:Measure ℝ) := by
  have E := memLp_indicator_const (μ:=(volume:Measure ℝ)) 2
    (measurableSet_Ioc (a:=(i:ℝ)) (b:=(i:ℝ)+1)).nullMeasurableSet (1/(i:ℝ)^2)
    (Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  apply E.of_le (quadrature_meas _).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
    (Set.indicator_nonneg (fun _ _ => by positivity) x)]
  exact quad_bound hi x

def quLoad (i : ℕ) (hi : 0 < i) : Lp ℝ 2 (volume:Measure ℝ) := (quad_cell_mem hi).toLp _

theorem qu_norm {i : ℕ} (hi : 0 < i) : ‖quLoad i hi‖ ≤ 1/(i:ℝ)^2 := by
  let c := 1/(i:ℝ)^2
  have hc : 0 ≤ c := by unfold c; positivity
  have U : ‖unitCellLoad i‖ = 1 := by
    have E := unitCell_inner_eq i i
    rw [real_inner_self_eq_norm_sq,ite_eq_left rfl] at E
    nlinarith only [E,norm_nonneg (unitCellLoad i)]
  have bound : ‖quLoad i hi‖ ≤ ‖c • unitCellLoad i‖ := by
    apply Lp.norm_le_norm_of_ae_le
    have f : ⇑(quLoad i hi) =ᵐ[volume] quadratureTail i := MemLp.coeFn_toLp _
    have g : ⇑(unitCellLoad i) =ᵐ[volume] (physicalCell i).indicator (fun _ : ℝ => 1) := indicatorConstLp_coeFn
    filter_upwards [f,g,Lp.coeFn_smul c (unitCellLoad i)] with x fx gx sx
    rw [fx,sx]
    change ‖quadratureTail i x‖ ≤ ‖c*(unitCellLoad i x)‖
    rw [gx,Real.norm_eq_abs]
    have Q := quad_bound hi x
    by_cases h : x∈physicalCell i
    · simpa only [indicator_of_mem h,mul_one,Real.norm_eq_abs,abs_of_nonneg hc] using Q
    · simp [quadratureTail,h]
  simpa only [norm_smul,U,mul_one,Real.norm_eq_abs,abs_of_nonneg hc] using bound

theorem cell_error_identity {i : ℕ} (hi : 0 < i) (k : ℕ) {x : ℝ} (h : x ∈ physicalCell i) :
    min 1 ((k:ℝ)/i) - min 1 ((k:ℝ)/x) = quCoeff i k * quadratureTail i x := by
  have ai : (0:ℝ) < i := by exact_mod_cast hi
  have ix : (i:ℝ) < x := h.1
  have xp := ai.trans ix
  unfold quadratureTail quCoeff
  rw [indicator_of_mem h]
  by_cases t : k ≤ i
  · have ti : (k:ℝ) ≤ i := by exact_mod_cast t
    rw [ite_eq_left t,min_eq_right ((div_le_one ai).mpr ti),
      min_eq_right ((div_le_one xp).mpr (ti.trans ix.le))]
    ring
  · have ki : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k by omega)
    rw [ite_eq_right t,zero_mul,min_eq_left ((one_le_div ai).mpr (by linarith)),
      min_eq_left ((one_le_div xp).mpr (h.2.trans ki)),sub_self]

#print axioms qu_norm
#print axioms cell_error_identity
end KiwiLean.R007.BlockFourier
