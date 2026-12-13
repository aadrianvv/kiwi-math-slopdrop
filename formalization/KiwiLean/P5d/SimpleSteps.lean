import KiwiLean.P5d.PositiveRescaling

/-! The simple walk uses ordinary unit coordinate steps. The law
of each direction is uniform on the 2d signed axes; no continuous
model or scaling assumption is imposed on the input. -/
namespace KiwiLean.P5d.Simple
open MeasureTheory ProbabilityTheory Finset Matrix
noncomputable section

abbrev Direction (d : ℕ) := Fin d × Bool

variable {d : ℕ}

def directions (d : ℕ) : Measure (Direction d) := Measure.uniformOfFinset univ

def axis (a : Direction d) (i : Fin d) : ℝ :=
  if a.1 = i then cond a.2 1 (-1) else 0

def steps {Ω : Type} (Y : Ω → ℕ → Direction d) (ω : Ω) : ℕ → VectorD d :=
  axis ∘ Y ω

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℕ → Direction d}

private theorem average {Z : Ω → Direction d} (h : HasLaw Z (directions d) μ)
    (f : Direction d → ℝ) :
    (∫ ω, f (Z ω) ∂μ) =
      ((d:ℝ)*2)⁻¹ * ∑ i : Fin d, (f (i,true) + f (i,false)) := by
  have : IsProbabilityMeasure (directions d) := h.isProbabilityMeasure_iff.mp inferInstance
  refine (h.integral_comp (measurable_of_finite f).aestronglyMeasurable).trans ?_
  rw [integral_fintype .of_finite]
  simp only [measureReal_def,directions,Measure.uniformOfFinset_apply_singleton,
    mem_univ,ite_true,card_univ,Direction,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    ENNReal.toReal_inv,Nat.cast_mul,Nat.cast_ofNat,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
  rw [← mul_sum,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]

theorem center (h : HasLaw (fun ω ↦ Y ω 0) (directions d) μ) (i : Fin d) :
    (∫ ω, steps Y ω 0 i ∂μ) = 0 := by
  refine (average h (fun a ↦ axis a i)).trans ?_
  have he (j : Fin d) : axis (j,true) i + axis (j,false) i = 0 := by
    by_cases hj : j = i <;> simp [axis,hj]
  simp only [he,sum_const_zero,mul_zero]

theorem iid (hm : Measurable Y) (hi : iIndepFun (fun n ω ↦ Y ω n) μ)
    (h : ∀ n, HasLaw (fun ω ↦ Y ω n) (directions d) μ) : WalkIID (steps Y) μ := by
  have ha : Measurable (axis (d := d)) := measurable_of_finite _
  have hx : Measurable (steps Y) :=
    measurable_pi_iff.mpr (fun n ↦ ha.comp ((measurable_pi_apply n).comp hm))
  refine ⟨hx,hi.comp (fun _ ↦ axis) (fun _ ↦ ha),
    fun n ↦ ((h 0).identDistrib (h n)).comp ha,center (Y := Y) (h 0),?_⟩
  intro i
  have hme : Measurable (fun ω ↦ steps Y ω 0 i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply 0).comp hx)
  apply MemLp.of_bound hme.aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro ω
  change ‖axis (Y ω 0) i‖ ≤ 1
  unfold axis
  split
  · cases (Y ω 0).2 <;> simp
  · simp

theorem covariance (h : HasLaw (fun ω ↦ Y ω 0) (directions d) μ) :
    stepCovariance (steps Y) μ = (d:ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  rw [stepCovariance,Matrix.of_apply,ProbabilityTheory.covariance,center (Y := Y) h i,center (Y := Y) h j]
  simp only [sub_zero]
  refine (average h (fun a ↦ axis a i * axis a j)).trans ?_
  have he (k : Fin d) :
      axis (k,true) i * axis (k,true) j + axis (k,false) i * axis (k,false) j =
        if k = i then (if i = j then (2:ℝ) else 0) else 0 := by
    by_cases hk : k = i
    · subst k
      by_cases hj : i = j <;> norm_num [axis,hj]
    · simp [axis,hk]
  simp only [he,sum_ite_eq',mem_univ,ite_true,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  split <;> ring

#print axioms iid
#print axioms covariance
end
end KiwiLean.P5d.Simple
