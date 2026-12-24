module

public import KiwiLean.S0689.Weighted
public import Mathlib.Analysis.Normed.Lp.lpSpace

@[expose] public section

namespace KiwiLean.S0689.Weighted

noncomputable section

open scoped ENNReal

abbrev Lp := lp (fun _ : ℕ ↦ ℝ) 1

def toLpFun (A : PositiveWeights) (x : Seq A) : ℕ → ℝ :=
  fun i ↦ A.coeff i * (x.val i : ℝ)

theorem memLp_toLpFun (A : PositiveWeights) (x : Seq A) :
    Memℓp (toLpFun A x) 1 := by
  apply memℓp_gen
  apply x.property.congr
  intro i
  simp [toLpFun, weightTerm, Real.norm_eq_abs, abs_of_pos (A.pos i)]

def toLp (A : PositiveWeights) (x : Seq A) : Lp :=
  ⟨toLpFun A x, memLp_toLpFun A x⟩

@[simp] theorem toLp_apply (A : PositiveWeights) (x : Seq A) (i : ℕ) :
    toLp A x i = A.coeff i * (x.val i : ℝ) := rfl

theorem norm_toLp (A : PositiveWeights) (x : Seq A) :
    ‖toLp A x‖ = weightedNorm A x.val := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp [toLp, toLpFun, weightedNorm, weightTerm, Real.norm_eq_abs,
    abs_of_pos (A.pos _)]

@[simp] theorem toLp_zero (A : PositiveWeights) : toLp A 0 = 0 := by
  apply lp.ext
  funext i
  simp

@[simp] theorem toLp_add (A : PositiveWeights) (x y : Seq A) :
    toLp A (x + y) = toLp A x + toLp A y := by
  apply lp.ext
  funext i
  simp
  ring

@[simp] theorem toLp_neg (A : PositiveWeights) (x : Seq A) :
    toLp A (-x) = -toLp A x := by
  apply lp.ext
  funext i
  simp

@[simp] theorem toLp_sub (A : PositiveWeights) (x y : Seq A) :
    toLp A (x - y) = toLp A x - toLp A y := by
  apply lp.ext
  funext i
  simp
  ring

theorem dist_toLp (A : PositiveWeights) (x y : Seq A) :
    dist (toLp A x) (toLp A y) = dist x y := by
  rw [dist_eq_norm, ← toLp_sub, norm_toLp]
  rfl

theorem isometry_toLp (A : PositiveWeights) : Isometry (toLp A) := by
  rw [isometry_iff_dist_eq]
  exact dist_toLp A

theorem toLp_injective (A : PositiveWeights) : Function.Injective (toLp A) :=
  (isometry_toLp A).injective

def IsIntegerCoordinate (A : PositiveWeights) (f : Lp) (i : ℕ) : Prop :=
  ∃ z : ℤ, f i = A.coeff i * (z : ℝ)

theorem isClosed_scaled_intRange (A : PositiveWeights) (i : ℕ) :
    IsClosed (Set.range fun z : ℤ ↦ A.coeff i * (z : ℝ)) := by
  rw [show Set.range (fun z : ℤ ↦ A.coeff i * (z : ℝ)) =
    (fun y : ℝ ↦ y / A.coeff i) ⁻¹' Set.range ((↑) : ℤ → ℝ) by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        refine ⟨z, ?_⟩
        dsimp
        field_simp [ne_of_gt (A.pos i)]
      · rintro ⟨z, hz⟩
        refine ⟨z, ?_⟩
        dsimp at hz ⊢
        have h := (div_eq_iff (ne_of_gt (A.pos i))).mp hz.symm
        rw [h]
        ring]
  exact Real.isClosed_range_intCast.preimage (continuous_id.div_const _)

theorem isClosed_isIntegerCoordinate (A : PositiveWeights) (i : ℕ) :
    IsClosed {f : Lp | IsIntegerCoordinate A f i} := by
  unfold IsIntegerCoordinate
  rw [show {f : Lp | ∃ z : ℤ, f i = A.coeff i * (z : ℝ)} =
    (fun f : Lp ↦ f i) ⁻¹' (Set.range fun z : ℤ ↦ A.coeff i * (z : ℝ)) by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_range]
      constructor <;> rintro ⟨z, hz⟩ <;> exact ⟨z, hz.symm⟩]
  exact (isClosed_scaled_intRange A i).preimage
    (lp.lipschitzWith_one_eval 1 i).continuous

theorem range_toLp_eq (A : PositiveWeights) :
    Set.range (toLp A) = {f : Lp | ∀ i, IsIntegerCoordinate A f i} := by
  ext f
  constructor
  · rintro ⟨x, rfl⟩ i
    exact ⟨x.val i, rfl⟩
  · intro hf
    let z : ℕ → ℤ := fun i ↦ Classical.choose (hf i)
    have hz : ∀ i, f i = A.coeff i * (z i : ℝ) := fun i ↦ Classical.choose_spec (hf i)
    have hsum : SummableWeighted A z := by
      apply ((lp.memℓp f).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).congr
      intro i
      rw [hz i]
      simp [weightTerm, Real.norm_eq_abs, abs_of_pos (A.pos i)]
    refine ⟨⟨z, hsum⟩, ?_⟩
    apply lp.ext
    funext i
    exact (hz i).symm

theorem isClosed_range_toLp (A : PositiveWeights) : IsClosed (Set.range (toLp A)) := by
  rw [range_toLp_eq, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_isIntegerCoordinate A i

instance (A : PositiveWeights) : IsClosed (Set.range (toLp A)) :=
  isClosed_range_toLp A

instance (A : PositiveWeights) : CompleteSpace (Set.range (toLp A)) :=
  IsClosed.completeSpace_coe

def toLpRangeEquiv (A : PositiveWeights) : Seq A ≃ᵢ Set.range (toLp A) where
  toEquiv := Equiv.ofInjective (toLp A) (toLp_injective A)
  isometry_toFun := isometry_toLp A

instance (A : PositiveWeights) : CompleteSpace (Seq A) :=
  (toLpRangeEquiv A).completeSpace

end

end KiwiLean.S0689.Weighted
