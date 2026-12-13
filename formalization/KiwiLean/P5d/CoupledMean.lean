import KiwiLean.P5d.Retention

/-! Fubini comparison of the continuous optimum and the finite
Gaussian gap optimum. Local survival is required separately for each
time; the comparison pays only the probability of bad source paths. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {N d L m : ℕ} {a D s g : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {B : ProbabilityMeasure (WalkPath d)}

private theorem compare_off {E : Set (WalkPath d)} {A : ℝ} {F : WalkPath d → ℝ}
    (hi : Integrable F (B : Measure (WalkPath d))) (hf : ∀ f, 0 ≤ F f) (hA : 0 ≤ A)
    (h : ∀ f ∉ E, (count N f:ℝ) ≤ A * F f) :
    cellMean N B ≤ A * (∫ f, F f ∂(B : Measure (WalkPath d))) +
      (B : Measure (WalkPath d)).real E * N := by
  let μ := (B : Measure (WalkPath d))
  let G := toMeasurable μ E
  have hm : MeasurableSet G := measurableSet_toMeasurable _ _
  have he : μ.real G = μ.real E := congrArg ENNReal.toReal (measure_toMeasurable (μ := μ) E)
  have hc : Integrable (fun f : WalkPath d ↦ (count N f:ℝ)) μ :=
    integrable_layers (φ := fun k ↦ (k:ℝ)) _ (count_le N)
      (fun j ↦ (count_closed N j).measurableSet) (by simp)
  have hu : Integrable (fun x ↦ A*F x) μ := hi.const_mul A
  have hv : Integrable (G.indicator (fun _ ↦ (N:ℝ))) μ :=
    (integrable_const _).indicator hm
  have hh : (fun f ↦ (count N f:ℝ)) ≤
      (fun f ↦ A * F f) + G.indicator (fun _ ↦ (N:ℝ)) := by
    intro f
    rw [Pi.add_apply]
    by_cases hw : f ∈ G
    · rw [Set.indicator_of_mem hw]
      exact (Nat.cast_le.mpr (count_le N f)).trans (le_add_of_nonneg_left (mul_nonneg hA (hf _)))
    · rw [Set.indicator_of_notMem hw,add_zero]
      exact h f (fun hh ↦ hw (subset_toMeasurable μ E hh))
  have hb := integral_mono hc (hu.add hv) hh
  change (∫ x, (count N x:ℝ) ∂μ) ≤
    ∫ x, A*F x + G.indicator (fun _ ↦ (N:ℝ)) x ∂μ at hb
  rw [integral_add hu hv,integral_const_mul,integral_indicator_const _ hm,smul_eq_mul,he] at hb
  exact hb

theorem grid_occupation {f : WalkPath d} (hN : 0 < N)
    (h : Occupation N (walk (gridWord hN f)) D L) : Occupation N (starts N f) D L := by
  intro u hu hd
  apply h _ hu
  intro i hi j hj
  rw [grid_walk hN f (mem_range.mp (hu hi)).le,
    grid_walk hN f (mem_range.mp (hu hj)).le,dist_sub_right]
  exact hd i hi j hj

def Retains (N : ℕ) (s : ℝ) (ν : Measure Ω) (Y : WalkPath d × Ω → ℕ → VectorD d)
    (f : WalkPath d) :=
  ∃ z, ∀ i < N, 1/2 ≤ ν.real {ω | walk (Y (f,ω)) i = z + shear s (starts N f i)}

theorem coupled_mean {Y : WalkPath d × Ω → ℕ → VectorD d}
    (hm : Measurable Y) (hm' : Measurable (gridWord (d := d) (Nat.succ_pos m)))
    (hlaw : IdentDistrib Y (gridWord (Nat.succ_pos m)) ((B : Measure (WalkPath d)).prod ν)
      (B : Measure (WalkPath d)))
    (ha : 0 ≤ a) (hs : 0 < s) (hd : 0 ≤ D) (hg : g ≤ s*(D-2*a*((d:ℝ)+1))-2*a) :
    cellMean (m+1) B ≤ 2*L*gapMean B m g + (
      (B : Measure (WalkPath d)).real {f | ¬Retains (m+1) s ν Y f} +
      (B : Measure (WalkPath d)).real (badMesh m a) +
      (B : Measure (WalkPath d)).real {f | ¬Occupation (m+1)
        (walk (gridWord (Nat.succ_pos m) f)) (2*D) L}) * ((m:ℝ)+1) := by
  let μ := (B : Measure (WalkPath d))
  let N := m+1
  let A := {f | ¬Retains N s ν Y f}
  let C := {f : WalkPath d | ¬Occupation N (walk (gridWord (Nat.succ_pos m) f)) (2*D) L}
  let E := (A ∪ badMesh m a) ∪ C
  let Z (v : WalkPath d × Ω) := (gapScore g N (Y v):ℝ)
  let F (f : WalkPath d) := ∫ ω, Z (f,ω) ∂ν
  have hi : Integrable Z (μ.prod ν) := (gap_wordScore g d).integrable hm N
  have hf : Integrable F μ := hi.integral_prod_left
  have hp (f) : 0 ≤ F f := integral_nonneg (fun ω ↦ Nat.cast_nonneg (gapScore g N (Y (f,ω))))
  have hgood (f) (he : f ∉ E) : (count N f:ℝ) ≤ 2*L*F f := by
    have hh : Retains N s ν Y f := of_not_not (fun h ↦ he (Or.inl (Or.inl h)))
    have hb : f ∉ badMesh m a := fun h ↦ he (Or.inl (Or.inr h))
    have ho : f ∉ C := fun h ↦ he (Or.inr h)
    obtain ⟨z,hz⟩ := hh
    exact retained_cells (Y := fun ω ↦ Y (f,ω))
      (hm.comp (measurable_const.prodMk measurable_id)) f ha hs hd hg
      (grid_occupation (Nat.succ_pos m) (of_not_not ho))
      (fun _ hi _ ht ↦ starts_near hb hi ht) z hz
  have hmean : (∫ f, F f ∂μ) = gapMean B m g := by
    rw [show (∫ f, F f ∂μ) = ∫ v, Z v ∂μ.prod ν from (integral_prod Z hi).symm]
    have hz := gap_wordScore g d
    have hl := integral_layers (φ := fun k ↦ (k:ℝ)) (μ.prod ν)
      (fun v ↦ hz.bound N (Y v)) (fun k ↦ (hz.measurable N k).preimage hm) (by simp)
    have hr := integral_layers (φ := fun k ↦ (k:ℝ)) μ
      (fun f ↦ hz.bound N (gridWord (Nat.succ_pos m) f))
      (fun k ↦ (hz.measurable N k).preimage hm') (by simp)
    exact hl.trans ((sum_congr rfl fun k _ ↦ congrArg (· * (((k+1:ℕ):ℝ) - k))
      (congrArg ENNReal.toReal (hlaw.measure_mem_eq (hz.measurable N (k+1))))).trans hr.symm)
  have hb : μ.real E ≤ μ.real A + μ.real (badMesh m a) + μ.real C :=
    (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
  have ht := compare_off (B := B) (N := N) (E := E) hf hp
    (by positivity : 0 ≤ (2:ℝ)*L) hgood
  rw [hmean,show (N:ℝ) = (m:ℝ)+1 from Nat.cast_succ m] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (by positivity)))

#print axioms coupled_mean
end
end KiwiLean.P5d
