import KiwiLean.P5d.NormalizedCoding

/-! A weak chain of a nearby walk is a relaxed chain on the grid.
The same sparse Haar repair that prices Brownian cells prices this
relaxation; no strong approximation is assumed in this module. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section

variable {N d m L k : ℕ} {a D s g : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {B : ProbabilityMeasure (WalkPath d)}

theorem relaxed_thinning (ha : 0 < a) (hs : 0 < s) (hd : 0 ≤ D)
    (hg : g ≤ s*(D-2*(6*a)*((d:ℝ)+1))-2*(6*a)) (hN : 0 < N)
    (f : WalkPath d) (ho : Occupation N (walk (gridWord hN f)) (2*D) L) :
    gapScore (-(6*a)) N (gridWord hN f) ≤
      L * chainLength (GapStep g) N (shear s ∘ starts N f) := by
  obtain ⟨u,hu,hc,he⟩ := chain_attained (GapStep (-(6*a))) N (walk (gridWord hN f))
  obtain ⟨v,hv,ht,hl⟩ := thin hd (grid_occupation hN ho) hu
  have hh : Chain (GapStep g) (shear s ∘ starts N f) v := by
    intro i hi j hj hij
    apply shear_gap (by positivity) hs hg (ht _ hi _ hj hij)
    intro r
    have h := hc i (hv hi) j (hv hj) hij r
    rw [grid_walk hN f (mem_range.mp (hu (hv hi))).le,
      grid_walk hN f (mem_range.mp (hu (hv hj))).le,Pi.sub_apply,Pi.sub_apply] at h
    linarith only [h,ha]
  exact he.symm.trans_le (hl.trans (Nat.mul_le_mul_left _ (le_optimum (hv.trans hu) hh)))

theorem relaxed_mean {Y : WalkPath d × Ω → ℕ → VectorD d}
    (hm : Measurable Y) (hm' : Measurable (gridWord (d := d) (Nat.succ_pos m)))
    (hlaw : IdentDistrib Y (gridWord (Nat.succ_pos m)) ((B : Measure (WalkPath d)).prod ν)
      (B : Measure (WalkPath d)))
    (ha : 0 < a) (hs : 0 < s) (hd : 0 ≤ D)
    (hg : g ≤ s*(D-2*(6*a)*((d:ℝ)+1))-2*(6*a)) :
    gapMean B m (-(6*a)) ≤ 2*L*gapMean B m g + (
      (B : Measure (WalkPath d)).real {f | ¬Retains (m+1) s ν Y f} +
      (B : Measure (WalkPath d)).real {f | ¬Occupation (m+1)
        (walk (gridWord (Nat.succ_pos m) f)) (2*D) L}) * ((m:ℝ)+1) := by
  let μ := (B : Measure (WalkPath d))
  let N := m+1
  let A := {f | ¬Retains N s ν Y f}
  let C := {f : WalkPath d | ¬Occupation N (walk (gridWord (Nat.succ_pos m) f)) (2*D) L}
  let E := toMeasurable μ (A ∪ C)
  let Z (v : WalkPath d × Ω) := (gapScore g N (Y v):ℝ)
  let F (f : WalkPath d) := ∫ ω, Z (f,ω) ∂ν
  let U (f : WalkPath d) := (gapScore (-(6*a)) N (gridWord (Nat.succ_pos m) f):ℝ)
  have he : MeasurableSet E := measurableSet_toMeasurable _ _
  have hi : Integrable Z (μ.prod ν) := (gap_wordScore g d).integrable hm N
  have hf : Integrable F μ := hi.integral_prod_left
  have hu : Integrable U μ := (gap_wordScore _ d).integrable hm' N
  have hv : Integrable (E.indicator (fun _ ↦ (N:ℝ))) μ :=
    (integrable_const _).indicator he
  have hh : U ≤ (fun f ↦ 2*L*F f) + E.indicator (fun _ ↦ (N:ℝ)) := by
    intro f
    rw [Pi.add_apply]
    by_cases hw : f ∈ E
    · rw [Set.indicator_of_mem hw]
      have hp : 0 ≤ F f :=
        integral_nonneg (fun ω ↦ Nat.cast_nonneg (gapScore g N (Y (f,ω))))
      exact (Nat.cast_le.mpr ((gap_wordScore _ d).bound _ _)).trans
        (le_add_of_nonneg_left (by positivity))
    rw [Set.indicator_of_notMem hw,add_zero]
    have hn : f ∉ A ∪ C := fun h ↦ hw (subset_toMeasurable μ _ h)
    have hr : Retains N s ν Y f := of_not_not fun h ↦ hn (Or.inl h)
    have ho : Occupation N (walk (gridWord (Nat.succ_pos m) f)) (2*D) L :=
      of_not_not fun h ↦ hn (Or.inr h)
    obtain ⟨z,hz⟩ := hr
    have ht := retention_bound (Y := fun ω ↦ Y (f,ω))
      (hm.comp (measurable_const.prodMk measurable_id)) g (shear s ∘ starts N f) z hz
    have hx : U f ≤ L*(chainLength (GapStep g) N (shear s ∘ starts N f):ℝ) := by
      unfold U
      exact_mod_cast relaxed_thinning ha hs hd hg (Nat.succ_pos m) f ho
    change _ ≤ 2 * F f at ht
    linarith only [hx,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg L)]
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
  have hb : μ.real E ≤ μ.real A + μ.real C :=
    (congrArg ENNReal.toReal (measure_toMeasurable (μ := μ) (A ∪ C))).trans_le (measureReal_union_le _ _)
  have ht := integral_mono hu ((hf.const_mul (2*L)).add hv) hh
  simp only [Pi.add_apply] at ht
  rw [integral_add (hf.const_mul _) hv,integral_const_mul,
    integral_indicator_const _ he,smul_eq_mul,hmean,show (N:ℝ) = (m:ℝ)+1 from Nat.cast_succ m] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (by positivity)))

variable {P : ProbabilityMeasure Ω} {X : Ω → ℕ → VectorD d}

theorem BrownianMesh.relaxed_comparison (hB : BrownianMesh X (P : Measure Ω) B)
    {G : Set (VectorD d)} {c : ℝ≥0}
    (hg : MeasurableSet G) (hc : c < 1)
    (hdom : c • ((unitLaw B).map (shear s)).restrict G ≤ unitLaw B)
    (hsize : ((k:ℝ)+1)*(1-(c:ℝ)) ≤ 1/2)
    {u : ℕ} (hm : m+1 = 2^k) (hu : 0 < u)
    (ha : 0 < a) (hs : 0 < s) (hd : 0 ≤ D)
    (hgap : g ≤ s*(D-2*(6*a)*((d:ℝ)+1))-2*(6*a))
    (hr : 2 * returnMass (m+1) (2*D) (gridWord (Nat.succ_pos m))
      (B : Measure (WalkPath d)) ≤ u) (j : ℕ) :
    gapMean B m (-(6*a)) ≤ 2*((j*u:ℕ):ℝ)*gapMean B m g + (
      ((m:ℝ)+1) * ((unitLaw B).map (shear s)).real Gᶜ +
      ((m:ℝ)+1) * (1/2:ℝ)^j) * ((m:ℝ)+1) := by
  let _ : IsGaussian ((unitLaw B).map (shear s)) := (hB.unit_centered.sheared s).gaussian
  have hh (i : ℕ) (_hi : i < m+1) :
      (((hB.normalized hm s).support i).card:ℝ)*(1-(c:ℝ)) ≤ 1/2 := by
    have hx : (c:ℝ) < 1 := by exact_mod_cast hc
    have hy : (((hB.normalized hm s).support i).card:ℝ) ≤ k+1 := by
      exact_mod_cast Haar.supports_size k i
    exact (mul_le_mul_of_nonneg_right hy (by linarith : 0 ≤ 1-(c:ℝ))).trans hsize
  have hi := hB.grid_iid (Nat.succ_pos m)
  obtain ⟨ρ,Y,hy,hlaw,hq⟩ := (hB.normalized hm s).survival hg hc hdom hh hi.measurable
  have hw := relaxed_mean (L := j*u) hy hi.measurable hlaw ha hs hd hgap
  have ho := hi.occupation_tail hu hr j
  rw [Nat.cast_succ] at ho
  rw [show Fintype.card (Haar.Idx k) = m+1 from (Fintype.card_fin (2^k)).trans hm.symm,
    Nat.cast_succ] at hq
  exact hw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add hq ho) (by positivity)))

#print axioms relaxed_thinning
#print axioms relaxed_mean
#print axioms BrownianMesh.relaxed_comparison
end
end KiwiLean.P5d
