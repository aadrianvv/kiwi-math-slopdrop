import KiwiLean.R404.HalfCount

/-! Bound the expected number of successful intervals by summing
the geometric tails for disjoint occurrences. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory KiwiLean.R398.Arm Pivotal
open KiwiLean.R398 (flipColors)
open OrdinaryArms OrdinaryArms.RectangleBlock.Projection
open scoped Classical

variable {M h r : ℕ}

private theorem geometric (μ : Measure Config) [IsProbabilityMeasure μ]
    (E : Fin M → Set Config) (B : ℕ → Set Config)
    (meas : ∀ i, MeasurableSet (E i)) (tail : ∀ k ω,
      2*k ≤ (Finset.univ.filter (fun i => ω ∈ E i)).card → ω ∈ B k)
    {q : ℝ} (qp : 0 ≤ q) (qt : q < 1) (decay : ∀ k, μ.real (B k) ≤ q^k) :
    ∑ i, μ.real (E i) ≤ 2*(1-q)⁻¹ := by
  let G (k : ℕ) := toMeasurable μ (B k)
  have read (k : ℕ) : MeasurableSet (G k) := measurableSet_toMeasurable ..
  let val (A : Set Config) := A.indicator (fun _ => (1:ℝ))
  have integ {A : Set Config} (a : MeasurableSet A) : Integrable (val A) μ :=
    (integrable_const _).indicator a
  let N := Finset.range (M+1)
  have low (ω : Config) : ∑ i, val (E i) ω ≤ 2*∑ k ∈ N, val (G k) ω := by
    let n := (Finset.univ.filter (fun i => ω ∈ E i)).card
    have size : n ≤ M := by
      simpa using (Finset.card_filter_le Finset.univ (fun i => ω ∈ E i))
    have lhs : ∑ i, val (E i) ω = (n:ℝ) := by
      simp only [n,Finset.card_filter,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases yes : ω ∈ E i <;> simp [val,yes]
    have rhs : ∑ k ∈ Finset.range (n/2+1), val (G k) ω = ((n/2+1:ℕ):ℝ) := by
      calc
        _ = ∑ _k ∈ Finset.range (n/2+1), (1:ℝ) := by
          apply Finset.sum_congr rfl
          intro k hk
          have kl := Finset.mem_range.mp hk
          exact Set.indicator_of_mem (subset_toMeasurable μ _ (tail k ω (show 2*k ≤ n by omega))) _
        _ = _ := by simp
    rw [lhs]
    have sub : Finset.range (n/2+1) ⊆ N := Finset.range_mono (by omega)
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ =>
        show 0 ≤ val (G i) ω from Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (by norm_num : (0:ℝ) ≤ 2))
    rw [rhs]
    exact_mod_cast (show n ≤ 2*(n/2+1) by omega)
  have avg := integral_mono
    (integrable_finsetSum Finset.univ (fun i _ => integ (meas i)))
    ((integrable_finsetSum N (fun i _ => integ (read i))).const_mul (2:ℝ)) low
  rw [integral_finsetSum _ (fun i _ => integ (meas i)),integral_const_mul,
    integral_finsetSum _ (fun i _ => integ (read i))] at avg
  have pay {A : Set Config} (a : MeasurableSet A) : (∫ ω, val A ω ∂μ) = μ.real A :=
    integral_indicator_one a
  simp_rw [fun i => pay (meas i),fun k => pay (read k)] at avg
  apply avg.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans (b:=∑ k ∈ N, q^k)
  · apply Finset.sum_le_sum
    intro k _
    simpa only [G,Measure.real,measure_toMeasurable] using decay k
  unfold N
  rw [geom_sum_eq qt.ne,inv_eq_one_div,show q^(M+1)-1 = -(1-q^(M+1)) by ring,
    show q-1 = -(1-q) by ring,neg_div_neg_eq]
  exact (div_le_div_iff_of_pos_right (sub_pos.mpr qt)).mpr (sub_le_self _ (pow_nonneg qp _))

private theorem shift_reach {c d : Site} {ω : Config} {foot : Bool}
    (arm : shiftConfig (d-c) ω ∈ reach c h r foot) : ω ∈ reach d h r foot := by
  obtain ⟨a,ha,low,b,hb,w⟩ := arm
  let s := d-c
  have base : s+c = d := sub_add_cancel _ _
  have dist (z : Site) : latticeDist d (s+z) = latticeDist c z := by
    simpa only [base] using latticeDist_add_left s c z
  refine ⟨s+a,show latticeDist d (s+a) ≤ h by rw [dist]; exact ha,?_,s+b,(dist b).trans hb,
    w.add_left s ?_⟩
  · intro yes
    change d.2-c.2+a.2 = d.2
    rw [low yes]; omega
  intro z hz
  have inside : latticeDist c z ≤ r := hz.2.2
  have up : c.2 ≤ z.2 := hz.2.1
  refine ⟨hz.1,?_,show latticeDist d (s+z) ≤ r by rwa [dist]⟩
  change d.2 ≤ d.2-c.2+z.2
  omega

theorem both_translate {c d : Site} {foot : Bool} :
    (siteLaw critical).real (both c h r foot) ≤ (siteLaw critical).real (both d h r foot) := by
  rw [←(measurePreserving_shiftConfig critical (d-c)).measureReal_preimage
    (both_measurable c h r foot).nullMeasurableSet]
  refine measureReal_mono ?_
  rintro ω ⟨a,b⟩
  exact ⟨shift_reach a,shift_reach (ω:=flipColors ω) b⟩

theorem boundary_tail :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ (c : Site) (h M r : ℕ), N ≤ h →
      1 ≤ M → 12*(M*h) < r → (M:ℝ) * (siteLaw critical).real (both c h r true) ≤ C := by
  obtain ⟨q,qp,qt,N,rate⟩ := largeWalk_bound 12
  refine ⟨2*(1-q)⁻¹,mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr qt)),N+1,by omega,?_⟩
  intro c h M r hp mp size
  have big := Nat.le_mul_of_pos_left h mp
  let d := M*h
  have large := rate critical le_rfl (12*d) (by unfold d; omega) d (by omega)
  let A := largeWalk (room d) d
  let E (i : Fin M) := both (point h i) h r true
  have fin : (room d).Finite := by
    apply (axisRectangle_finite 0 0 (12*d) (20*(12*d))).subset
    exact fun _ h => ⟨⟨h.1.le,h.2.1.le⟩,h.2.2.1.le,h.2.2.2.le⟩
  have estimate := geometric (siteLaw critical) E (repeatedColorOccurrence A)
    (fun _ => both_measurable _ _ _ _) (fun _ _ => repeated_of_hits (by omega) size) qp qt
    (fun k => (largeWalk_bk critical fin d k).trans (pow_le_pow_left₀ measureReal_nonneg large _))
  apply le_trans _ estimate
  calc
    _ = ∑ _i : Fin M, (siteLaw critical).real (both c h r true) := by simp
    _ ≤ _ := Finset.sum_le_sum fun _ _ => both_translate

#print axioms boundary_tail
end KiwiLean.R404.Triangular.Shore
