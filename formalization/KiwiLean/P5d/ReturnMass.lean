import KiwiLean.P5d.GaussianBall
import KiwiLean.P5d.GaussianSums

/-! The planar return estimate costs one factor of k on a grid of
size 2^k. Sum by dyadic shells, with the origin treated separately. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Finset
noncomputable section

theorem dyadic_shells {p : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (h₀ : p 0 ≤ 1) (k : ℕ)
    (hp : ∀ i, 0 < i → i < 2^k → p i ≤ a / i) :
    ∑ i ∈ range (2^k), p i ≤ 1 + k*a := by
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    rw [pow_succ,Nat.mul_two] at hp ⊢
    rw [sum_range_add,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    refine add_le_add (ih (fun i hi h ↦ hp i hi (by omega))) ?_
    have hpos : 0 < (2:ℕ)^k := by positivity
    calc
      _ ≤ ∑ _i ∈ range (2^k), a / ((2^k:ℕ):ℝ) := by
        apply sum_le_sum
        intro i hi
        have h := mem_range.mp hi
        exact (hp (2^k+i) (by omega) (by omega)).trans
          (div_le_div_of_nonneg_left ha (by positivity) (by exact_mod_cast Nat.le_add_right _ _))
      _ = a := by
        rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {d N i : ℕ} {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

theorem BrownianMesh.return_one (hB : BrownianMesh X P B) (hN : 0 < N)
    (hi : 0 < i) (hin : i ≤ N) {C D : ℝ} (hd : 0 ≤ D)
    (hball : ∀ r : ℝ, 0 ≤ r → (unitLaw B).real {x | ‖x‖ ≤ r} ≤ C*r^2) :
    (B : Measure (WalkPath d)).real
      {f | dist (walk (gridWord hN f) i) 0 ≤ D} ≤ C*N*D^2/i := by
  let W := fun f : WalkPath d ↦ walk (gridWord hN f) i
  have hw : Measurable W := Finset.measurable_fun_sum _
    (fun j _ ↦ (measurable_pi_apply j).comp (hB.grid_iid hN).measurable)
  have he : {f | dist (W f) 0 ≤ D} = W ⁻¹' {x | ‖x‖ ≤ D} := by
    ext f
    simp
  change (B : Measure (WalkPath d)).real {f | dist (W f) 0 ≤ D} ≤ _
  rw [he,← map_measureReal_apply hw (measurableSet_le measurable_norm measurable_const)]
  unfold W
  rw [hB.grid_partial hN hin,map_measureReal_apply (by fun_prop)
    (measurableSet_le measurable_norm measurable_const)]
  let c := Real.sqrt i / Real.sqrt N
  have hc : 0 < c := by unfold c; positivity
  have hs : (fun x : VectorD d ↦ c • x) ⁻¹' {x | ‖x‖ ≤ D} ⊆ {x | ‖x‖ ≤ D/c} := by
    intro x hx
    change ‖c • x‖ ≤ D at hx
    rw [norm_smul,Real.norm_of_nonneg hc.le,mul_comm] at hx
    exact (le_div_iff₀ hc).mpr hx
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((hball _ (by positivity)).trans_eq ?_)
  rw [div_pow,show c^2 = (i:ℝ)/N by
    unfold c
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]]
  field_simp

theorem BrownianMesh.return_bound (hB : BrownianMesh X P B)
    (hf : FullCovariance X P) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) {N : ℕ} (hN : 0 < N), N = 2^k →
      ∀ D : ℝ, 0 ≤ D → returnMass N D (gridWord hN) (B : Measure (WalkPath d)) ≤
        1 + k*(C*N*D^2) := by
  obtain ⟨C,hC,hball⟩ := hB.unit_centered.ball (hB.unit_full hf) hd
  refine ⟨C,hC,?_⟩
  rintro k N hN rfl D hD
  apply dyadic_shells (by positivity)
  · exact measureReal_le_one
  · intro i hi hi'
    exact hB.return_one hN hi hi'.le hD hball

#print axioms BrownianMesh.return_bound
end
end KiwiLean.P5d
