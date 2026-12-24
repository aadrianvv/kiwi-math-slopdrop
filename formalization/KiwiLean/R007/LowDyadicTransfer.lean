import KiwiLean.R007.LowDyadicBlock

/-! # From paired low counts to persistence of a discrete Gaussian field -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal Classical Topology

def whiteGap {d : ℕ} (x y : Fin d → ℝ) (k : ℕ) :=
  ∑ i : Fin d, cutW k i.val * (y i - x i)

theorem whiteGap_continuous (d k : ℕ) :
    Continuous (fun z : (Fin d → ℝ) × (Fin d → ℝ) => whiteGap z.1 z.2 k) := by
  unfold whiteGap
  fun_prop

def whiteSurvival (d K H : ℕ) (δ : ℝ) : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
  {z | ∀ k : ℕ, K ≤ k → k ≤ H → -δ*√(k:ℝ) ≤ whiteGap z.1 z.2 k}

theorem measurable_whiteSurvival (d K H : ℕ) (δ : ℝ) :
    MeasurableSet (whiteSurvival d K H δ) := by
  unfold whiteSurvival
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le measurable_const (whiteGap_continuous d k).measurable

def whitePrice {M : ℝ} (hM : 0 < M) (d K H : ℕ) (δ : ℝ) :=
  ((whiteCells hM 0 d).prod (whiteCells hM 0 d)).real (whiteSurvival d K H δ)

private theorem pair_discrepancy {M : ℝ} (hM : 0 < M) {d : ℕ} (x y : Fin d → ℕ)
    (u v : Fin d → ℝ) (k : ℕ) :
    lowGap M (x,y) k - whiteGap u v k =
      discrepancy hM 0 y v k - discrepancy hM 0 x u k := by
  have hw (i : ℕ) : cutW k i * (i+1:ℝ) = (min k (i+1):ℕ) := by
    rw [cutW,min_mul_of_nonneg _ _ (by positivity),one_mul,div_mul_cancel₀ _ (by positivity)]
    simp [min_comm]
  unfold lowGap whiteGap discrepancy cappedMass
  push_cast
  rw [← sum_sub_distrib,sum_div,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Nat.zero_add,cellSize,centeredGeo]
  have he := hw i.val
  push_cast at he
  rw [← he]
  ring

theorem alpha_rel {K k : ℕ} (hp : 0 < K) (hk : K ≤ k) :
    (k:ℝ)^α ≤ (K:ℝ)^(-(1/192:ℝ)) * √(k:ℝ) := by
  have h : (0:ℝ) < K := by positivity
  have hh : (K:ℝ) ≤ k := by exact_mod_cast hk
  rw [α,sub_eq_neg_add,Real.rpow_add (h.trans_le hh),← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos h hh (by norm_num)) (Real.sqrt_nonneg _)

theorem Block.transfer {M ε r : ℝ} {hM : 0 < M} {d : ℕ} (A : Block hM 0 d ε r)
    (hε : 0 ≤ ε) {K H : ℕ} (hK : 0 < K) (δ : ℝ) :
    (pairLaw (boltzTilt M hM) d).real (lowSurvival M d H δ) ≤
      whitePrice hM d K H (δ + 2*ε*(K:ℝ)^(-(1/192:ℝ))) + 2*r := by
  let G := whiteSurvival d K H (δ + 2*ε*(K:ℝ)^(-(1/192:ℝ)))
  let E := lowSurvival M d H δ
  have hx : MeasurePreserving A.x A.μ (wingLaw (boltzTilt M hM) d) := by
    simpa only [wingLaw,tailWingLaw,Nat.zero_add] using A.geom
  have hg := A.gauss.prod A.gauss
  let B := (A.bad ×ˢ Set.univ) ∪ (Set.univ ×ˢ A.bad)
  have he : Prod.map A.x A.x ⁻¹' E ⊆ (Prod.map A.g A.g ⁻¹' G) ∪ B := by
    intro z hz
    by_cases h : z ∈ B
    · exact Or.inr h
    left
    intro k hk hk'
    have h1 := A.bound z.1 (fun h' => h (.inl ⟨h',Set.mem_univ _⟩)) k (hK.trans_le hk)
    have h2 := A.bound z.2 (fun h' => h (.inr ⟨Set.mem_univ _,h'⟩)) k (hK.trans_le hk)
    have h3 := pair_discrepancy hM (A.x z.1) (A.x z.2) (A.g z.1) (A.g z.2) k
    have h4 : -δ*√(k:ℝ) ≤ lowGap M (A.x z.1,A.x z.2) k := hz k hk'
    change _ ≤ whiteGap (A.g z.1) (A.g z.2) k
    linarith only [(abs_le.mp h1).1,(abs_le.mp h2).2,h3,h4,
      mul_le_mul_of_nonneg_left (alpha_rel hK hk) hε]
  change ((wingLaw _ d).prod (wingLaw _ d)).real E ≤
    ((whiteCells hM 0 d).prod (whiteCells hM 0 d)).real G + 2*r
  rw [measureReal_def,measureReal_def,← (hx.prod hx).measure_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet,← hg.measure_preimage
    (measurable_whiteSurvival d K H _).nullMeasurableSet]
  apply (measureReal_mono he).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add le_rfl
  unfold B
  apply (measureReal_union_le _ _).trans
  rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,mul_one,one_mul,two_mul]
  exact add_le_add A.price A.price

#print axioms Block.transfer
end KiwiLean.R007.Switch.Low
