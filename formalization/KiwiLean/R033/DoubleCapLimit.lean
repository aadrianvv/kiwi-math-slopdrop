import KiwiLean.R033.DoubleEndPrice

/-! The double test has a limiting price with the two exterior
envelopes imposed, normalized by the square of the raw window price. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem double_good_cost {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (U : Measure X) [IsProbabilityMeasure U] (V : Measure Y) [IsProbabilityMeasure V]
    {E : Set X} {G H : Set Y} {a : ℝ} (e : U.real Eᶜ ≤ a)
    (g : V.real Gᶜ ≤ a) (h : V.real Hᶜ ≤ a)
    {A B : Set ((X × X) × Y)} (sub : ∀ z ∈ A, z.1.1 ∈ E → z.1.2 ∈ E →
      z.2 ∈ G → z.2 ∈ H → z ∈ B) :
    let W := (U.prod U).prod V
    W.real A ≤ W.real B + 4*a := by
  intro W
  let L := (Eᶜ ×ˢ (univ : Set X)) ∪ (univ ×ˢ Eᶜ)
  let R := Gᶜ ∪ Hᶜ
  have b : A ⊆ B ∪ ((L ×ˢ univ) ∪ (univ ×ˢ R)) := by
    intro z hz
    by_cases lx : z.1.1 ∈ E
    · by_cases rx : z.1.2 ∈ E
      · by_cases y : z.2 ∈ G
        · by_cases w : z.2 ∈ H
          · exact Or.inl (sub z hz lx rx y w)
          exact Or.inr (Or.inr ⟨mem_univ _,Or.inr w⟩)
        exact Or.inr (Or.inr ⟨mem_univ _,Or.inl y⟩)
      exact Or.inr (Or.inl ⟨Or.inr ⟨mem_univ _,rx⟩,mem_univ _⟩)
    exact Or.inr (Or.inl ⟨Or.inl ⟨lx,mem_univ _⟩,mem_univ _⟩)
  apply ((measureReal_mono b).trans (measureReal_union_le ..)).trans
  apply add_le_add le_rfl
  apply (measureReal_union_le ..).trans
  simp only [W,measureReal_prod_prod,probReal_univ,mul_one,one_mul]
  apply (add_le_add (measureReal_union_le ..) (measureReal_union_le ..)).trans
  simp only [measureReal_prod_prod,probReal_univ,mul_one,one_mul]
  linarith only [e,g,h]

theorem double_conditional_limit (F : FBM.{0} (1/2)) (G : PathLaw stationary)
    {l : ℕ → ℝ} {K : ℕ → ℕ} (wide : ∀ n, l n ≤ reverseClock 0 1)
    (cover : ∀ n, reverseClock 0 (K n) ≤ l n) (grow : Tendsto l atTop atBot)
    {D : ℝ} (dp : 0 ≤ D) :
    ∃ c : ℝ, Tendsto (fun n => (doubleConditional F G (l n) (K n) D).real
      (doublePass F G (l n) (K n))) atTop (𝓝 c) := by
  apply limit_by_outer_bounds
  intro ε ep
  have small : 0 < ε/4 := by positivity
  obtain ⟨R,⟨J,jp,price⟩,env,ref⟩ := ((double_end_price F dp small).and
    ((double_aux_price F G small).and (double_aux_price F (reflectStationary G) small))).exists
  obtain ⟨c,lim⟩ := double_conditional_compact F G wide cover grow dp jp
  refine ⟨_,c,lim,?_⟩
  filter_upwards [grow.eventually_le_atBot (-J)] with n hn
  let U := ProbabilityTheory.cond (reverseWindowMeasure F (K n))
    (reverseWindowEvent F (l n) 0 (K n) (exteriorCap D))
  have mass := reverseWindow_mass F (wide n) (cover n) (exteriorCap_cont D)
    (fun t _ => exteriorCap_nonneg dp t)
  let : IsProbabilityMeasure U := cond_isProbabilityMeasure (fun h => mass.ne'
    ((measureReal_eq_zero_iff).mpr h))
  rw [double_conditional_prod]
  constructor
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz t ht
    exact hz t ⟨by linarith only [ht.1,hn],by linarith only [ht.2,hn]⟩
  refine (double_good_cost U G.μ (price (wide n) (cover n)) env ref
    (B:=doublePass F G (l n) (K n)) ?_).trans (add_le_add le_rfl (show 4*(ε/4) ≤ ε by linarith))

  intro z core left right g h
  exact double_edges F G (reverseWindow_lt (wide n)).le jp (Nat.cast_nonneg R) left right g h core

theorem double_cap_limit (F : FBM.{0} (1/2)) (G : PathLaw stationary)
    {l : ℕ → ℝ} {K : ℕ → ℕ} (wide : ∀ n, l n ≤ reverseClock 0 1)
    (cover : ∀ n, reverseClock 0 (K n) ≤ l n) (grow : Tendsto l atTop atBot)
    {D : ℝ} (dp : 0 ≤ D) :
    ∃ c : ℝ, Tendsto (fun n => (doubleMeasure F G (K n)).real
      (doublePass F G (l n) (K n) ∩ doubleCap F G (l n) (K n) D) /
        (exteriorPrice F (l n) (K n) 0)^2) atTop (𝓝 c) := by
  obtain ⟨_,lim⟩ := double_conditional_limit F G wide cover grow dp
  obtain ⟨_,ratio⟩ := exterior_ratio_limit F wide cover grow dp (exteriorCap_cont D)
    (fun t _ => (abs_of_nonneg (exteriorCap_nonneg dp t)).le)
  refine ⟨_,(lim.mul (ratio.pow 2)).congr fun n => ?_⟩
  rw [div_pow,←double_cap_mass F G,←mul_div_assoc,inter_comm]
  exact congrArg (· / (exteriorPrice F (l n) (K n) 0)^2) (by
    simp only [measureReal_def,←ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal (cond_mul_eq_inter (doubleCap_meas ..) _ _))

#print axioms double_conditional_limit
#print axioms double_cap_limit
end KiwiLean.R033
