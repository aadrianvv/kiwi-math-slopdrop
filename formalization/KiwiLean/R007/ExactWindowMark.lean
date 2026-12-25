import KiwiLean.R007.MiddleJoin

/-! A one-cut positive deviation costs a fixed factor at every
macroscopic or mesoscopic scale, uniformly in the surrounding wings.
The two unconstrained complementary packets each cost at most a factor
two by exact exchangeability. The middle bias is bought only once. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Sharp
open MeasureTheory ProbabilityTheory Filter Real Finset BlockFourier Middle
open scoped ENNReal NNReal Classical Topology

theorem order_half {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) :
    1/2 ≤ (μ.prod μ).real {z : α × α | f z.1 ≤ f z.2} := by
  let A := {z : α × α | f z.1 ≤ f z.2}
  let B := {z : α × α | f z.2 ≤ f z.1}
  have ab : A ∪ B = Set.univ := Set.eq_univ_of_forall (fun z => (le_total (f z.1) (f z.2): f z.1 ≤ f z.2 ∨ f z.2 ≤ f z.1))
  have sw : (μ.prod μ).real B = (μ.prod μ).real A := by
    change ((μ.prod μ) (Prod.swap ⁻¹' A)).toReal = _
    rw [←Measure.map_apply measurable_swap (Set.to_countable A).measurableSet,Measure.prod_swap]
    rfl
  have H := measureReal_union_le (μ:=μ.prod μ) A B
  rw [ab,probReal_univ,sw] at H
  change _ ≤ (μ.prod μ).real A
  linarith

theorem window_mark_price {M : ℝ} (hM : 0 < M) (m w k : ℕ) (hm : 0 < m)
    (hk : m ≤ k) (hmM : (2:ℝ)*m ≤ M) {a : ℝ} (ha : 0 ≤ a)
    (fit : ceiling a ≤ √(m:ℝ)) :
    let q := boltzTilt M hM
    exp (-fee a)/4 ≤ (pairLaw q ((m+m)+w)).real
      {z | 2*(a*√(m:ℝ)) ≤ raw z k / M} := by
  intro q
  let U := pairLaw q m
  let V := tailPairLaw q m m
  let W := tailPairLaw q (m+m) w
  let A := {z : ArrayPair m | effect M 0 z.1 k ≤ effect M 0 z.2 k}
  let B := Prod.swap ⁻¹' favorable M a m
  let C := {z : ArrayPair w | effect M (m+m) z.1 k ≤ effect M (m+m) z.2 k}
  let E := {z : ArrayPair ((m+m)+w) | 2*(a*√(m:ℝ)) ≤ raw z k / M}
  have hA : 1/2 ≤ U.real A := order_half (wingLaw q m) (fun v=>effect M 0 v k)
  have hC : 1/2 ≤ W.real C := order_half (tailWingLaw q (m+m) w) (fun v=>effect M (m+m) v k)
  have hB : exp (-fee a) ≤ V.real B := by
    have H := favorable_price hM hm hmM ha fit
    have h' : V.real B = V.real (favorable M a m) := by
      change ((V) (Prod.swap ⁻¹' _)).toReal = _
      rw [←Measure.map_apply measurable_swap (Set.to_countable _).measurableSet]
      simp only [V,tailPairLaw,Measure.prod_swap]
      rfl
    rwa [h']
  let pack := fun z : (ArrayPair m × ArrayPair m) × ArrayPair w =>
    extendPair (extendPair z.1.1 z.1.2) z.2
  have meas : MeasurePreserving pack ((U.prod V).prod W) (pairLaw q ((m+m)+w)) :=
    (append_wing_pair_law q (m+m) w).comp
      ((append_wing_pair_law q m m).prod (MeasurePreserving.id W))
  have sub : (A ×ˢ B) ×ˢ C ⊆ pack ⁻¹' E := by
    rintro ⟨⟨u,v⟩,s⟩ ⟨⟨hu,hv⟩,hs⟩
    change effect M 0 u.1 k ≤ effect M 0 u.2 k at hu
    change effect M (m+m) s.1 k ≤ effect M (m+m) s.2 k at hs
    have h1 := hv.1 k
    change factor m k * _ ≤ effect M m v.2 k ∧ effect M m v.1 k ≤ -(factor m k * _) at h1
    rw [factor,min_eq_left ((one_le_div (by positivity : 0 < (m:ℝ))).mpr
      (by exact_mod_cast hk)),one_mul] at h1
    change 2*(a*√(m:ℝ)) ≤ ((cappedMass k _ : ℝ) - cappedMass k _) / M
    rw [←effect_cap hM]
    change 2*(a*√(m:ℝ)) ≤ effect M 0 (Fin.append (Fin.append u.2 v.2) s.2) k-effect M 0 (Fin.append (Fin.append u.1 v.1) s.1) k
    simp only[effect_join]
    linarith only [hu,hs,h1.1,h1.2]
  have P := (measureReal_mono (μ:=(U.prod V).prod W) sub)
  rw [measureReal_prod_prod,measureReal_prod_prod,measureReal_def (μ:=(U.prod V).prod W),
    meas.measure_preimage (Set.to_countable E).measurableSet.nullMeasurableSet] at P
  change _ ≤ (pairLaw q ((m+m)+w)).real E
  apply le_trans _ P
  have hg := mul_le_mul (mul_le_mul hA hB (exp_pos _).le measureReal_nonneg)
    hC (by norm_num : (0:ℝ) ≤ 1/2) (mul_nonneg measureReal_nonneg measureReal_nonneg)
  linarith only [hg]

#print axioms window_mark_price
end KiwiLean.R007.Switch.Low.Sharp
