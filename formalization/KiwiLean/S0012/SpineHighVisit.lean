import KiwiLean.S0012.SpineReverseCharge
import KiwiLean.S0012.SpineProbabilistic

/-! The actual U-path mass of spending many steps at high W is controlled
by the true finite-path exponential product, not an abstract spine input. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

def highVisitMass (w : Tree→ℝ) (m R u : ℝ) (n : ℕ) (T : Tree) : ℝ≥0∞ :=
  ∑ v∈(level T n).filter (fun v =>
    u*((n+1:ℕ):ℝ)≤(((Finset.range (n+1)).filter fun i=>R<(reverseWeights w T v).getD i 0).card:ℝ)),
    spinePathMass w (ENNReal.ofReal m) T v

theorem highVisitMass_pointwise (w : Tree→ℝ) (hw : ∀ T,0≤w T) (m b R θ u : ℝ)
    (hm : 1<m) (hb : 1<b) (hbm : b<m) (hR : 0<R) (hθ : 0<θ) (n : ℕ) (T : Tree)
    (hSmooth : ∀ v,Legal T v→m*w (below T v)=∑ i∈Finset.range (T v),w (below T (v++[i]))) :
    let A := (1-b/m)*R
    let f (U : Tree) := chargeExp b A θ (w U)
    let g (s : ℝ) := chargeExp b A θ (s/m)
    highVisitMass w m R u n T ≤
      ENNReal.ofReal (Real.exp (-θ*u*((n+1:ℕ):ℝ)))*spinePathProduct w (ENNReal.ofReal m) f g n T := by
  dsimp only
  let A := (1-b/m)*R
  let f (U : Tree) := chargeExp b A θ (w U)
  let g (s : ℝ) := chargeExp b A θ (s/m)
  let a := ENNReal.ofReal (Real.exp (θ*u*((n+1:ℕ):ℝ)))
  let C := ENNReal.ofReal (Real.exp (-θ*u*((n+1:ℕ):ℝ)))
  have hCa : C*a=1 := by
    unfold C a
    rw [←ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_add]
    have H : -θ*u*((n+1:ℕ):ℝ)+θ*u*((n+1:ℕ):ℝ)=0 := by ring
    rw [H,Real.exp_zero,ENNReal.ofReal_one]
  let I := (level T n).filter (fun v =>
    u*((n+1:ℕ):ℝ)≤(((Finset.range (n+1)).filter fun i=>R<(reverseWeights w T v).getD i 0).card:ℝ))
  have sub (v : Address) (hv : v∈I) :
      spinePathMass w (ENNReal.ofReal m) T v ≤
        C*(spinePathMass w (ENNReal.ofReal m) T v*innovationPathProduct w g T v*f (below T v)) := by
    have H := Finset.mem_filter.mp hv
    have Hlen := (mem_level T n v).mp H.1
    have hC := reversePath_high_count w hw m b R hm hb hbm hR T hSmooth v Hlen.2
    rw [Hlen.1] at hC
    have Hreal : u*((n+1:ℕ):ℝ)≤(reverseChargeSum w m b A T v:ℝ) :=
      H.2.trans (by exact_mod_cast hC)
    have hbound : a ≤ innovationPathProduct w g T v*f (below T v) := by
      unfold f g chargeExp
      rw [←chargePath_exp_eq]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left Hreal hθ.le)
    calc
      _ = spinePathMass w (ENNReal.ofReal m) T v*(C*a) := by rw [hCa,mul_one]
      _ ≤ spinePathMass w (ENNReal.ofReal m) T v*(C*(innovationPathProduct w g T v*f (below T v))) :=
        mul_le_mul_right (mul_le_mul_right hbound _) _
      _ = _ := by ac_rfl
  change (∑ v∈I,spinePathMass w (ENNReal.ofReal m) T v) ≤ C*spinePathProduct w (ENNReal.ofReal m) f g n T
  calc
    _ ≤ ∑ v∈I,C*(spinePathMass w (ENNReal.ofReal m) T v*innovationPathProduct w g T v*f (below T v)) :=
      Finset.sum_le_sum sub
    _ = C*∑ v∈I,spinePathMass w (ENNReal.ofReal m) T v*innovationPathProduct w g T v*f (below T v) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ C*∑ v∈level T n,spinePathMass w (ENNReal.ofReal m) T v*innovationPathProduct w g T v*f (below T v) := by
      apply mul_le_mul_right
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>bot_le)
    _ = _ := by rw [←spinePathProduct_eq_sum]

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem highVisitMass_expected (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T)
    (hwp : ∀ᵐ T ∂gw ν,0<w T) (m b R θ u : ℝ)
    (hm : 1<m) (hb : 1<b) (hbm : b<m) (hR : 0<R) (hθ : 0<θ)
    (hSmooth : ∀ᵐ T ∂gw ν,∀ v,Legal T v→m*w (below T v)=∑ i∈Finset.range (T v),w (below T (v++[i])))
    (n : ℕ) :
    let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
    let A:=(1-b/m)*R
    let f (U : Tree) := chargeExp b A θ (w U)
    let g (s : ℝ) := chargeExp b A θ (s/m)
    ∫⁻ T,highVisitMass w m R u n T ∂Q ≤
      ENNReal.ofReal (Real.exp (-θ*u*((n+1:ℕ):ℝ)))*
      ((∫⁻ T,f T ∂Q)*(innovationMoment ν w (ENNReal.ofReal m) g)^n) := by
  dsimp only
  let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
  let A:=(1-b/m)*R
  let f (U : Tree) := chargeExp b A θ (w U)
  let g (s : ℝ) := chargeExp b A θ (s/m)
  let C:=ENNReal.ofReal (Real.exp (-θ*u*((n+1:ℕ):ℝ)))
  have hf : Measurable f := (measurable_chargeExp b A θ).comp hw
  have hg : Measurable g := (measurable_chargeExp b A θ).comp (measurable_id.div_const m)
  have hmp : (0:ℝ)<m := zero_lt_one.trans hm
  have hm0 : ENNReal.ofReal m≠0 := (ENNReal.ofReal_pos.mpr hmp).ne'
  have H : ∀ᵐ T ∂Q,highVisitMass w m R u n T≤C*spinePathProduct w (ENNReal.ofReal m) f g n T := by
    have hpos : ∀ᵐ T ∂gw ν,ENNReal.ofReal (w T)≠0 :=
      hwp.mono fun _ h=>(ENNReal.ofReal_pos.mpr h).ne'
    rw [show Q=spineLaw ν (fun U=>ENNReal.ofReal (w U)) from rfl,spineLaw_ae_iff ν _ hw.ennreal_ofReal hpos]
    filter_upwards [hSmooth] with T ht
    exact highVisitMass_pointwise w hWp m b R θ u hm hb hbm hR hθ n T ht
  change (∫⁻ T,highVisitMass w m R u n T ∂Q)≤C*((∫⁻ T,f T ∂Q)*(innovationMoment ν w (ENNReal.ofReal m) g)^n)
  calc
    _ ≤ ∫⁻ T,C*spinePathProduct w (ENNReal.ofReal m) f g n T ∂Q := lintegral_mono_ae H
    _ = _ := by
      rw [lintegral_const_mul _ (measurable_spinePathProduct w hw _ f hf g hg n)]
      unfold Q
      rw [spine_path_product_factor ν w hw hwp _ hm0 ENNReal.ofReal_ne_top f hf g hg n]

#print axioms highVisitMass_pointwise
#print axioms highVisitMass_expected
end
end KiwiLean.S0012
