import KiwiLean.R404.Dec23GPSActivatedClocks
import KiwiLean.R404.Dec23GPSProductLayers

/-! Exact two-time joint law on the whole lattice. A cutoff depending on the
*entire* critical configuration can therefore be marked independently, without
conditioning on a single (usually null) critical configuration. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace KiwiLean.R404.Triangular.GPSMarks

def bitStep (a : Bool × Bool) : Bool × Bool := (a.1,a.1 || a.2)
abbrev bern (p : Bias) := bernoulliMeasure true false p
def twoThresholds (p : Bias) (u : Bias) : Bool × Bool := (threshold half u,threshold p u)

theorem one_site_step (q p : Bias) (hp : (p:ℝ) = (1+(q:ℝ))/2) :
    (volume : Measure Bias).map (twoThresholds p) = ((bern half).prod (bern q)).map bitStep := by
  have hp₀ : half ≤ p := by change (1/2:ℝ) ≤ p.val; linarith only [hp,q.property.1]
  have mt : Measurable (twoThresholds p) := (measurable_threshold half).prodMk (measurable_threshold p)
  have mb : Measurable bitStep := measurable_of_countable _
  apply Measure.ext_of_singleton
  rintro ⟨a,b⟩
  rw [Measure.map_apply mt (measurableSet_singleton _),Measure.map_apply mb (measurableSet_singleton _)]
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have pre (x y : Bool) : twoThresholds p ⁻¹' {(x,y)} =
      {u | threshold half u = x ∧ threshold p u = y} := by ext u; simp [twoThresholds]
  rw [pre]
  cases a <;> cases b
  · have L : {u | threshold half u = false ∧ threshold p u = false} = Ioi p := by
      ext u
      simp only [threshold,decide_eq_false_iff_not,not_le,mem_ofPred,mem_Ioi]
      exact ⟨And.right,fun h => ⟨hp₀.trans_lt h,h⟩⟩
    have R : bitStep ⁻¹' {(false,false)} = ({false} : Set Bool) ×ˢ {false} := by
      ext ⟨x,y⟩; cases x <;> cases y <;> simp [bitStep]
    rw [L,R,measureReal_def,unitInterval.volume_Ioi,ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2),
      measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
    change 1-(p:ℝ) = (bern half).real {false} * (bern q).real {false}
    simp [half,hp]; ring
  · have L : {u | threshold half u = false ∧ threshold p u = true} = Ioc half p := by
      ext u; simp [threshold]
    have R : bitStep ⁻¹' {(false,true)} = ({false} : Set Bool) ×ˢ {true} := by
      ext ⟨x,y⟩; cases x <;> cases y <;> simp [bitStep]
    rw [L,R,measureReal_def,unitInterval.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (show (half:ℝ) ≤ p from hp₀)),
      measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
    change (p:ℝ)-half.val = (bern half).real {false} * (bern q).real {true}
    simp [half,hp]; ring
  · have L : {u | threshold half u = true ∧ threshold p u = false} = ∅ := by
      ext u; simp [threshold]; exact fun h => h.trans hp₀
    have R : bitStep ⁻¹' {(true,false)} = ∅ := by ext ⟨x,y⟩; cases x <;> cases y <;> simp [bitStep]
    simp [L,R]
  · have L : {u | threshold half u = true ∧ threshold p u = true} = Iic half := by
      ext u; simp only [threshold,decide_eq_true_eq,mem_ofPred,mem_Iic]
      exact ⟨And.left,fun h => ⟨h,h.trans hp₀⟩⟩
    have R : bitStep ⁻¹' {(true,true)} = ({true} : Set Bool) ×ˢ univ := by
      ext ⟨x,y⟩; cases x <;> cases y <;> simp [bitStep]
    rw [L,R,measureReal_def,unitInterval.volume_Iic,ENNReal.toReal_ofReal half.property.1,
      measureReal_def,Measure.prod_prod,measure_univ,mul_one]
    change (half:ℝ) = (bern half).real {true}
    simp

def pairField (p : Bias) (m : Marks) (i : Site) := twoThresholds p (m i)
def nextField (w : Config × Config) (i : Site) := bitStep (w.1 i,w.2 i)
theorem joint_critical_step (q p : Bias) (hp : (p:ℝ) = (1+(q:ℝ))/2) :
    markLaw.map (pairField p) = ((siteLaw half).prod (siteLaw q)).map nextField := by
  have T : Measurable (twoThresholds p) := (measurable_threshold half).prodMk (measurable_threshold p)
  have B : Measurable bitStep := measurable_of_countable _
  let zip (w : Config × Config) := fun i => (w.1 i,w.2 i)
  have Z : MeasurePreserving zip ((siteLaw half).prod (siteLaw q))
      (Measure.infinitePi fun _ : Site => (bern half).prod (bern q)) :=
    GPSLayers.zip (fun _ => bern half) (fun _ => bern q)
  have exactNext : nextField = (fun w : Site → Bool × Bool => fun i => bitStep (w i)) ∘ zip := rfl
  have hm : Measurable (fun w : Site → Bool × Bool => fun i : Site => bitStep (w i)) := Measurable.of_eval (fun i => B.comp (measurable_pi_apply i))
  rw [exactNext,← Measure.map_map hm Z.measurable,
    Z.map_eq]
  unfold markLaw pairField
  rw [Measure.infinitePi_map_pi _ (fun _ => T),Measure.infinitePi_map_pi _ (fun _ => B),one_site_step q p hp]

def activatedBias (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) : Bias :=
  ⟨1-Real.exp (-(r*t)),sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr ht))),
    by linarith only [Real.exp_pos (-(r*t))]⟩

theorem physical_joint_critical_step {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    markLaw.map (fun m i => (configuration half m i,process r hr m t i)) =
    ((siteLaw half).prod (siteLaw (activatedBias r t hr ht))).map nextField := by
  apply joint_critical_step
  simp only [biasAt,rawBias,ite_eq_right (not_lt_of_ge ht),activatedBias]
  ring

#print axioms joint_critical_step
#print axioms physical_joint_critical_step
end KiwiLean.R404.Triangular.GPSMarks
