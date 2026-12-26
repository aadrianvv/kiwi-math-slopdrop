import KiwiLean.R033.SecondSpliceWord
import KiwiLean.R033.SecondSpliceZones
import KiwiLean.R033.SecondSpliceException

/-! A finite two-ended replacement lower bound for the actual shifted
degree event under the original three-way product measure. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem second_splice_mass (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    {n J L : ℕ} (even : Even n) (lp : 0 < L)
    (size : firstDyadSite J = 2*L) (jh : firstDyadSite J ≤ terminalCut n)
    {κ δ D : ℝ} (kp : 0 < κ) (dn : 0 ≤ D)
    {μ a : ℝ} (mp : 0 < μ) (ap : 0 < a) (ab : 2*a ≤ min (κ/2/4) μ)
    (collar : exp (1/((2*L:ℕ):ℝ)) ≤ 1+min δ (κ/2/μ))
    (room : μ*exp 1 ≤ κ/2/2*((L:ℝ)*exp (-1)))
    (tail : ((2*L:ℕ):ℝ)*(D+μ)*exp (-1/((2*L:ℕ):ℝ))^(n-2*L) ≤ κ/2/2)
    {η c : ℝ} (good : c ≤ (secondConditional F W 0 η n).real
      (physicalTerminalWord F n ⁻¹' secondSpliceAnnulus n (2*L) a))
    (bad : (secondConditional F W 0 η n).real
      (physicalSpliceBad F n J (secondSpliceTolerance (κ/2) a)) ≤ c/2) :
    let V := Measure.pi (fun _ : Fin 3 => W)
    let ρ := Measure.infinitePi (fun _ : ℕ => ν)
    ρ.real (spliceWord L κ δ D)^2 * (c/2) * V.real (symmetricSecondEvent F (terminalCut n) 0 η)
      ≤ V.real (physicalDriftWord F n μ ⁻¹' negativeDegree n) := by
  intro V ρ
  let R := symmetricSecondEvent F (terminalCut n) 0 η
  let Q := ProbabilityTheory.cond V R
  let U := physicalTerminalWord F n ⁻¹' secondSpliceAnnulus n (2*L) a
  let B := physicalSpliceBad F n J (secondSpliceTolerance (κ/2) a)
  let E := R ∩ (U \ B)
  have incl : U ⊆ (U \ B) ∪ B := by
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inr h
    exact Or.inl ⟨hx,h⟩
  have ub := (measureReal_mono (μ:=Q) incl).trans (measureReal_union_le ..)
  have low : c/2 ≤ Q.real (U \ B) := by
    change c ≤ Q.real U at good
    change Q.real B ≤ c/2 at bad
    linarith only [good,bad,ub]
  have low' : c/2 * V.real R ≤ V.real E := by
    apply (mul_le_mul_of_nonneg_right low measureReal_nonneg).trans_eq
    unfold E Q
    simp only [measureReal_def,←ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal (cond_mul_eq_inter (show MeasurableSet R from
      symmetricSecond_meas ..) (U \ B) V)
  let A := (fun z : Fin 3 → DyadicWorld F => ordinaryPhysicalStream F (z 0)) ⁻¹'
    spliceWord L κ δ D
  have mass : V.real A = ρ.real (spliceWord L κ δ D) := congrArg ENNReal.toReal
    ((raw.comp (measurePreserving_eval (fun _ : Fin 3 => W) 0)).measure_preimage
      (spliceWord_meas ..).nullMeasurableSet)
  have words (a : Fin 3 → DyadicWorld F) (ha : a ∈ A) :
      physicalTerminalWord F n a ∈ spliceWord L κ δ D := by
    refine spliceWord_local (a:=ordinaryPhysicalStream F (a 0)) ?_ ha
    intro j hj
    have jh' : j < terminalCut n := hj.trans_le (size.symm.trans_le jh)
    simp only [physicalTerminalWord,threePiece,jh',ite_true]
  rw [←mass,sq,mul_assoc (V.real A * V.real A)]
  apply (mul_le_mul_of_nonneg_left low' (mul_self_nonneg (V.real A))).trans
  apply second_resample F ν W raw n (2*L) μ A A E
  intro x hx y hy u hu
  refine second_splice_zones even lp size jh mp (half_pos kp) ap ab (add_nonneg dn mp.le)
    collar tail room (drift_splice_word mp (words x hx)) (drift_splice_word mp (words y hy))
    (u:=ordinaryPhysicalStream F (u 0)) (v:=ordinaryPhysicalStream F (u 1))
    (m:=ordinaryPhysicalStream F (u 2)) hu.2.1 ?_
  exact fun s sg => lt_of_not_ge (fun h => hu.2.2 ⟨s,sg,h⟩)

#print axioms second_splice_mass
end KiwiLean.R033
