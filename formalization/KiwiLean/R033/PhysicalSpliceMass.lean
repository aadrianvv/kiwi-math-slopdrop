import KiwiLean.R033.PhysicalSpliceException
import KiwiLean.R033.NegativeDegree
import KiwiLean.R033.SpliceWordCylinder

/-! A finite two-ended replacement lower bound on the ordinary iid
degree event. The two fresh words are sampled from untouched copies
of the original coefficient law. Only the third copy is tested against
the Gaussian reference event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem physical_terminal_word_law (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (n : ℕ) :
    MeasurePreserving (seqPrefix (n+1) ∘ physicalTerminalWord F n)
      (Measure.pi (fun _ : Fin 3 => W)) (Measure.pi (fun _ : Fin (n+1) => ν)) := by
  have E : seqPrefix (n+1) ∘ physicalTerminalWord F n =
      wholeEndRead (ordinaryPhysicalStream F) n (terminalCut n) := by
    funext z j
    simp only [Function.comp_apply,seqPrefix,physicalTerminalWord,wholeEndRead,endSite,threePiece]
    split_ifs <;>rfl
  rw [E]
  exact whole_end_iid W ν (ordinaryPhysicalStream F) raw n _

theorem physical_negative_mass (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (n : ℕ) :
    (Measure.pi (fun _ : Fin 3 => W)).real (physicalTerminalWord F n ⁻¹' negativeDegree n) =
      (Measure.infinitePi (fun _ : ℕ => ν)).real (negativeDegree n) :=
  negativeDegree_mass _ ν n _ (physical_terminal_word_law F ν W raw n)

theorem physical_splice_mass (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    {n J L : ℕ} (even : Even n) (lp : 0 < L)
    (size : firstDyadSite J = 2*L) (jh : firstDyadSite J ≤ terminalCut n)
    {κ δ D : ℝ} (kp : 0 < κ) (dn : 0 ≤ D)
    (collar : exp (1/((2*L:ℕ):ℝ)) ≤ 1+δ)
    (tail : ((2*L:ℕ):ℝ)*D*exp (-1/((2*L:ℕ):ℝ))^(n-2*L) ≤ κ/2)
    {η c : ℝ} (good : c ≤ (terminalConditional F W 0 η n).real
      (physicalTerminalWord F n ⁻¹' spliceAnnulus n (2*L)))
    (bad : (terminalConditional F W 0 η n).real
      (physicalSpliceBad F n J (spliceTolerance κ)) ≤ c/2) :
    let V := Measure.pi (fun _ : Fin 3 => W)
    let ρ := Measure.infinitePi (fun _ : ℕ => ν)
    ρ.real (spliceWord L κ δ D)^2 * (c/2) * V.real (symmetricFourEvent F (terminalCut n) 0 η)
      ≤ ρ.real (negativeDegree n) := by
  intro V ρ
  let R := symmetricFourEvent F (terminalCut n) 0 η
  let Q := ProbabilityTheory.cond V R
  let U := physicalTerminalWord F n ⁻¹' spliceAnnulus n (2*L)
  let B := physicalSpliceBad F n J (spliceTolerance κ)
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
      symmetricFour_meas ..) (U \ B) V)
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
  apply negativeDegree_resample V ν n (2*L) (physicalTerminalWord F n)
    (physical_terminal_word_law F ν W raw n) A A E
  intro a ha b hb u hu
  refine splice_centered even lp size jh kp dn collar tail (words a ha) (words b hb)
    hu.2.1 ?_
  exact fun s sg => lt_of_not_ge (fun h => hu.2.2 ⟨s,sg,h⟩)

#print axioms physical_negative_mass
#print axioms physical_splice_mass
end KiwiLean.R033
