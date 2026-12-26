import KiwiLean.R033.SecondWrongSign
import KiwiLean.R033.IIDRenewalEquivalent
import KiwiLean.R033.LeadingAvoidSplit

/-! The leading event for the reflected, centered and shifted law gives
the no-root equivalent for the original iid realization of positive mean. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem iid_shifted_negative_mass {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (ind : iIndepFun X P) (mx : ∀ i, Measurable (X i))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (iid : ∀ i, HasLaw (X i) ν P) (m : ℝ) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν.map (fun x => m-x))).real
        ((fun w i => w i-m) ⁻¹' negativeDegree n) =
      P.real ((fun ω i => -X i ω) ⁻¹' negativeDegree n) := by
  let Y := fun i ω => m-X i ω
  let ρ := ν.map (fun x => m-x)
  have f : Measurable (fun x : ℝ => m-x) := by fun_prop
  have law : HasLaw (fun x : ℝ => m-x) ρ ν := ⟨f.aemeasurable,rfl⟩
  have yi (i) : HasLaw (Y i) ρ P := law.comp (iid i)
  have iy : iIndepFun Y P := ind.comp (fun _ x => m-x) (fun _ => f)
  have my : Measurable (fun ω i => Y i ω) := Measurable.of_eval (fun i => f.comp (mx i))
  have joint := iy.hasLaw_infinitePi (μ:=fun _ => ρ) yi my.aemeasurable
  have sh : Measurable (fun (w : ℕ → ℝ) (i : ℕ) => w i-m) := by fun_prop
  have eq : (fun ω i => Y i ω) ⁻¹' ((fun w i => w i-m) ⁻¹' negativeDegree n) =
      (fun ω i => -X i ω) ⁻¹' negativeDegree n := by
    rw [← Set.preimage_comp]
    congr 1
    funext ω i
    change m-X i ω-m = -X i ω
    ring
  exact congrArg ENNReal.toReal (((joint.measurePreserving my).measure_preimage
    ((negativeDegree_meas n).preimage sh).nullMeasurableSet).symm.trans (congrArg P eq))

theorem positive_iid_of_favorable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (ind : iIndepFun X P) (mx : ∀ i, Measurable (X i))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (iid : ∀ i, HasLaw (X i) ν P)
    (mp : 0 < ∫ x, x ∂ν) (unit : Var[id;ν] = 1) (G : PathLaw stationary)
    (fav : let m := ∫ x, x ∂ν
           ∃ c : ℝ, 0 < c ∧ Tendsto (fun k : ℕ =>
            (Measure.infinitePi (fun _ : ℕ => ν.map (fun x => m-x))).real
              ((fun w i => w i-m) ⁻¹' negativeDegree (2*k)) / stationaryPrice G k ^ 2)
              atTop (𝓝 c)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun k : ℕ =>
      P.real {ω | Avoid (kac (2*k+1) (fun i => X i ω))} / stationaryPrice G k ^ 2)
      atTop (𝓝 c) := by
  obtain ⟨c,cp,lim⟩ := fav
  have ii (i) : IdentDistrib (X i) (X 0) P P :=
    ⟨(mx i).aemeasurable,(mx 0).aemeasurable,(iid i).map_eq.trans (iid 0).map_eq.symm⟩
  have vx (i) : Var[X i;P] = 1 := (iid i).variance_eq.trans unit
  have lp (i) : MemLp (X i) 2 P := memLp_two_of_variance_ne_zero (mx i).aestronglyMeasurable
    ((vx i).trans_ne one_ne_zero)
  have tiny := second_wrong_sign X ind lp mp (fun i => (iid i).integral_eq.ge)
    (fun i => (vx i).le) G
  refine iid_avoid_equivalent ind mx ii ((vx 0).trans_ne one_ne_zero)
    (p:=fun k => stationaryPrice G k ^ 2) (fun k => pow_pos (stationaryPrice_pos G k) _) ?_ cp ?_
  · simpa only [div_pow,one_pow] using (stationaryPrice_ratio G).pow 2
  have sum := tiny.add lim
  rw [zero_add] at sum
  refine sum.congr fun k => ?_
  let A := (fun ω i => X i ω) ⁻¹' negativeDegree (2*k)
  let B := (fun ω i => -X i ω) ⁻¹' negativeDegree (2*k)
  have mb : MeasurableSet B := (Measurable.of_eval (fun i => (mx i).neg)) (negativeDegree_meas _)
  have dis : Disjoint A B := Set.disjoint_left.mpr fun ω h₁ h₂ =>
    (neg_lt_zero.mp h₂.1).not_ge h₁.1.le
  rw [leadingAvoid_split,measureReal_union dis mb,add_div,iid_shifted_negative_mass X ind mx ν iid]

#print axioms iid_shifted_negative_mass
#print axioms positive_iid_of_favorable
end KiwiLean.R033
