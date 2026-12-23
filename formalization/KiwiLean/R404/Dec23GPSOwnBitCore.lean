import KiwiLean.R404.Dec23GPSUniformMarks
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
open Real Set Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal

theorem own_bit_factor (i : Site) (q : GPSMarks.Bias) (E : Set Config) (mE : MeasurableSet E)
    (free : ∀a b : Config,(∀j,j≠i → a j=b j) → (a∈E ↔ b∈E)) :
    (siteLaw q).real ({a : Config | a i=true} ∩ E) = q.val*(siteLaw q).real E := by
  let L : Set Site := {i}
  let T : Set Site := {j | j≠i}
  have dis : Disjoint L T := disjoint_left.mpr fun k a b => b (mem_singleton_iff.mp a)
  have ind : iIndepFun (fun j (a : Config) => a j) (siteLaw q) :=
    iIndepFun_infinitePi (P:=fun _ : Site => bernoulliMeasure true false q) (X:=fun _ => id) (fun _ => measurable_id)
  let singletonRead : Set (L → Bool) := {a | a ⟨i,mem_singleton i⟩=true}
  let fill (v : T → Bool) (j : Site) := if h : j≠i then v ⟨j,h⟩ else false
  have mf : Measurable fill := by
    apply Measurable.of_eval;intro j
    by_cases h : j≠i
    · simpa only [fill,dite_eq_left h] using measurable_pi_apply (⟨j,h⟩ : T)
    · simpa only [fill,dite_eq_right h] using (measurable_const (a:=false) : Measurable (fun _ : T → Bool => false))
  have mm : MeasurableSet singletonRead := by
    change MeasurableSet ((fun a : L → Bool => a ⟨i,mem_singleton i⟩) ⁻¹' ({true} : Set Bool))
    exact (measurable_pi_apply (⟨i,mem_singleton i⟩ : L)) (measurableSet_singleton true)
  have H := (ind.indepFun_set L T dis (fun j => measurable_pi_apply j)).measure_inter_preimage_eq_mul
    singletonRead (fill ⁻¹' E) mm (mf mE)
  have back : (fun a : Config => fun j : T => a j.val) ⁻¹' (fill ⁻¹' E) = E := by
    ext u;exact free _ _ (fun j ne => by simp [fill,ne])
  change siteLaw q ({a : Config | a i=true} ∩ ((fun a : Config => fun j : T => a j.val) ⁻¹' (fill ⁻¹' E))) =
    siteLaw q {a : Config | a i=true} * siteLaw q ((fun a : Config => fun j : T => a j.val) ⁻¹' (fill ⁻¹' E)) at H
  rw [back] at H
  have p : (siteLaw q).real {a : Config | a i=true}=q.val := by
    change (siteLaw q).real ((fun a : Config => a i) ⁻¹' {true})=_
    rw [← map_measureReal_apply (measurable_pi_apply i) (measurableSet_singleton true)]
    unfold siteLaw
    rw [Measure.infinitePi_map_eval,bernoulliMeasure_real_apply q (measurableSet_singleton true)]
    simp
  rw [measureReal_def,H,ENNReal.toReal_mul,← measureReal_def,p]
  rfl

#print axioms own_bit_factor
end KiwiLean.R404.Triangular.GPSLocal
