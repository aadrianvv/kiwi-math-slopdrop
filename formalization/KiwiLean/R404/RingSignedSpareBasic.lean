import KiwiLean.R404.Dec25MonotoneSwapBKCore
import KiwiLean.R398.Dec23CriticalColorReversal
/-! # Finite-coordinate opposite and disjoint event supports -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory KiwiLean.R398.Arm
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
open scoped Classical
theorem rim_dark_reads {U : Set Site} {A : Set Config} (rd : ReadsColors U A) :
    ReadsColors U (flipColors ⁻¹' A) := by
  intro ω ν e
  exact rd (ω:=flipColors ω) (ω':=flipColors ν) (fun _ hz => congrArg Bool.not (e hz))

theorem rim_dark_dec {A : Set Config} (inc : IncreasingColors A) : DownwardColors (flipColors ⁻¹' A) := by
  intro ω ν h up
  apply inc h
  intro i hi
  change (!ω i) = true at hi
  change (!ν i) = true
  cases e : ν i
  · rfl
  rw [up i e] at hi
  contradiction

theorem rim_flip_le (E : Set Config) :
    (siteLaw critical).real (flipColors ⁻¹' E) ≤ (siteLaw critical).real E := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  have e := Measure.le_map_apply (μ:=siteLaw critical) measurable_flipColors.aemeasurable E
  rwa [criticalLaw_map_flip] at e

theorem rim_flip_involutive : Function.Involutive flipColors := by
  intro ν
  funext z
  simp [flipColors]

theorem rim_disjoint_reads {U:Set Site} {A B:Set Config} (a:ReadsColors U A) (b:ReadsColors U B):
    ReadsColors U (disjointColorOccurrence A B):=by
  have lift {W:Set Site} {E:Set Config} (rd:ReadsColors U E) {ω ν:Config}
      (same:EqOn ω ν U) (given:ColorForces W ω E):ColorForces W ν E:=by
    intro η he
    let x:=fun i=>if i∈U then η i else ω i
    refine (rd (ω:=x) (ω':=η) (by intro i hi;simp [x,hi])).mp (given ?_)
    intro i hi
    by_cases h:i∈U
    · exact (ite_eq_left h).trans ((he hi).trans (same h).symm)
    exact ite_eq_right h
  have move {ω ν:Config} (same:EqOn ω ν U) (h:ω∈disjointColorOccurrence A B):ν∈disjointColorOccurrence A B:=by
    obtain ⟨W,V,off,f,g⟩:=h
    exact ⟨W,V,off,lift a same f,lift b same g⟩
  exact fun _ _ e=>⟨move e,move e.symm⟩
#print axioms rim_disjoint_reads
end KiwiLean.R404.Triangular.Shore
