import Mathlib.Probability.Independence.InfinitePi

/-! Independent spatial fields obtained from a product of independent site layers.
Written without conditioning on a single (usually null) infinite configuration. -/
noncomputable section
open MeasureTheory ProbabilityTheory MeasurableEquiv
open scoped ENNReal
namespace KiwiLean.R404.GPSLayers
variable {ι κ X : Type*} [MeasurableSpace X]

theorem transpose (μ : ι → κ → Measure X) [∀ i j, IsProbabilityMeasure (μ i j)] :
    MeasurePreserving (fun w : ι → κ → X => fun j i => w i j)
      (Measure.infinitePi fun i => Measure.infinitePi (μ i))
      (Measure.infinitePi fun j => Measure.infinitePi (fun i => μ i j)) := by
  let c := (MeasurableEquiv.curry ι κ X).symm
  let e := MeasurableEquiv.piCongrLeft (fun _ : κ × ι => X) (Equiv.prodComm ι κ)
  let d := MeasurableEquiv.curry κ ι X
  have Hc : MeasurePreserving c (Measure.infinitePi fun i => Measure.infinitePi (μ i))
      (Measure.infinitePi fun p : ι × κ => μ p.1 p.2) :=
    ⟨c.measurable, Measure.infinitePi_map_curry_symm μ⟩
  have He : MeasurePreserving e (Measure.infinitePi fun p : ι × κ => μ p.1 p.2)
      (Measure.infinitePi fun p : κ × ι => μ p.2 p.1) :=
    ⟨e.measurable, Measure.infinitePi_map_piCongrLeft (fun p : κ × ι => μ p.2 p.1) (Equiv.prodComm ι κ)⟩
  have Hd : MeasurePreserving d (Measure.infinitePi fun p : κ × ι => μ p.2 p.1)
      (Measure.infinitePi fun j => Measure.infinitePi fun i => μ i j) :=
    ⟨d.measurable, Measure.infinitePi_map_curry (fun j i => μ i j)⟩
  exact Hd.comp (He.comp Hc)

abbrev law (μ ν : Measure X) : Bool → Measure X := fun j => if j then ν else μ
theorem zip (μ ν : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun w : (ι → X) × (ι → X) => fun i => (w.1 i,w.2 i))
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν)) (Measure.infinitePi fun i => (μ i).prod (ν i)) := by
  let ρ (i : ι) := law (μ i) (ν i)
  have p (i : ι) (j : Bool) : IsProbabilityMeasure (ρ i j) := by cases j <;> dsimp [ρ,law] <;> infer_instance
  let layers := Measure.infinitePi fun j => Measure.infinitePi fun i => ρ i j
  let bips := Measure.infinitePi fun i => Measure.infinitePi (ρ i)
  let proj (a : Bool → ι → X) := (a false,a true)
  let swap (a : Bool → ι → X) := fun i j => a j i
  let packet (a : ι → Bool → X) := fun i => (a i false,a i true)
  have pr : MeasurePreserving proj layers ((Measure.infinitePi μ).prod (Measure.infinitePi ν)) :=
    ⟨by dsimp [proj]; fun_prop,Measure.infinitePi_map_eval_prod Bool.false_ne_true⟩
  have sw : MeasurePreserving swap layers bips := transpose (fun j i => ρ i j)
  have straight (i : ι) : (Measure.infinitePi (ρ i)).map (fun a => (a false,a true)) = (μ i).prod (ν i) :=
    Measure.infinitePi_map_eval_prod Bool.false_ne_true
  have pk : MeasurePreserving packet bips (Measure.infinitePi fun i => (μ i).prod (ν i)) := by
    refine ⟨by dsimp [packet]; fun_prop, ?_⟩
    change (Measure.infinitePi fun i => Measure.infinitePi (ρ i)).map (fun a i => (a i false,a i true)) = _
    rw [Measure.infinitePi_map_pi (fun i => Measure.infinitePi (ρ i)) (f:=fun (_ : ι) (a : Bool → X) => (a false,a true)) (fun _ => by fun_prop)]
    simp_rw [straight]
  refine ⟨by fun_prop,?_⟩
  rw [← pr.map_eq,Measure.map_map (by fun_prop) pr.measurable]
  exact (pk.comp sw).map_eq

#print axioms transpose
#print axioms zip
end KiwiLean.R404.GPSLayers
