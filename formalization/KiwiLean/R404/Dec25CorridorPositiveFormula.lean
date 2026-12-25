import KiwiLean.R404.Dec25CorridorPositiveCylinder
import Mathlib.MeasureTheory.Constructions.Pi

/-! Any Boolean formula of a fixed set of recorded bits is controlled
by all positive joint intersections. The comparison allows different
probability spaces at the two resolutions and requires no coupling. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set MeasureTheory
open scoped Classical BigOperators

def wireBits {X I:Type*}(E:I→Set X)(x:X)(i:I):Bool:=decide (x∈E i)
def upBits {I:Type*}[Fintype I](b:I→Bool):Finset I:=Finset.univ.filter (fun i=>b i=true)
def downBits {I:Type*}[Fintype I](b:I→Bool):Finset I:=Finset.univ.filter (fun i=>b i=false)

theorem wireAtom {X I:Type*}[Fintype I](E:I→Set X)(b:I→Bool):
    {x|wireBits E x=b}=cylinder E (upBits b) (downBits b):=by
  ext x
  constructor
  · intro eq
    change wireBits E x=b at eq
    constructor
    · intro i hi
      have p:b i=true:=(Finset.mem_filter.mp hi).2
      have on:wireBits E x i=true:=(congrFun eq i).trans p
      simpa only [wireBits,decide_eq_true_eq] using on
    · intro i hi
      have p:b i=false:=(Finset.mem_filter.mp hi).2
      have off:wireBits E x i=false:=(congrFun eq i).trans p
      simpa only [wireBits,decide_eq_false_iff_not] using off
  · rintro ⟨on,off⟩
    funext i
    cases p:b i with
    | false =>
      exact decide_eq_false (off i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩))
    | true =>
      exact decide_eq_true (on i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩))

theorem wireSetMass {X I:Type*}[Fintype I][MeasurableSpace X](μ:Measure X)[IsFiniteMeasure μ]
    (E:I→Set X)(em:∀i,MeasurableSet (E i))(T:Finset (I→Bool)):
    μ.real {x|wireBits E x∈T}=∑b∈T, μ.real (cylinder E (upBits b) (downBits b)):=by
  classical
  have mm:Measurable (wireBits E):=by
    apply Measurable.of_eval
    intro i
    apply measurable_to_bool
    have eq : (fun x => wireBits E x i) ⁻¹' {true} = E i := by
      ext x
      change decide (x ∈ E i) = true ↔ x ∈ E i
      simp only [decide_eq_true_eq]
    rw [eq]
    exact em i
  have eu:{x|wireBits E x∈T}=⋃b∈T,{x|wireBits E x=b}:=by ext;simp
  have dis:PairwiseDisjoint (T:Set (I→Bool)) (fun b=>{x|wireBits E x=b}):=by
    intro a _ b _ ne
    exact disjoint_left.mpr (fun x ha hb=>ne (ha.symm.trans hb))
  rw [eu,measureReal_biUnion_finset dis (fun b _=>mm (measurableSet_singleton b))]
  exact Finset.sum_congr rfl fun b _=>congrArg μ.real (wireAtom E b)

theorem joint_formula_cost {X Y I:Type*}[Fintype I][MeasurableSpace X][MeasurableSpace Y]
    (μ:Measure X)[IsFiniteMeasure μ](ν:Measure Y)[IsFiniteMeasure ν]
    (E:I→Set X)(F:I→Set Y)(em:∀i,MeasurableSet (E i))(fm:∀i,MeasurableSet (F i))
    {D:ℝ}(dn:0≤D)(positive:∀A:Finset I,|μ.real (cylinder E A ∅)-ν.real (cylinder F A ∅)|≤D)
    (T:Finset (I→Bool)):
    |μ.real {x|wireBits E x∈T}-ν.real {x|wireBits F x∈T}|≤T.card*(2^Fintype.card I*D):=by
  rw [wireSetMass μ E em,wireSetMass ν F fm,←Finset.sum_sub_distrib]
  calc _ ≤ ∑b∈T,|μ.real (cylinder E (upBits b) (downBits b))-ν.real (cylinder F (upBits b) (downBits b))|:=
          Finset.abs_sum_le_sum_abs ..
       _ ≤ ∑_b∈T,2^Fintype.card I*D:=by
          apply Finset.sum_le_sum
          intro b _
          apply (signed_cylinder_cost μ ν E F em fm positive (upBits b) (downBits b)).trans
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Finset.card_le_univ _)) dn
       _ = _:=by simp

#print axioms joint_formula_cost
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
end

