import KiwiLean.R033.BorelRoots
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
/-! Product-law removal of two trailing zeros for an arbitrary independent
coefficient family, before any asymptotic approximation or conditioning.
This theorem does not impose a density, nor does it ignore the all-zero
polynomial. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def avoidAt (a:ℕ→Ω→ℝ) (d:ℕ) : Set Ω := {ω|Avoid (kac d (fun i=>a i ω))}
def zeroAt (a:ℕ→Ω→ℝ) (i:ℕ) : Set Ω := {ω|a i ω=0}
def doubleZero (a:ℕ→Ω→ℝ) (d:ℕ) : Set Ω := zeroAt a d ∩ zeroAt a (d+1)
private def fill (I:Finset ℕ) (u:I→ℝ) (i:ℕ) : ℝ := if hi:i∈I then u ⟨i,hi⟩ else 0
private theorem fill_m (I:Finset ℕ) (i:ℕ) : Measurable (fun u:I→ℝ=>fill I u i) := by
  by_cases hi:i∈I
  · simpa only [fill,dite_eq_left hi] using (measurable_pi_apply (X:=fun _:I=>ℝ) (⟨i,hi⟩:I))
  · simpa only [fill,dite_eq_right hi] using (measurable_const (a:=(0:ℝ)) : Measurable (fun _:(I→ℝ)=>(0:ℝ)))

theorem prefix_two_zeros {a:ℕ→Ω→ℝ} (indep:iIndepFun a μ) (ma:∀i,Measurable (a i)) (d:ℕ) :
    μ (avoidAt a d ∩ doubleZero a d) = μ (avoidAt a d) * μ (zeroAt a d) * μ (zeroAt a (d+1)) := by
  let I:=range d
  let J:Finset ℕ:={d,d+1}
  have dis:Disjoint I J := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    have small:i<d:=mem_range.mp hi
    have cases:i=d ∨ i=d+1 := by simpa [J] using hj
    omega
  let A:Set (I→ℝ):={v|Avoid (kac d (fill I v))}
  let u:J:=⟨d,by simp [J]⟩
  let v:J:=⟨d+1,by simp [J]⟩
  let B:Set (J→ℝ):={w| w u=0} ∩ {w|w v=0}
  have ha:MeasurableSet A:=measurable_avoid (fill_m I) d
  have hb:MeasurableSet B:=
    ((measurable_pi_apply (X:=fun _:J=>ℝ) u) (measurableSet_singleton (0:ℝ))).inter
      ((measurable_pi_apply (X:=fun _:J=>ℝ) v) (measurableSet_singleton (0:ℝ)))
  have P:=(indep.indepFun_finset I J dis ma).measure_inter_preimage_eq_mul A B ha hb
  have EA: (fun ω (i:I)=>a i ω) ⁻¹' A = avoidAt a d := by
    ext ω
    have W:kac d (fill I (fun i=>a i ω))=kac d (fun i=>a i ω):=by
      unfold kac;exact Finset.sum_congr rfl fun i hi=>by simp [fill,show i∈I from hi]
    change Avoid _ ↔ Avoid _
    rw [W]
  have EB:(fun ω (i:J)=>a i ω) ⁻¹' B = doubleZero a d:=rfl
  rw [EA,EB] at P
  have pair:μ (doubleZero a d) = μ (zeroAt a d)*μ (zeroAt a (d+1)) :=
    (indep.indepFun (show d≠d+1 by omega)).measure_inter_preimage_eq_mul
      {0} {0} (measurableSet_singleton _) (measurableSet_singleton _)
  rw [P,pair,mul_assoc]

theorem exact_degree_drop {a:ℕ→Ω→ℝ} (indep:iIndepFun a μ) (ma:∀i,Measurable (a i)) (k:ℕ) :
    let d:=2*k+1
    μ (avoidAt a (d+2)) =
      μ ((zeroAt a (d+1))ᶜ ∩ avoidAt a (d+2)) +
      μ (avoidAt a d) * μ (zeroAt a d) * μ (zeroAt a (d+1)) := by
  intro d
  have E:avoidAt a (d+2) = ((zeroAt a (d+1))ᶜ ∩ avoidAt a (d+2)) ∪ (avoidAt a d ∩ doubleZero a d) := by
    ext ω
    have eq:=degree_pair k (fun i=>a i ω)
    change Avoid _ ↔ (_≠0 ∧ Avoid _) ∨ (Avoid _ ∧ _=0 ∧ _=0)
    simpa only [and_left_comm,and_comm,and_assoc] using eq
  have hd:Disjoint ((zeroAt a (d+1))ᶜ ∩ avoidAt a (d+2)) (avoidAt a d ∩ doubleZero a d) := by
    exact Set.disjoint_left.mpr fun _ hl hr=>hl.1 hr.2.2
  have hm:MeasurableSet (avoidAt a d ∩ doubleZero a d):=
    (measurable_avoid ma d).inter (((ma d) (measurableSet_singleton _)).inter ((ma _) (measurableSet_singleton _)))
  calc μ (avoidAt a (d+2)) = μ (((zeroAt a (d+1))ᶜ ∩ avoidAt a (d+2)) ∪ (avoidAt a d ∩ doubleZero a d)) := congrArg μ E
    _ = _ := by rw [measure_union hd hm,prefix_two_zeros indep ma]
#print axioms prefix_two_zeros
#print axioms exact_degree_drop
end KiwiLean.R033
