import KiwiLean.R033.SectionInput
import KiwiLean.R033.FourBoxMass
import KiwiLean.R033.ObservableFourReference
import KiwiLean.R033.FourWindowPrice
/-! Exact four-window probability for the *actual* coupled block sums,
not merely for independent copies hypothesized after observing coefficients. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.Gauss KiwiLean.P4b.FBM
open scoped ENNReal
def readRev (i:Fin 4):Bool:=decide (2 ≤ i.val)
def readNeg (i:Fin 4):Bool:=decide (i.val%2=1)
def coupledFour {Y:Type}(F:FBM (1/2))(e:ℕ→Y→F.Ω×F.Ω)(H:ℕ)
    (S:Fin 4→Set ℝ)(k:Fin 4→ℝ→ℝ):Set (Fin 3→Y):=
  {z|∀i:Fin 4,∀t∈S i,(∑j∈range (prefixCover H),ordinaryRefPulse F j ((H:ℝ)+2)
       (pairPick (readNeg i) (e j (if readRev i then z 1 else z 0))) t) ≤ k i t}

theorem actual_coupled_four_law {Y:Type}[MeasurableSpace Y]
    (F:FBM.{0} (1/2))(W:Measure Y)[IsProbabilityMeasure W]
    (e:ℕ→Y→F.Ω×F.Ω)(ind:iIndepFun e W)(noise:∀i,MeasurePreserving (e i) W (F.μ.prod F.μ))(H:ℕ):
    ∃Q:PathLaw (windowKernel 2 ((H:ℝ)+2)),∀(S:Fin 4→Set ℝ)
    (k:Fin 4→ℝ→ℝ),(∀i,(S i).Nonempty)→(∀i,Continuous (k i))→
    MeasurableSet (coupledFour F e H S k) ∧
    (Measure.pi (fun _:Fin 3=>W)).real (coupledFour F e H S k)=
      (Measure.pi (fun _:Fin 4=>Q.μ)).real (fourEvents (fun _=>Q) S k):=by
  obtain ⟨Q,p,P,get⟩:=physical_four_reference F W e ind noise H
  refine ⟨Q,?_⟩
  intro S k ne ck
  let A:=fun i:Fin 4=>below Q.X (S i) (k i)
  have m(i:Fin 4):MeasurableSet (A i):=light_window_below_meas Q (S i) (ne i) (ck i)
  have E:coupledFour F e H S k=p ⁻¹' nestedFour A:=by
    ext z
    have equiv(i:Fin 4):((∀t∈S i,(∑j∈range (prefixCover H),ordinaryRefPulse F j ((H:ℝ)+2)
       (pairPick (readNeg i) (e j (if readRev i then z 1 else z 0))) t)≤k i t)↔
        fourPick (readRev i) (readNeg i) (p z)∈A i):=by
      change _ ↔ ∀t∈S i,Q.X t (fourPick (readRev i) (readNeg i) (p z))≤k i t
      simp only [get]
    change (∀i:Fin 4,_) ↔ (((p z).1.1∈A 0 ∧ (p z).1.2∈A 1) ∧ (p z).2.1∈A 2 ∧ (p z).2.2∈A 3)
    constructor
    · intro Z
      exact ⟨⟨(equiv 0).mp (Z 0),(equiv 1).mp (Z 1)⟩,(equiv 2).mp (Z 2),(equiv 3).mp (Z 3)⟩
    · intro Z i
      apply (equiv i).mpr
      fin_cases i
      · exact Z.1.1
      · exact Z.1.2
      · exact Z.2.1
      · exact Z.2.2
  rw [E]
  exact ⟨P.measurable (((m 0).prod (m 1)).prod ((m 2).prod (m 3))),four_box_mass _ _ p P A m⟩
#print axioms actual_coupled_four_law
end KiwiLean.R033
