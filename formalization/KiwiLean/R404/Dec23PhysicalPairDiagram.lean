import KiwiLean.R404.Dec23FarPairMass
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
/-! An explicitly finite two-terminal ordinary observable plus the true
old critical area-weight vectors. There are no limit-component labels and
no test of the intersection of several independent paths. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical Topology BoundedContinuousFunction
variable {ι:Type*} [Fintype ι]

abbrev PairBits (ι:Type*) := (ι→ι→Bool) × (ι→Bool) × (ι→Bool)
abbrev PairDiagram (ι:Type*) := PairBits ι × (ι→ℝ) × (ι→ℝ)

def pairAreaProbe (far:ι→Finset ι)(φ:ℝ→ℝ)(d:PairDiagram ι):ℝ:=
  ∑j:ι,if d.1.2.1 j && !d.1.2.2 j then
    d.2.2 j*φ (∑i∈(far j).filter (fun i=>d.1.1 j i=true),d.2.1 i) else 0

def physicalPairDiagram (U:Set Site)(W I:Finset Site)(idx:Site→ι)(Q:ι→Set Site)(G:Site→Prop)(k:ℝ)(B O:Set Site):PairDiagram ι:=
  ⟨⟨fun i j=>decide (terminalPair U (Q i) (Q j)),fun i=>decide (terminalPair U (Q i) B),
     fun i=>decide (terminalPair U (Q i) O)⟩,fun i=>k*criticalCellWeight W idx G i,fun i=>k*criticalCellWeight I idx G i⟩

theorem finite_pair_probe (U:Set Site)(W I:Finset Site)(idx:Site→ι)(Q:ι→Set Site)(G:Site→Prop)
    (k:ℝ)(B O:Set Site)(far:ι→Finset ι)(φ:ℝ→ℝ):
    pairAreaProbe far φ (physicalPairDiagram U W I idx Q G k B O)=
      k*∑z∈I,if G z ∧ terminalPair U (Q (idx z)) B ∧ ¬terminalPair U (Q (idx z)) O then
        φ (k*cellSignatureMass W idx G (farPairSignature U (Q (idx z)) Q (far (idx z)))) else 0:=by
  let row (j:ι):=if terminalPair U (Q j) B ∧ ¬terminalPair U (Q j) O then
      φ (k*cellSignatureMass W idx G (farPairSignature U (Q j) Q (far j))) else 0
  have E:pairAreaProbe far φ (physicalPairDiagram U W I idx Q G k B O)=
      ∑j:ι,(k*criticalCellWeight I idx G j)*row j:=by
    unfold physicalPairDiagram pairAreaProbe
    apply Finset.sum_congr rfl
    intro j _
    simp only [row,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,
      cellSignatureMass,farPairSignature,Finset.mul_sum]
    split <;> simp
  rw [E]
  simp only [criticalCellWeight,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases gz:G z
  · rw [Finset.sum_eq_single_of_mem (idx z) (Finset.mem_univ _) (fun j _ ne=>by simp [Ne.symm ne])]
    simp [gz,row]
  · simp [gz]

theorem continuous_pairAreaProbe (far:ι→Finset ι){φ:ℝ→ℝ}(hc:Continuous φ):
    Continuous (pairAreaProbe far φ):=by
  apply continuous_iff_continuousAt.mpr
  intro d
  have lock:Tendsto (Prod.fst:PairDiagram ι→PairBits ι) (𝓝 d) (𝓝 d.1):=continuous_fst.continuousAt
  rw [nhds_discrete (PairBits ι),tendsto_pure] at lock
  let M:=fun u:PairDiagram ι=>pairAreaProbe far φ (d.1,u.2)
  have so:Continuous M:=by
    unfold M pairAreaProbe
    apply continuous_finsetSum
    intro j _
    dsimp only
    by_cases h : (d.1.2.1 j && !d.1.2.2 j) = true
    · simp only [ite_eq_left h]
      exact ((continuous_apply j).comp (continuous_snd.comp continuous_snd)).mul
        (hc.comp (by
          exact continuous_finsetSum (f:=fun i (u:PairDiagram ι)=>u.2.1 i) ((far j).filter (fun i=>d.1.1 j i=true))
            (fun i _=>(continuous_apply i).comp (continuous_fst.comp continuous_snd))))
    · simp only [ite_eq_right h]
      exact continuous_const
  exact so.continuousAt.tendsto.congr' (lock.mono (fun u eq=>by change pairAreaProbe far φ (d.1,u.2)=pairAreaProbe far φ u;rw [←eq]))

#print axioms finite_pair_probe
#print axioms continuous_pairAreaProbe
end KiwiLean.R404.Triangular.RecordCross
end

