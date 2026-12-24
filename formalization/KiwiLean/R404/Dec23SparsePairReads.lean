import KiwiLean.R404.Dec23FixedDiskGuard
import KiwiLean.R404.Dec23PhysicalPairDiagram
/-! A finite diagram tested only at the genuinely separated pairs.
In particular no convergence at coincident or overlapping disks, and no
multipart set event, is hidden in the weak-law input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory
open scoped ENNReal Topology Classical
variable {ι:Type*} [Fintype ι]
def edgeLookup (D:Finset (ι×ι))(x:D→Bool)(i j:ι):Bool:=if h:(i,j)∈D then x ⟨(i,j),h⟩ else false

def deckPairDiagram (D:Finset (ι×ι))(J:Finset ι)(d:(D→Bool)×(ι→ℝ)×(ι→ℝ)):PairDiagram ι:=
  ⟨⟨edgeLookup D d.1,fun i=>decide (∃j∈J,edgeLookup D d.1 i j=true),fun _=>false⟩,d.2⟩

theorem continuous_deckDiagram (D:Finset (ι×ι))(J:Finset ι):Continuous (deckPairDiagram D J):=by
  let f:=fun x:D→Bool=>(⟨edgeLookup D x,fun i=>decide (∃j∈J,edgeLookup D x i j=true),fun _=>false⟩:PairBits ι)
  exact ((continuous_of_discreteTopology:Continuous f).comp continuous_fst).prodMk continuous_snd

def trueEdgeData (U:Set Site)(W I:Finset Site)(idx:Site→ι)(Q:ι→Set Site)(G:Site→Prop)(k:ℝ)(D:Finset (ι×ι)):
    (D→Bool)×(ι→ℝ)×(ι→ℝ):=
  ⟨fun e=>decide (terminalPair U (Q e.1.1) (Q e.1.2)),fun j=>k*criticalCellWeight W idx G j,fun j=>k*criticalCellWeight I idx G j⟩

theorem sparse_read_is_exact (U:Set Site)(W I:Finset Site)(idx:Site→ι)(Q:ι→Set Site)(G:Site→Prop)(k:ℝ)
    (J:Finset ι)(far:ι→Finset ι)(active:Finset ι)(cover:∀z∈I,idx z∈active)(D:Finset (ι×ι))
    (seen:∀i∈active,∀j∈far i∪J,(i,j)∈D)(φ:ℝ→ℝ):
    pairAreaProbe far φ (deckPairDiagram D J (trueEdgeData U W I idx Q G k D))=
      pairAreaProbe far φ (physicalPairDiagram U W I idx Q G k (finiteTerminalUnion J Q) ∅):=by
  let T:=trueEdgeData U W I idx Q G k D
  have edge {i j:ι}(h:(i,j)∈D):edgeLookup D T.1 i j=decide (terminalPair U (Q i) (Q j)):=by
    simp [edgeLookup,h,T,trueEdgeData]
  unfold pairAreaProbe
  apply Finset.sum_congr rfl
  intro i _
  by_cases a:i∈active
  · have guard:(∃j∈J,edgeLookup D T.1 i j=true)↔terminalPair U (Q i) (finiteTerminalUnion J Q):=by
      rw [union_terminal_pair]
      constructor
      · rintro ⟨j,hj,b⟩
        exact ⟨j,hj,of_decide_eq_true ((edge (seen i a j (Finset.mem_union_right _ hj))).symm.trans b)⟩
      · rintro ⟨j,hj,b⟩
        exact ⟨j,hj,(edge (seen i a j (Finset.mem_union_right _ hj))).trans (decide_eq_true b)⟩
    have no:¬terminalPair U (Q i) ∅:=by rintro ⟨x,_,y,hy,_⟩;exact hy
    have mask:(far i).filter (fun j=>edgeLookup D T.1 i j=true)=(far i).filter (fun j=>decide (terminalPair U (Q i) (Q j))=true):=by
      apply Finset.filter_congr
      intro j hj
      rw [edge (seen i a j (Finset.mem_union_left _ hj))]
    change (if decide (∃j∈J,edgeLookup D T.1 i j=true) && !false then _ else _)=(if decide (terminalPair U (Q i) (finiteTerminalUnion J Q)) && !decide (terminalPair U (Q i) ∅) then _ else _)
    simp only [guard,no,decide_false,Bool.not_false,Bool.and_true]
    split
    · change (k*criticalCellWeight I idx G i)*φ (∑j∈(far i).filter (fun j=>edgeLookup D T.1 i j=true),k*criticalCellWeight W idx G j)=
          (k*criticalCellWeight I idx G i)*φ (∑j∈(far i).filter (fun j=>decide (terminalPair U (Q i) (Q j))=true),k*criticalCellWeight W idx G j)
      rw [mask]
    · rfl
  · have z:criticalCellWeight I idx G i=0:=by
      apply Finset.sum_eq_zero
      intro y yy
      have ne:idx y≠i:=fun eq=>a (eq ▸ cover y yy)
      simp [ne]
    unfold deckPairDiagram trueEdgeData physicalPairDiagram
    dsimp only
    rw [z,mul_zero,zero_mul,zero_mul]
    split <;> split <;> rfl

#print axioms continuous_deckDiagram
#print axioms sparse_read_is_exact
end KiwiLean.R404.Triangular.RecordCross
end
