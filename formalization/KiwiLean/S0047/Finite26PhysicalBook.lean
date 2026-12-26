import KiwiLean.S0047.Finite26SuffixInputs
import KiwiLean.S0047.Finite26PhysicalList

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def convert (e : NativeSuffix.Entry) : PhysicalList.Entry := ⟨e.rows,e.weight,e.sym,e.alt⟩
def book : List PhysicalList.Entry := NativeSuffix.entries.map convert
def validRecord (e : PhysicalList.Entry) : Bool := decide (PhysicalList.Entry.Valid 26 NativeWeights.X e)

/-- Reassemble disjoint slices, without rereading their entries. -/
theorem stitchRecords {α : Type} (L : List α) (g : α → Bool) (i k : ℕ)
    (seg : ((L.drop i).take k).all g = true)
    (rest : (L.drop (i+k)).all g = true) : (L.drop i).all g = true := by
  calc
    _ = (((L.drop i).take k) ++ ((L.drop i).drop k)).all g :=
      congrArg (fun u : List α => u.all g) (List.take_append_drop k (L.drop i)).symm
    _ = true := by simp only [List.all_append,seg,List.drop_drop,rest,Bool.true_and]

#print axioms stitchRecords

end
end KiwiLean.S0047.FiniteAtlas26.Physical
