import KiwiLean.S0047.FinitePrefixBand

/-! The two lower staircases reserve twelve cells at degree 48. -/
namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape Finset Twist TripleCap
set_option maxHeartbeats 1500000

def loads : List ℕ := [11,9,7,3,2,2,2]

def choices : List (List ℕ) := [[6,6],[5,3,3,1],[6,3,3],[6,2,2,2]]

def frame : Frame := ⟨[11,9,7],[5,4],[3,3,2,2,1,1],[],[11,9,7],[3,2,2,2],3,5,6,11⟩

private theorem reserve {a : ℕ} {l : List ℕ} (size : a+l.sum = 12)
    (pos : 3 < a) (low : Lower [3,3,2,2,1,1] (a::l)) :
    Prefix.Band 3 38 loads a l := by
  refine ⟨?_,frame,rfl,pos,rfl,rfl,?_,?_,?_,?_,by decide,by decide,by decide,by decide,?_,?_,low⟩
  · rw [size];decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · unfold Frame.Ordered;decide
  · exact ((rectangle (h:=11) (b:=1) (by decide) (by decide)).stack
      (rectangle (h:=9) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)).stack
      (rectangle (h:=7) (b:=1) (by decide) (by decide)) (by decide) (by decide) (by decide)
  exact adjacent (h:=4) (by decide) (by decide)

theorem choices_ok {a : ℕ} {l : List ℕ} (h : a::l ∈ choices) :
    Prefix.Band 3 38 loads a l := by
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact reserve (by decide) (by decide)
      (lower_double (v:=[6]) (w:=[6]) (by decide) (by decide) (by decide))
  · exact reserve (by decide) (by decide)
      (lower_double (v:=[5,1]) (w:=[3,3]) (by decide) (by decide) (by decide))
  · exact reserve (by decide) (by decide)
      (lower_double (v:=[6]) (w:=[3,3]) (by decide) (by decide) (by decide))
  exact reserve (by decide) (by decide)
    (lower_double (v:=[6]) (w:=[2,2,2]) (by decide) (by decide) (by decide))

#print axioms choices_ok
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
