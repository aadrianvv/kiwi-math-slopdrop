import KiwiLean.S0047.EnlargedAdaptiveSixTiles
import Mathlib.Data.List.Forall2
/-! An actual Young diagram majorizing a fixed lower column list admits the
same two reserved-column cells. Extra height and all columns after the
prescribed prefix are retained on their original physical target. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns
def prefixFits (μ:YoungDiagram) (l:List ℕ):Prop :=
  ∀ j (h:j<l.length), l[j]≤μ.colLen j

lemma prefix_lift_reserved (μ:YoungDiagram) {lo l:List ℕ} {x y:ℕ}
    (order:((x+3)::(y+2)::l).Perm lo) (fit:prefixFits μ lo):
    ∃X Y s, μ=columnShape ((X+3)::(Y+2)::s) ∧ columnShape (x::y::l)≤columnShape (X::Y::s):=by
  let cs:=(List.range lo.length).map μ.colLen
  have pair:List.Forall₂ (·≤·) lo cs:=by
    apply List.forall₂_of_length_eq_of_get (by simp [cs])
    intro j h1 h2
    simpa only [cs,List.get_eq_getElem,List.getElem_map,List.getElem_range] using fit j h1
  obtain ⟨ds,G,P⟩:=List.perm_comp_forall₂ order pair
  cases G with
  | @cons _ X _ ds hx G =>
    cases G with
    | @cons _ Y _ ds hy G =>
      let tail:=(List.range (μ.rowLen 0)).map (fun i=>μ.colLen (lo.length+i))
      have padded:columnShape (cs++tail)=μ:=by
        have h:=padded_shape μ (lo.length+μ.rowLen 0) (by omega)
        simpa only [List.range_add,List.map_append,List.map_map,Function.comp_def,cs,tail] using h
      have orig:= (perm_shape (P.append_right tail)).trans padded
      refine ⟨X-3,Y-2,ds++tail,?_,?_⟩
      · rw [Nat.sub_add_cancel (by omega:3≤X),Nat.sub_add_cancel (by omega:2≤Y)]
        exact orig.symm
      · exact col_list_mono (s:=(X-3)::(Y-2)::ds)
          (List.Forall₂.cons (by omega) (List.Forall₂.cons (by omega) G)) tail

def subColumnsCheck (b s:List ℕ):Bool :=
  (List.range (b.sum+1)).all fun i=>decide (b.countP (fun n=>decide (i<n))≤s.countP (fun n=>decide (i<n)))
lemma sub_columns_sound {b s:List ℕ} (ok:subColumnsCheck b s=true):
    columnShape b≤columnShape s:=by
  apply YoungDiagram.le_of_forall_rowLen_le;intro i
  simp only [columnShape_rowLen]
  by_cases H:i≤b.sum
  · exact of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr (by omega)))
  · have Z:b.countP (fun n=>decide (i<n))=0:=by
      apply List.countP_eq_zero.mpr;intro z hz
      have := List.single_le_sum (l:=b) (fun v _=>Nat.zero_le v) z hz
      simpa using (show ¬i<z by omega)
    omega
#print axioms prefix_lift_reserved
#print axioms sub_columns_sound
end
end KiwiLean.S0047.Marked
