import KiwiLean.S0047.EnlargedAdaptiveExactCorner
import KiwiLean.S0047.EnlargedMarkedReserve
/-! A ten-column signed band with six active columns for index 14.
The base lengths total 27 and pay independent clear margins 4 and 5.
Every radius up to 23 fits the six actual pairs-of-four slots. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns
def sixTile (r i:ℕ):ℕ×ℕ:=(3,2*min 4 (r-4*i))
def sixTiles (r:ℕ):List (ℕ×ℕ):=
  [(2,0),(2,0),sixTile r 0,sixTile r 1,sixTile r 2,sixTile r 3,sixTile r 4,sixTile r 5,(2,0),(3,0)]
def sixExtras (r:ℕ):= (sixTiles r).map Prod.snd
def sixBody (r:ℕ):= (sixTiles r).map (fun p=>p.1+p.2)
theorem six_extras (r:ℕ) (R:r≤23):
    (sixExtras r).sum=2*r ∧ (sixBody r).sum=27+2*r:=by
  interval_cases r <;>decide +kernel

theorem six_bounded (r:ℕ):
    (∀p∈sixTiles r,1≤p.1 ∧ p.1≤3) ∧ (∀p∈sixTiles r,p.2≠0→p.1=3):=by
  constructor <;> intro p hp <;> simp only [sixTiles,List.mem_cons,List.mem_nil_iff,or_false] at hp <;>
    rcases hp with h|h|h|h|h|h|h|h|h|h <;> subst p <;> simp [sixTile]

theorem even_colshape {l:List ℕ} (all:∀x∈l,Even x) (i:ℕ):Even ((columnShape l).colLen i):=by
  by_cases h:i<((columnShape l).transpose.rowLens).length
  · have E:=List.getElem_mem (l:=(columnShape l).transpose.rowLens) h
    rw [YoungDiagram.get_rowLens,YoungDiagram.rowLen_transpose,columnShape_cols] at E
    exact all _ (List.mem_filter.mp ((positiveSorted_perm l).mem_iff.mpr E)).1
  · have Z:(columnShape l).rowLen 0 ≤ i :=by simpa only [YoungDiagram.length_rowLens,YoungDiagram.colLen_transpose,not_lt] using h
    rw [col_zero_after _ _ Z];exact ⟨0,rfl⟩

theorem six_extra_shape (r:ℕ):
   (∀i,Even ((columnShape (sixExtras r)).colLen i)) ∧ (columnShape (sixExtras r)).rowLen 0≤8:=by
  constructor
  · apply even_colshape;intro x hx
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hx
    simp only [sixTiles,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with h|h|h|h|h|h|h|h|h|h <;> subst p <;> simp [sixTile]
  · simp only [columnShape_rowLen,sixExtras,sixTiles,sixTile,List.map_cons,List.map_nil,List.countP_cons,List.countP_nil,decide_eq_true_eq]
    split_ifs <;>omega

lemma col_list_mono {l s:List ℕ} (fit:List.Forall₂ (·≤·) l s) (tail:List ℕ):
    columnShape l≤columnShape (s++tail):=by
  apply YoungDiagram.le_of_forall_rowLen_le;intro i
  simp only [columnShape_rowLen,List.countP_append]
  suffices H:l.countP (fun n=>decide (i<n))≤s.countP (fun n=>decide (i<n)) by omega
  induction fit with
  | nil=>simp
  | cons h _ ih=>simp only [List.countP_cons,decide_eq_true_eq];split_ifs <;>omega

theorem six_subshape (r a b c d e f g h s t:ℕ) (tail:List ℕ)
    (A:11≤a) (B:11≤b) (C:11≤c) (D:11≤d) (E:11≤e) (F:11≤f)
    (G:8≤g) (H:8≤h) (S:8≤s) (T:8≤t):
    columnShape (sixBody r)≤columnShape ((g-3)::(h-2)::a::b::c::d::e::f::s::t::tail):=by
  apply col_list_mono (s:=[g-3,h-2,a,b,c,d,e,f,s,t]) (tail:=tail)
  simp only [sixBody,sixTiles,sixTile,List.map_cons,List.map_nil]
  repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil | omega

#print axioms six_extra_shape
#print axioms six_subshape
end
end KiwiLean.S0047.Marked
