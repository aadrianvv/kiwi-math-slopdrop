import KiwiLean.R412.SearchMetadataTemplates
import KiwiLean.R412.SearchForestPegWords
import KiwiLean.R412.SearchForestStreamCore

/-! A literal finite host advice array for the entire stored chart board.
Its keys contain only two host colours, two slot/peg tokens, and the shape.
There is one common table before the input graph; bounds are uniform over
all chart candidates including failed candidates. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive ForestMeter
variable {h : ℕ} (b : Shape h)
abbrev BoardKey := b.Palette×b.Palette×b.Points (X:=Bool)×b.Points (X:=Bool)
abbrev BoardAdvice := List (Route b.RawRays×ChartWord (b.Points (X:=Bool)) b.Cells)
noncomputable def adviceWords (u : b.BoardKey) : b.BoardAdvice :=
  (b.templateRoutes u.1 u.2.1).map (fun r=>(r,b.chartTemplate u.1 u.2.2.1 u.2.2.2 r))
noncomputable def boardBook : List (b.BoardKey×b.BoardAdvice) :=
  Finset.univ.toList.map (fun k : b.BoardKey=>(k,b.adviceWords k))
def bookRead (tab : List (b.BoardKey×b.BoardAdvice)) (q : b.BoardKey) := pegRead ([]:b.BoardAdvice) q tab
theorem bookRead_val (q : b.BoardKey) : (b.bookRead b.boardBook q).1=b.adviceWords q :=
  pegRead_on [] _ _ _ (Finset.mem_toList.mpr (Finset.mem_univ _))
theorem bookRead_work (q : b.BoardKey) : (b.bookRead b.boardBook q).2≤3*b.boardBook.length+1 :=
  pegRead_work .. 
noncomputable def sideBudget (k:b.BoardKey) :=
  (b.adviceWords k).length+((b.adviceWords k).map (fun e=>e.2.length)).sum
noncomputable def bookSize := b.boardBook.length + Finset.univ.sup (fun k:b.BoardKey=>b.sideBudget k)
noncomputable def boardShelf (h : ℕ) := Finset.univ.sup (fun b:Shape h=>b.bookSize)
theorem bookSize_le (k : b.BoardKey) :
    b.boardBook.length ≤ boardShelf h ∧ b.sideBudget k ≤ boardShelf h := by
  have B:b.bookSize≤boardShelf h:=Finset.le_sup (f:=fun a:Shape h=>a.bookSize) (Finset.mem_univ b)
  have S:b.sideBudget k≤Finset.univ.sup (fun k:b.BoardKey=>b.sideBudget k):=Finset.le_sup (Finset.mem_univ _)
  unfold bookSize at B
  exact ⟨by omega,by omega⟩
private theorem item_le_sum {a:ℕ} {l:List ℕ} (ha:a∈l) : a≤l.sum := by
  induction l with
  | nil=>simp at ha
  | cons b l ih=>rcases List.mem_cons.mp ha with e|e
                 · subst a;simp
                 · have h:=ih e;rw [List.sum_cons];omega
theorem adviceBounds (k : b.BoardKey) :
    (b.adviceWords k).length ≤ boardShelf h ∧
      ∀ p∈b.adviceWords k,p.2.length≤boardShelf h := by
  have H:=(b.bookSize_le k).2
  unfold sideBudget at H
  refine ⟨by omega,?_⟩
  intro p hp
  have Q : p.2.length ∈ (b.adviceWords k).map (fun e=>e.2.length) := List.mem_map.mpr ⟨p,hp,rfl⟩
  have P:=item_le_sum Q
  omega

variable {X:Type}
def chartKeys (t:b.Points (X:=X)→b.Palette×ℕ) (x y:b.Points (X:=X)) : b.BoardKey×ℕ :=
  let a:=t x;let z:=t y;((a.1,z.1,b.token false x,b.token true y),a.2+z.2+6)
def boardTemplateRead (tab:List (b.BoardKey×b.BoardAdvice)) (t:b.Points (X:=X)→b.Palette×ℕ)
    (x y:b.Points (X:=X)) (kt:ℕ) :=
  let a:=b.chartKeys t x y
  let z:=b.bookRead tab a.1
  (z.1,a.2+z.2*(kt+1)+4)
theorem boardTemplateRead_val (t:b.Points (X:=X)→b.Palette×ℕ) (x y:b.Points (X:=X)) (kt:ℕ) :
    (b.boardTemplateRead b.boardBook t x y kt).1=b.adviceWords ((t x).1,(t y).1,b.token false x,b.token true y) :=
  b.bookRead_val _
theorem boardTemplateRead_work (t:b.Points (X:=X)→b.Palette×ℕ) (x y:b.Points (X:=X)) (kt c:ℕ)
    (C:∀i,(t i).2≤c) :
    (b.boardTemplateRead b.boardBook t x y kt).2≤c+c+6+(3*boardShelf h+1)*(kt+1)+4 := by
  let k:=(b.chartKeys t x y).1
  have Z:=(b.bookRead_work k).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (b.bookSize_le k).1) 1)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (C _) (C _)) 6)
    (Nat.mul_le_mul_right _ Z)) 4

def spliceWords (o:X) (x y:b.Points (X:=X)) (l:ChartWord (b.Points (X:=Bool)) b.Cells) (u:ℕ) :=
  let a:=mapRecords (b.mapLeg (b.fill o x y)) l
  (a.1,a.2*(u+1)+4)
theorem spliceWords_actual (o:X) (x y:b.Points (X:=X)) (t:b.Points (X:=X)→b.Palette)
    (r:Route b.RawRays) (u:ℕ) :
    (b.spliceWords o x y (b.chartTemplate (t x) (b.token false x) (b.token true y) r) u).1 =
      b.standardWords.full t x y r := (mapRecords_val ..).trans (b.substitute_template o t x y r)
theorem spliceWords_ticks (o:X) (x y:b.Points (X:=X)) (l:ChartWord (b.Points (X:=Bool)) b.Cells) (u:ℕ) :
    (b.spliceWords o x y l u).2=(4*l.length+1)*(u+1)+4 := by simp only [spliceWords,mapRecords_cost]
#print axioms adviceBounds
#print axioms boardTemplateRead_val
#print axioms boardTemplateRead_work
#print axioms spliceWords_actual
end KiwiLean.R412.Routing.Diagram.Search.Shape
