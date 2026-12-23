import KiwiLean.R412.SearchRawAtlas
import KiwiLean.R412.LinkMatrix

/-! # The LP link rows only need a fixed-host ordered dictionary

The semantic plan uses `Finset.toList` to order the terms in short and
outgoing blocks. All the finite sets in those order choices live on
the guessed bounded host, *not* on source vertices. Store their names
once, before the graph is given. Every application below substitutes
only the finite tag and the two input vertices. It neither enumerates
subsets of source vertices nor performs a real comparison.
-/
set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive
variable {h : ℕ} (b : Shape h)

structure WordOrder where
  edges : List b.Cells
  short : b.Palette → List b.Cells
  out : b.Palette → List b.RawRays
  except : b.RawRays → List b.RawRays

/-- This finite advice depends only on the numbered host shape. -/
noncomputable def standardWords : b.WordOrder where
  edges := univ.toList
  short c := (univ.filter fun e => b.rawLong e=false ∧ b.active c e).toList
  out c := (univ.filter fun l : b.RawRays => b.ends.src l=c).toList
  except l := ((univ.filter fun j : b.RawRays => b.ends.src j=b.ends.src l).erase l).toList

theorem standardWords_covers (e : b.Cells) : e ∈ b.standardWords.edges :=
  mem_toList.mpr (mem_univ _)

variable {X : Type}

abbrev here (l : b.RawRays) : b.Points (X := X) := .inr (b.tailPeg l)
def routeRead (tag : b.Points (X := X) → b.Palette) (x y : b.Points (X := X)) :
    Option b.RawRays → Bool
  | none => decide (tag x=tag y)
  | some l => decide (b.ends.src l=tag x ∧ b.ends.dst l=tag y)

def routeLeg (e : b.Cells) (x y : b.Points (X := X)) :=
  (e,b.localProject e x,b.localProject e y)

def WordOrder.block {b : Shape h} (a : b.WordOrder) (c : b.Palette) (ls : List b.RawRays)
    (x y : b.Points (X := X)) : ChartWord (b.Points (X := X)) b.Cells :=
  (a.short c).map (fun e => b.routeLeg e x y) ++ ls.map (fun l => b.routeLeg l.1.val x y)

def WordOrder.localWord {b : Shape h} (a : b.WordOrder) (tag : b.Points (X := X) → b.Palette)
    (x y : b.Points (X := X)) : Option b.RawRays → ChartWord (b.Points (X := X)) b.Cells
  | none => a.block (tag x) (a.out (tag x)) x y
  | some l => a.block (b.ends.src l) (a.except l) x (b.here l) ++ [b.routeLeg l.1.val x y] ++
    a.block (b.ends.src (b.dual l)) (a.except (b.dual l)) (b.here (b.dual l)) y

def WordOrder.parts {b : Shape h} (a : b.WordOrder) (tag : b.Points (X := X) → b.Palette)
    (x y : b.Points (X := X)) (l : Option b.RawRays) : Parts (b.Points (X := X)) b.Cells :=
  let w := a.localWord tag x y l
  ⟨w.length,fun i => (w.get i).1,fun i => (w.get i).2.1,fun i => (w.get i).2.2⟩

theorem routeRead_exact (tag : b.Points (X := X) → b.Palette) (ok : b.PlanChecks tag)
    (x y : b.Points (X := X)) (l : Option b.RawRays) :
    b.routeRead tag x y l=true ↔ (b.makeAtlas tag ok).path x y (localRoute l) := by
  cases l <;> exact decide_eq_true_iff

/-- Equality of every projected endpoint and every repeated edge in
each local LP row, rather than only equality of the total leg count. -/
theorem localParts_exact (tag : b.Points (X := X) → b.Palette) (ok : b.PlanChecks tag)
    (x y : b.Points (X := X)) (l : Option b.RawRays) :
    b.standardWords.parts tag x y l = (b.makePlan tag ok).parts x y (localRoute l) := by
  let A := b.makeAtlas tag ok
  let P := b.makePlan tag ok
  have sh (c : b.Palette) : b.standardWords.short c = (P.short c).toList := rfl
  have out (c : b.Palette) : b.standardWords.out c = (StarData.outgoing A c).toList := by
    apply congrArg Finset.toList
    ext q
    simp only [StarData.outgoing,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  have exc (j : b.RawRays) :
      b.standardWords.except j = ((StarData.outgoing A (A.graph.src j)).erase j).toList := by
    apply congrArg Finset.toList
    ext q
    simp only [StarData.outgoing,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  change (b.standardWords.localWord tag x y l).parts = (P.word x y (localRoute l)).parts
  apply congrArg ChartWord.parts
  cases l with
  | none =>
    simp only [WordOrder.localWord,WordOrder.block,localRoute,StarPlan.word,StarPlan.staying,StarPlan.block,
      StarPlan.shortWord,sh,out]
    rfl
  | some l =>
    simp only [WordOrder.localWord,WordOrder.block,localRoute,StarPlan.word,StarPlan.hop,StarPlan.side,
      StarPlan.block,StarPlan.shortWord,sh,exc]
    rfl

private theorem short_size (c : b.Palette) :
    (b.standardWords.short c).length ≤ Fintype.card b.Cells := by
  change (univ.filter _).toList.length ≤ _
  rw [length_toList]
  exact card_le_univ _

private theorem out_size (c : b.Palette) :
    (b.standardWords.out c).length ≤ Fintype.card b.RawRays := by
  change (univ.filter _).toList.length ≤ _
  rw [length_toList]
  exact card_le_univ _

private theorem except_size (l : b.RawRays) :
    (b.standardWords.except l).length ≤ Fintype.card b.RawRays := by
  change ((univ.filter _).erase l).toList.length ≤ _
  rw [length_toList]
  exact card_le_univ _

/-- A bad local route or tag cannot make one coupling constraint
contain a source-dependent number of terms. -/
theorem local_word_length (tag : b.Points (X := X) → b.Palette)
    (x y : b.Points (X := X)) (l : Option b.RawRays) :
    (b.standardWords.parts tag x y l).n ≤
      2*(Fintype.card b.Cells + Fintype.card b.RawRays)+1 := by
  cases l with
  | none =>
    have ha := b.short_size (tag x)
    have hb := b.out_size (tag x)
    simp only [WordOrder.parts,WordOrder.localWord,WordOrder.block,List.length_append,List.length_map]
    omega
  | some l =>
    have ha := b.short_size (b.ends.src l)
    have hb := b.except_size l
    have hc := b.short_size (b.ends.src (b.dual l))
    have hd := b.except_size (b.dual l)
    simp only [WordOrder.parts,WordOrder.localWord,WordOrder.block,List.length_append,List.length_map,
      List.length_singleton]
    omega

#print axioms local_word_length
#print axioms routeRead_exact
#print axioms localParts_exact
end KiwiLean.R412.Routing.Diagram.Search.Shape
